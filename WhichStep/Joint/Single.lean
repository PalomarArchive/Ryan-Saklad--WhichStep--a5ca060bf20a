module

public import WhichStep.Joint.Structure

/-! # The test for one step

Before the proposed step, a natural response has to agree with the recorded token. Holding the step
itself also cannot help. After changing it the full prefix never returns to the recorded path and
the edit budget is exhausted.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Structural

variable {V : Type} {T : ℕ} {K : TokenKernel V} {s : Fin T → V}

theorem group_singleton (i : Fin T) : group {i} = fun k => k = some i := by
  funext j
  cases j <;> simp [group]

theorem single_iff (g : List V → Bool) (i : Fin T) (u : List V → V) :
    SingleCause g i u ↔ Pass g {i} u := by
  unfold SingleCause Pass
  rw [group_singleton]
  exact Version.single (v := .modified) (by simp)

theorem within_all (g : List V → Bool) (C : Finset (Fin T)) (u : List V → V) :
    Within g C C.card u ↔ Pass g C u := by
  constructor
  · rintro ⟨D, sub, -, p⟩
    apply passes_mono _ _ _ _ p
    rintro (_ | i)
    · exact id
    · exact fun mem => sub mem
  · exact fun p => ⟨C, Finset.Subset.refl C, le_rfl, p⟩

/-- At factual prefixes both tests have exactly one possible natural answer.
This lemma isolates the first changed child without unfolding the rest of the
tree, so that the same two suffix tests work for all steps in a run. -/
theorem one_edit {g : List V → Bool} (fail : g (List.ofFn s) = false) (i : Fin T)
    {Q : List V → (V → Prop) → Prop}
    (fact : ∀ (j : Fin T) (P : V → Prop), Q (before [] s j) P ↔ P (s j)) :
    backward Q s g {i} T [] 1 ↔ Alternative Q s g i := by
  let back := fun (k m : ℕ) => backward Q s g {i} (T-k) ((List.ofFn s).take k) m
  have step (j : Fin T) (m : ℕ) :
      back j.val m ↔ back (j.val+1) m ∨
        j = i ∧ 0 < m ∧ ∃ b, backward Q s g {i} (T-(j.val+1)) (before [] s j ++ [b]) (m-1) := by
    have pre : (List.ofFn s).take j.val = before [] s j := by simp [before]
    have len : (before [] s j).length = j.val := by simp [before]
    unfold back
    rw [show T-j.val = T-(j.val+1)+1 by omega, pre, take_succ, backward, fact]
    simp only [len, ← Fin.ext_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨l, rfl, r | e | r⟩
      · exact .inl r
      · exact .inr e
      · exact .inl r
    · intro h
      exact ⟨j, rfl, h.imp_right .inl⟩
  have earlier : ∀ k ≤ i.val, back 0 1 ↔ back k 1 := by
    intro k
    induction k with
    | zero => exact fun _ => Iff.rfl
    | succ k ih =>
      intro h
      let j : Fin T := ⟨k, by omega⟩
      have ne : j ≠ i := fun eq => by have : k = i.val := congrArg Fin.val eq; omega
      exact (ih (by omega)).trans ((step j 1).trans (by simp [ne, j]))
  have late (m : ℕ) : ¬ back (i.val+1) m := by
    intro h
    have advance : ∀ k, i.val+1 ≤ k → k ≤ T → back k m := by
      intro k
      induction k with
      | zero => omega
      | succ k ih =>
        intro lower upper
        by_cases eq : k = i.val
        · rwa [eq]
        let j : Fin T := ⟨k, by omega⟩
        have ne : j ≠ i := fun e => eq (congrArg Fin.val e)
        exact ((step j m).mp (ih (by omega) (by omega))).resolve_right fun e => ne e.1
    have terminal := advance T (by omega) le_rfl
    have full : (List.ofFn s).take T = List.ofFn s := List.take_of_length_le (by simp)
    simp [back, backward, full, fail] at terminal
  change back 0 1 ↔ _
  rw [earlier i.val le_rfl, step i 1]
  constructor
  · rintro (h | ⟨-, -, b, win⟩)
    · exact False.elim (late 1 h)
    · refine ⟨b, ?_, win⟩
      rintro rfl
      apply late 0
      unfold back
      rw [take_succ]
      exact win
  · rintro ⟨a, -, win⟩
    exact .inr ⟨rfl, Nat.zero_lt_one, a, win⟩

theorem force_single {g : List V → Bool} (hs : Observed K s) (fail : g (List.ofFn s) = false)
    (i : Fin T) :
    Force K s g {i} T [] 1 ↔ Alternative (fun h P => ∀ a, Allowed K s h a → P a) s g i := by
  apply one_edit fail
  intro j P
  exact ⟨fun h => h _ (factual_allowed hs j), fun h a ok => (ok.2 j rfl).symm ▸ h⟩

theorem can_single {g : List V → Bool} (hs : Observed K s) (fail : g (List.ofFn s) = false)
    (i : Fin T) :
    Can K s g {i} T [] 1 ↔ Alternative (fun h P => ∃ a, Allowed K s h a ∧ P a) s g i := by
  apply one_edit fail
  intro j P
  exact ⟨fun ⟨_, ok, h⟩ => (ok.2 j rfl) ▸ h, fun h => ⟨_, factual_allowed hs j, h⟩⟩

/-- **The test for one step** is right for every sampler with the given kernel. -/
theorem single_step : SingleStep := by
  intro V _ _ T K hK s hs g fail i
  have eq : SingleCause g i = Within g {i} 1 := by
    funext u
    apply propext
    simpa using (single_iff g i u).trans (within_all g {i} u).symm
  rw [eq, ← force_single hs fail, ← can_single hs fail]
  exact group_test hK hs fail {i} 1

end WhichStep.Joint
