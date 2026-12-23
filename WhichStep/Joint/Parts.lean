module

public import WhichStep.Joint.Certainty
public import WhichStep.Joint.PartsStatement

/-! # One paid edit always has one fixed place

With one edit left the auditor follows the record up to this edit. After it no edit is left, so
the group no longer matters. So a win with one edit names the edited step before any draw is
seen. If the recorded answers stay possible, one accepted transcript serves all tables.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence

variable {V : Type} {T : ℕ} {s : Fin T → V} {g : List V → Bool}

/-- Without a paid edit the test does not depend on the group. -/
theorem backward_zero (Q : List V → (V → Prop) → Prop) (s : Fin T → V) (g : List V → Bool)
    (C D : Finset (Fin T)) (n : ℕ) (h : List V) :
    backward Q s g C n h 0 ↔ backward Q s g D n h 0 := by
  induction n generalizing h with
  | zero => exact Iff.rfl
  | succ n ih =>
    have same (a : V) : backward Q s g C n (h ++ [a]) 0 = backward Q s g D n (h ++ [a]) 0 :=
      propext (ih _)
    simp only [backward, same, Nat.lt_irrefl, false_and, and_false]

/-- With one paid edit a group wins exactly if one of its members does. At the histories of the
record both tests have one possible natural answer. -/
theorem one_edit_group (fail : g (List.ofFn s) = false) (C : Finset (Fin T))
    {Q : List V → (V → Prop) → Prop}
    (fact : ∀ (j : Fin T) (P : V → Prop), Q (before [] s j) P ↔ P (s j)) :
    backward Q s g C T [] 1 ↔ ∃ i ∈ C, Alternative Q s g i := by
  let back := fun (k m : ℕ) => backward Q s g C (T-k) ((List.ofFn s).take k) m
  have step (j : Fin T) (m : ℕ) :
      back j.val m ↔ back (j.val+1) m ∨
        j ∈ C ∧ 0 < m ∧ ∃ b, backward Q s g C (T-(j.val+1)) (before [] s j ++ [b]) (m-1) := by
    have pre : (List.ofFn s).take j.val = before [] s j := by simp [before]
    have len : (before [] s j).length = j.val := by simp [before]
    unfold back
    rw [show T-j.val = T-(j.val+1)+1 by omega, pre, take_succ, backward, fact]
    simp only [len, ← Fin.ext_iff]
    constructor
    · rintro ⟨l, rfl, r | e | r⟩
      · exact .inl r
      · exact .inr e
      · exact .inl r
    · intro h
      exact ⟨j, rfl, h.imp_right .inl⟩
  have full : (List.ofFn s).take T = List.ofFn s := List.take_of_length_le (by simp)
  have last (m : ℕ) : ¬ back T m := by simp [back, backward, full, fail]
  have unpaid : ∀ d k, k + d = T → ¬ back k 0 := by
    intro d
    induction d with
    | zero =>
      rintro k rfl
      exact last 0
    | succ d ih =>
      intro k eq win
      rcases (step ⟨k, by omega⟩ 0).mp win with h | ⟨_, h, _⟩
      · exact ih (k + 1) (by omega) h
      · exact Nat.lt_irrefl _ h
  have paid : ∀ d k, k + d = T → (back k 1 ↔ ∃ i ∈ C, k ≤ i.val ∧ Alternative Q s g i) := by
    intro d
    induction d with
    | zero =>
      rintro k rfl
      exact iff_of_false (last 1) fun ⟨i, _, le, _⟩ => absurd i.isLt (not_lt.mpr le)
    | succ d ih =>
      intro k eq
      let j : Fin T := ⟨k, by omega⟩
      refine ((step j 1).trans (or_congr_left (ih (k + 1) (by omega)))).trans ?_
      constructor
      · rintro (⟨i, mem, le, h⟩ | ⟨mem, _, b, win⟩)
        · exact ⟨i, mem, by omega, h⟩
        · refine ⟨j, mem, le_rfl, b, ?_, (backward_zero Q s g C {j} _ _).mp win⟩
          rintro rfl
          apply unpaid d (k + 1) (by omega)
          unfold back
          rw [take_succ s j]
          exact win
      · rintro ⟨i, mem, le, h⟩
        rcases eq_or_lt_of_le le with here | later
        · obtain rfl : j = i := Fin.ext here
          obtain ⟨b, _, win⟩ := h
          exact .inr ⟨mem, Nat.zero_lt_one, b, (backward_zero Q s g C {j} _ _).mpr win⟩
        · exact .inl ⟨i, mem, later, h⟩
  refine (paid T 0 (Nat.zero_add T)).trans ?_
  simp

/-- A win with one edit has one fixed place. -/
theorem one_edit_part : OneEdit := by
  intro V _ _ T K hK s hs g fail C
  have marks : Force K s g C T [] 1 ↔ ∃ i ∈ C, Force K s g {i} T [] 1 := by
    simp only [force_single hs fail]
    exact one_edit_group fail C fun j P =>
      ⟨fun h => h _ (factual_allowed hs j), fun h a ok => (ok.2 j rfl).symm ▸ h⟩
  have test (D : Finset (Fin T)) := (group_test hK hs fail D 1).1
  refine ⟨marks, ?_⟩
  rw [← sure_iff hK, test C, marks]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  rw [← test {i}, sure_iff hK]
  refine forall_congr' fun u => imp_congr_right fun _ => ?_
  simpa using within_all g {i} u

/-- If the recorded answers stay possible, one accepted transcript names a fixed part. -/
theorem fixed_part : FixedPart := by
  intro V _ _ T K hK s hs g fail supp C k
  constructor
  · intro all
    obtain ⟨w, valid, same⟩ := supp.table
    obtain ⟨x, win, sub, card⟩ := (within_repeating valid same fail).mp (all w valid)
    refine ⟨_, sub, card, fun u ok => (pass_iff_edited ok fail _).mpr ⟨x, win, fun i changed => ?_⟩⟩
    exact mem_differences.mpr changed.1
  · rintro ⟨D, sub, card, pass⟩ u ok
    exact ⟨D, sub, card, pass u ok⟩

end WhichStep.Joint
