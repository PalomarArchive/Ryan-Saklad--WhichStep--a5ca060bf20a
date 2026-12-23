module

public import WhichStep.Joint.Budget
public import WhichStep.Joint.Paths

/-! # The backward path is exactly an intervention witness

A test for a cause changes the values of some steps and holds other steps at their recorded values.
This determines one solution of the model. Its prefix at each step is the history that the sampler
reads at this step.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Structural

variable {V : Type} {T : ℕ} {K : TokenKernel V} {s : Fin T → V} {u : List V → V}

/-- The complete old assignment, including the terminal outcome. -/
def assign (g : List V → Bool) (x : Fin T → V) : (j : Option (Fin T)) → Value V j
  | none => g (List.ofFn x)
  | some i => x i

/-- The structural arguments preceding a step form exactly its rollout prefix. -/
theorem prior_history (x : Fin T → V) (i : Fin T) :
    (List.ofFn fun j : Fin i.val => x ⟨j.val, j.isLt.trans i.isLt⟩) = before [] x i := by
  apply List.ext_getElem <;> simp [before]

theorem solution (g : List V → Bool) (x : Fin T → V) (d : Act (Value V (T := T)))
    (out : d none = none)
    (steps : ∀ i, x i = (d (some i)).getD (u (before [] x i))) :
    (model T g).solve u d = assign g x := by
  symm
  apply Model.solve_unique
  rintro (_ | i)
  · rw [out]
    rfl
  · have := steps i
    rw [← prior_history] at this
    exact this

variable [Inhabited V]

theorem actual (g : List V → Bool) (valid : Legal K s u) :
    (model T g).actual u = assign g s :=
  solution g s _ rfl fun i => (valid.factual i).symm

/-- Changing the event means changing the terminal outcome to success. The
outcome must run freely. A step can be edited, held, or left to its equation. -/
theorem pass_iff {g : List V → Bool} (valid : Legal K s u) (fail : g (List.ofFn s) = false)
    (D : Finset (Fin T)) :
    Pass g D u ↔ ∃ x : Fin T → V, g (List.ofFn x) = true ∧
      ∀ i, i ∈ D ∨ x i = s i ∨ x i = u (before [] x i) := by
  classical
  let M := model T g
  have obs : M.actual u = assign g s := actual g valid
  constructor
  · rintro ⟨d, budget, ne⟩
    have out : d none = none := by
      rcases budget none with h | h | h
      · exact False.elim h
      · exact h
      · exact False.elim (ne (M.solve_set h))
    let x : Fin T → V := fun i => M.solve u d (some i)
    refine ⟨x, ?_, fun i => ?_⟩
    · change M.solve u d none ≠ M.actual u none at ne
      rw [M.solve_free out, obs] at ne
      change g (List.ofFn x) ≠ g (List.ofFn s) at ne
      simpa [fail] using ne
    · rcases budget (some i) with h | h | h
      · exact .inl h
      · right; right
        rw [← prior_history]
        exact M.solve_free h
      · right; left
        change d (some i) = some (M.actual u (some i)) at h
        rw [obs] at h
        exact M.solve_set h
  · rintro ⟨x, win, path⟩
    let d : Act (Value V (T := T))
      | none => none
      | some i => if i ∈ D ∨ x i = s i then some (x i) else none
    have sol : M.solve u d = assign g x := by
      apply solution g x d rfl
      intro i
      by_cases take : i ∈ D ∨ x i = s i
      · simp [d, take, Option.getD]
      · have step := (path i).resolve_left (fun h => take (.inl h))
        simpa [d, take, Option.getD] using step.resolve_left (fun h => take (.inr h))
    refine ⟨d, ?_, ?_⟩
    · rintro (_ | i)
      · exact .inr (.inl rfl)
      by_cases paid : i ∈ D
      · exact .inl paid
      change _ ∨ _ ∨ d (some i) = some (M.actual u (some i))
      rw [obs]
      by_cases hold : x i = s i
      · right; right; simp [d, hold, assign]
      · right; left; simp [d, paid, hold]
    · change M.solve u d none ≠ M.actual u none
      rw [sol, obs]
      change g (List.ofFn x) ≠ g (List.ofFn s)
      simp [win, fail]

/-- A successful play at the root is a modified pass by some subset of the
proposed group of size at most the budget, and conversely. -/
theorem play_iff_within {g : List V → Bool} (valid : Legal K s u)
    (fail : g (List.ofFn s) = false) (C : Finset (Fin T)) (k : ℕ) :
    Play u s g C T [] k ↔ Within g C k u := by
  rw [play_iff_completes u s g C T [] k (Nat.zero_add T)]
  constructor
  · rintro ⟨x, -, win, D, sub, size, path⟩
    exact ⟨D, sub, size, (pass_iff valid fail D).mpr ⟨x, win, fun i => path i (Nat.zero_le _)⟩⟩
  · rintro ⟨D, sub, size, pass⟩
    obtain ⟨x, win, path⟩ := (pass_iff valid fail D).mp pass
    exact ⟨x, by simp, win, D, sub, size, fun i _ => path i⟩

/-- Conditional certainty for every group and budget, with no reference to
refinement yet. -/
theorem group_test : GroupTest := by
  intro V _ _ T K hK s hs g fail C k
  rw [sure_iff hK, sure_iff hK, ← (budget_test hK hs g C k).1, ← (budget_test hK hs g C k).2]
  constructor
  · exact forall_congr' fun u => imp_congr_right fun valid => (play_iff_within valid fail C k).symm
  · exact forall_congr' fun u => imp_congr_right fun valid =>
      not_congr (play_iff_within valid fail C k).symm

end WhichStep.Joint
