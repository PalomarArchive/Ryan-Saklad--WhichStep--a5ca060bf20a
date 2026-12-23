module

public import WhichStep.Joint.RepairStatement
public import WhichStep.Joint.Structure

/-! # A repair without holds is exactly a successful path under CanChange -/

@[expose] public section

namespace WhichStep.Joint

open Structural Basic.Sequence

variable {V : Type} {T : ℕ} {s : Fin T → V} {D : Finset (Fin T)}
    {u : List V → V} {g : List V → Bool} {K : TokenKernel V}

/-- The structural invariant for any old group, specialized to step repairs. -/
theorem repair_invariant : RepairInvariant := by
  intro V T g ν W N ref C u
  exact iff_of_eq (canChange_stable _ _ (Sum.elim (Value V) W)
    (Sum.inl (α := Option (Fin T))) inl_inj N (model T g) ref u (group C) none)

/-- A successful transcript in which every step outside D is free. -/
def RepairPath (u : List V → V) (g : List V → Bool) (D : Finset (Fin T)) (h : List V) : Prop :=
  ∃ x : Fin T → V, (List.ofFn x).take h.length = h ∧ g (List.ofFn x) = true ∧
    ∀ i : Fin T, h.length ≤ i.val → i ∉ D → x i = u (before [] x i)

theorem repair_next (h : List V) (i : Fin T) (len : h.length = i.val) :
    RepairPath u g D h ↔
      (i ∈ D ∧ ∃ a, RepairPath u g D (h ++ [a])) ∨ RepairPath u g D (h ++ [u h]) := by
  have ext (x : Fin T → V) (a : V) :
      (List.ofFn x).take (h ++ [a]).length = h ++ [a] ↔ before [] x i = h ∧ x i = a := by
    rw [List.length_append, len, List.length_singleton, take_succ, List.append_singleton_inj]
  constructor
  · rintro ⟨x, pref, success, path⟩
    have eq : before [] x i = h := by
      simpa [before, len] using pref
    have rest : RepairPath u g D (h ++ [x i]) :=
      ⟨x, (ext x (x i)).mpr ⟨eq, rfl⟩, success, fun j hj => path j (by simp at hj; omega)⟩
    by_cases inside : i ∈ D
    · exact .inl ⟨inside, _, rest⟩
    right
    rwa [path i len.le inside, eq] at rest
  · intro win
    obtain ⟨a, step, x, complete, success, path⟩ :
        ∃ a, (i ∉ D → a = u h) ∧ RepairPath u g D (h ++ [a]) := by
      rcases win with ⟨paid, a, rest⟩ | rest
      · exact ⟨a, fun ne => (ne paid).elim, rest⟩
      · exact ⟨u h, fun _ => rfl, rest⟩
    obtain ⟨eq, token⟩ := (ext x a).mp complete
    refine ⟨x, ?_, success, fun j hj free => ?_⟩
    · simpa [before, len] using eq
    by_cases same : j = i
    · subst j
      rw [eq, token, step free]
    · exact path j (by simp; omega) free

theorem tableRepair_iff (n : ℕ) (h : List V) (len : h.length + n = T) :
    tableRepair u g D n h ↔ RepairPath u g D h := by
  induction n generalizing h with
  | zero =>
    rw [Nat.add_zero] at len
    rw [tableRepair, repairTest]
    constructor
    · intro win
      let x : Fin T → V := fun i => h.get (Fin.cast len.symm i)
      have hx : List.ofFn x = h := by
        apply List.ext_getElem
        · simp [len]
        · intro i hi hj
          simp [x]
      exact ⟨x, by rw [hx, List.take_length], by rwa [hx], fun i hi => by omega⟩
    · rintro ⟨x, pref, success, _⟩
      rw [List.take_of_length_le (by simp [len])] at pref
      rwa [← pref]
  | succ n ih =>
    have tail (a : V) : tableRepair u g D n (h ++ [a]) ↔ RepairPath u g D (h ++ [a]) :=
      ih _ (by simp; omega)
    rw [tableRepair, repairTest]
    constructor
    · rintro ⟨i, hi, win⟩
      apply (repair_next h i hi).mpr
      rcases win with ⟨paid, a, ok⟩ | ok
      · exact .inl ⟨paid, a, (tail a).mp ok⟩
      · exact .inr ((tail _).mp ok)
    · intro win
      let i : Fin T := ⟨h.length, by omega⟩
      refine ⟨i, rfl, ?_⟩
      rcases (repair_next h i rfl).mp win with ⟨paid, a, ok⟩ | ok
      · exact .inl ⟨paid, a, (tail a).mpr ok⟩
      · exact .inr ((tail _).mpr ok)

/-- Record the chosen tokens as one intervention, leaving every unlisted
step and the grader to their equations. -/
theorem canChange_iff_repair [Inhabited V] (valid : Legal K s u)
    (fail : g (List.ofFn s) = false) (D : Finset (Fin T)) :
    CanChange (model T g) u (group D) none ↔ tableRepair u g D T [] := by
  rw [tableRepair_iff _ _ (Nat.zero_add _)]
  let M := model T g
  constructor
  · rintro ⟨d, off, ne⟩
    let x : Fin T → V := fun i => M.solve u d (some i)
    refine ⟨x, rfl, ?_, fun i _ free => ?_⟩
    · rw [Model.solve_free _ (off none id), actual g valid] at ne
      change g (List.ofFn x) ≠ g (List.ofFn s) at ne
      simpa [fail] using ne
    · rw [← prior_history]
      exact M.solve_free (off (some i) free)
  · rintro ⟨x, _, win, path⟩
    let d : Act (Value V (T := T))
      | none => none
      | some i => if i ∈ D then some (x i) else none
    have sol : M.solve u d = assign g x := by
      apply solution _ _ _ rfl
      intro i
      by_cases paid : i ∈ D
      · simp [d, paid, Option.getD]
      · simpa [d, paid, Option.getD] using path i (Nat.zero_le _) paid
    refine ⟨d, ?_, ?_⟩
    · rintro (_ | i) free
      · rfl
      exact ite_eq_right free
    · change M.solve u d none ≠ _
      rw [sol, actual g valid]
      change g (List.ofFn x) ≠ g (List.ofFn s)
      simp [win, fail]

end WhichStep.Joint
