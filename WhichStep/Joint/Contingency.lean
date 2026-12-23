module

public import WhichStep.Joint.ContingencyStatement

/-! # A test of contingent values against their equations -/

@[expose] public section

namespace WhichStep.Joint

open Structural Classical

variable {U κ : Type} {W : κ → Type}
    {N : Model U κ W} {u : U} {C : κ → Prop} {y : κ} {d : Act W}

theorem conforming_of_budget (b : Budget N u C d) : Conforming N u C (N.solve u d) := by
  intro k out
  rcases (b k).resolve_left out with free | held
  · exact .inr (N.solve_free free)
  · exact .inl (N.solve_set held)

/-- Keep a candidate at its successful value and hold every outside
variable which took its actual value. All others run by their equations. -/
theorem conforming_iff (x : (k : κ) → W k) :
    Conforming N u C x ↔ ∃ d, Budget N u C d ∧ N.solve u d = x := by
  constructor
  · intro ok
    let d : Act W := fun k => if C k ∨ x k = N.actual u k then some (x k) else none
    refine ⟨d, fun k => ?_, (N.solve_unique u d x (fun k => ?_)).symm⟩
    · by_cases c : C k
      · exact .inl c
      right
      by_cases e : x k = N.actual u k
      · exact .inr ((ite_eq_left (.inr e)).trans (congrArg some e))
      · exact .inl (ite_eq_right (fun h => h.elim c e))
    · by_cases paid : C k ∨ x k = N.actual u k
      · rw [show d k = some (x k) from ite_eq_left paid]; rfl
      rw [show d k = none from ite_eq_right paid]
      exact (ok k fun h => paid (.inl h)).resolve_left fun h => paid (.inr h)
  · rintro ⟨d, b, rfl⟩
    exact conforming_of_budget b

theorem filtered_pass (updated : Bool) :
    FilteredPass updated N u C y ↔ Version.modified.Passes N u C y := by
  constructor
  · rintro ⟨w, c, _, _, diff, ok⟩
    obtain ⟨d, b, eq⟩ := (conforming_iff _).mp ok
    exact ⟨d, b, fun h => diff ((congrFun eq y).symm.trans h)⟩
  · rintro ⟨d, b, diff⟩
    let x := N.solve u d
    have change : x y ≠ N.actual u y := diff
    have ok : Conforming N u C x := conforming_of_budget b
    let w : Act W := fun k =>
      if C k ∨ x k ≠ N.actual u k then none else some (N.actual u k)
    have outside (k) (c : C k ∨ k = y) : w k = none := by
      apply ite_eq_left
      rcases c with h | rfl
      · exact .inl h
      · exact .inr change
    have same : N.solve u (setGroup C x w) = x := by
      symm
      apply N.solve_unique
      intro k
      by_cases c : C k
      · rw [show setGroup C x w k = some (x k) from ite_eq_left c]; rfl
      rw [show setGroup C x w k = w k from ite_eq_right c]
      by_cases e : x k = N.actual u k
      · rw [show w k = some (N.actual u k) from ite_eq_right
          (fun h => h.elim c fun ne => ne e)]
        exact e
      · rw [show w k = none from ite_eq_left (.inr e)]
        exact (ok k c).resolve_left e
    have safe (P Z : κ → Prop) :
        N.solve u (reset N u C w P Z) y = N.actual u y := by
      refine congrFun (budget_empty N u ?_) y
      intro k
      right
      by_cases c : C k
      · exact .inr (reset_group c)
      by_cases e : x k = N.actual u k
      · have held : w k = some (N.actual u k) :=
          ite_eq_right (fun h => h.elim c fun ne => ne e)
        by_cases p : P k
        · exact .inr (reset_set c held p)
        · exact .inl (reset_unset c held p)
      · have free : w k = none := ite_eq_left (.inr e)
        by_cases z : Z k
        · exact .inr (reset_back c free z)
        · exact .inl (reset_free c free z)
    have win : N.solve u (setGroup C x w) y ≠ N.actual u y := by rw [same]; exact change
    exact ⟨w, x, ⟨outside, ⟨x, win⟩, safe _⟩, fun _ => safe, win, same.symm ▸ ok⟩

theorem contingency_test : ContingencyTest := by
  intro U κ W N u C
  refine ⟨conforming_iff, fun updated y => ⟨filtered_pass updated, ?_⟩⟩
  unfold FilteredCause Version.Cause
  simp only [filtered_pass]

end WhichStep.Joint
