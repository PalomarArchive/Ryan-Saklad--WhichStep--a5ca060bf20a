module

public import WhichStep.Joint.Refinements

/-! # Final yes and final no, jointly over samplers and refinements -/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability Structural

variable {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V} {s : Fin T → V}

/-- Interchanging the refinement and conditional certainty quantifiers is
legitimate here. The reason is the positive conditional mass of every legal
table for one sampler. There is no countability restriction on the refinements. -/
theorem sure_fixed_iff (hK : IsRowStochastic K) (s : Fin T → V)
    (v : Version) (g : List V → Bool) (C : Finset (Fin T)) (b : Bool) :
    Sure K s (Fixed v g C b) ↔
      ∀ (ν : Type) (W : ν → Type)
        (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
        Refines (Sum.inl (α := Option (Fin T))) N (model T g) →
        Sure K s (fun u => v.Cause N u (old (group C)) (.inl none) ↔ b = true) := by
  rw [sure_iff hK]
  constructor
  · intro h ν W N ref
    exact (sure_iff hK s _).mpr fun u ok => h u ok ν W N ref
  · intro h u ok ν W N ref
    exact (sure_iff hK s (fun w => v.Cause N w (old (group C)) (.inl none) ↔ b = true)).mp
      (@h ν W N ref) u ok

theorem sure_pass (hK : IsRowStochastic K) (hs : Observed K s)
    {g : List V → Bool} (fail : g (List.ofFn s) = false) (C : Finset (Fin T)) :
    Sure K s (Pass g C) ↔ Force K s g C T [] C.card := by
  rw [← (group_test hK hs fail C C.card).1]
  exact iff_of_eq (congrArg (Sure K s) (funext fun u => propext (within_all g C u).symm))

/-- All three definitions agree on the final yes. No nonempty group has
a final yes unless it consists of one step. -/
theorem sure_yes (hK : IsRowStochastic K) (hs : Observed K s)
    {g : List V → Bool} (fail : g (List.ofFn s) = false) (C : Finset (Fin T)) (v : Version) :
    Sure K s (Fixed v g C true) ↔ C.card = 1 ∧ Force K s g C T [] 1 := by
  rw [sure_iff hK]
  constructor
  · intro all
    obtain ⟨w, ok⟩ := exists_legal hK hs
    have one := ((fixed_true v g C w).mp (all w ok)).1
    refine ⟨one, ?_⟩
    rw [← one, ← sure_pass hK hs fail, sure_iff hK]
    exact fun u valid => ((fixed_true v g C u).mp (all u valid)).2
  · rintro ⟨one, forced⟩ u valid
    rw [← one, ← sure_pass hK hs fail, sure_iff hK] at forced
    exact (fixed_true v g C u).mpr ⟨one, forced u valid⟩

/-- Complete classification, including the three distinct final-no criteria. -/
theorem joint_verdicts : JointVerdicts := by
  intro V _ _ _ T K hK s hs g fail C nonempty v
  refine ⟨sure_yes hK hs fail C v, ?_⟩
  by_cases many : 1 < C.card
  · rw [and_iff_right many]
    cases v with
    | modified =>
      have eq : Fixed .modified g C false = Within g C (C.card - 1) :=
        funext fun u => propext (modified_no g many u)
      rw [eq]
      exact (group_test hK hs fail C (C.card - 1)).1
    | updated =>
      have eq : Fixed .updated g C false = Pass g C :=
        funext fun u => propext (updated_no g many u)
      rw [eq]
      exact sure_pass hK hs fail C
    | original =>
      exact iff_true_intro ((sure_iff hK s _).mpr fun u _ => original_no g many u)
  · obtain ⟨w, ok⟩ := exists_legal hK hs
    have pos := Finset.card_pos.mpr nonempty
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (show C.card = 1 by omega)
    exact iff_of_false (fun h => singleton_no v g i w ((sure_iff hK s _).mp h w ok))
      (fun h => many h.1)

/-- Singleton formulation directly in terms of changed children. -/
theorem joint_single [Nontrivial V] (hK : IsRowStochastic K) (hs : Observed K s)
    {g : List V → Bool} (fail : g (List.ofFn s) = false) (i : Fin T) (v : Version) :
    (Sure K s (Fixed v g {i} true) ↔
      Alternative (fun h P => ∀ a, Allowed K s h a → P a) s g i) ∧
    ¬ Sure K s (Fixed v g {i} false) := by
  have test := joint_verdicts hK hs fail (Finset.singleton_nonempty i) v
  rw [test.1, test.2, force_single hs fail]
  simp

end WhichStep.Joint
