module

public import WhichStep.Joint.NessGroup
public import WhichStep.Joint.NessMaximum
public import WhichStep.Joint.NessScanLaw

/-! # Sharp probability of clearing any prescribed group under structural NESS

The state of the chronological scan is the set of steps retained so far.
Larger states admit at least as many extensions. Giving the recorded token
priority maximizes every transition probability simultaneously, so it also
maximizes the chance of finishing with a set that suffices for failure.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence
open Replay Structural

variable {V : Type} {T : ℕ} {s : Fin T → V} {g : List V → Bool}
    {D S R : Finset (Fin T)} {K : TokenKernel V}

/-- Compare two scans from nested states. The smaller one can move only
with probability at most the other's probability of moving. -/
theorem clearChance_le {p q : Fin T → Finset (Fin T) → ℝ}
    (low : ∀ i A, 0 ≤ p i A) (high : ∀ i A, q i A ≤ 1)
    (step : ∀ i A B, A ⊆ B → p i A ≤ q i B)
    (todo : List (Fin T)) (sub : S ⊆ R) :
    clearChance s g p todo S ≤ clearChance s g q todo R := by
  classical
  induction todo generalizing S R with
  | nil =>
    rw [clearChance, clearChance]
    split
    · rename_i grade
      rw [ite_eq_left (grade.mono sub)]
    · split <;> norm_num
  | cons i rest ih =>
    have both := ih (Finset.insert_subset_insert i sub)
    have one := ih (show S ⊆ insert i R from sub.trans (Finset.subset_insert _ _))
    have stay := ih sub
    have h := step i S R sub
    rw [clearChance, clearChance]
    have left := mul_le_mul_of_nonneg_left both (low i S)
    have mid := mul_le_mul_of_nonneg_left one (sub_nonneg.mpr h)
    have right := mul_le_mul_of_nonneg_left stay (sub_nonneg.mpr (high i R))
    linarith only [left, mid, right]

section Bound

variable [Fintype V] [Inhabited V] {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : List V → Ω → V}
    {ν : Type} {W : ν → Type}
    {N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)}

theorem onRun_mono (hf : IsSampler K T μ f) {A B : (List V → V) → Prop}
    (incl : ∀ u, Legal K s u → A u → B u) : onRun μ f s A ≤ onRun μ f s B := by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [ae_legal (s := s) hf] with w ok
  exact incl _ ok

/-- For a given sampler, the scan probability is a sharp upper bound. -/
theorem group_clear_le (hf : IsSampler K T μ f) (hs : Observed K s)
    (fail : g (List.ofFn s) = false)
    (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g))
    (fin : ∀ u, FiniteReasons N u) :
    onRun μ f s (NessClear N D) ≤
      clearChance s g (keepRate μ s D f) (List.finRange T) ∅ := by
  rw [← scan_probability hf hs]
  exact onRun_mono hf fun _ ok => clear_necessary ok fail ref (fin _)

theorem group_clear_eq [Nontrivial V] (hf : IsSampler K T μ f) (hs : Observed K s)
    (fail : g (List.ofFn s) = false) (D : Finset (Fin T)) :
    ∃ M : Model (List V → V) (Option (Fin T) ⊕ Option (Fin T))
        (Sum.elim (Value V) (Value V)),
      Refines (Sum.inl (α := Option (Fin T))) M (model T g) ∧
      (∀ u, FiniteReasons M u) ∧
      onRun μ f s (NessClear M D) =
        clearChance s g (keepRate μ s D f) (List.finRange T) ∅ := by
  obtain ⟨M, ref, fin, eq⟩ := clear_refinement K fail D
  refine ⟨M, ref, fin, le_antisymm (group_clear_le hf hs fail ref fin) ?_⟩
  rw [← scan_probability hf hs]
  exact onRun_mono hf fun _ ok => (eq _ ok).mpr

end Bound

/-- A common maximizing sampler and the exact optimum for every group. -/
theorem ness_group_maximum : NessGroupMaximum := by
  intro V _ _ _ T K hK s hs
  obtain ⟨f, hf, first⟩ := priority_sampler hK s
  refine ⟨f, hf, ?_⟩
  intro g fail D
  have exists_min := Classical.axiomOfChoice (exists_row_minima K s)
  refine ⟨exists_min, ?_⟩
  intro b minima
  dsimp only
  rw [← priority_rate hK hf first minima]
  constructor
  · intro Ω inst μ prob d hd ν W N ref fin
    refine le_trans (group_clear_le hd hs fail ref fin) ?_
    refine clearChance_le (fun _ _ => keepRate_nonneg) (fun _ _ => keepRate_le_one)
      (fun i A B sub => ?_) _ (Finset.Subset.refl _)
    apply le_trans (keepRate_mono sub)
    rw [priority_rate hK hf first minima]
    exact keepRate_bound hd minima
  · exact group_clear_eq hf hs fail D

end WhichStep.Joint
