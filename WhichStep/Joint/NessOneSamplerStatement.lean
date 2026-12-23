module

public import WhichStep.Joint.NessGroupStatement

/-! # Statement: one sampler for all NESS lists and all groups

`NessMaximum` has one sampler that gives every proposed list its greatest probability on the run.
`NessGroupMaximum` has one that clears every group with the greatest probability. Here one and the
same sampler does both, for all lists, all groups and all outcomes.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Replay Basic.Sampling Structural

/-- For every outcome that fails on the run, the sampler `f` gives every list `S` of NESS causes the
greatest probability on the run that any sampler and any refinement can give it. The refinement may
depend on the list. -/
def AttainsLists {V : Type} [Fintype V] [Inhabited V] {T : ℕ} (K : TokenKernel V)
    (s : Fin T → V) (f : List V → ℝ → V) : Prop :=
  ∀ {g : List V → Bool}, g (List.ofFn s) = false → ∀ S : Finset (Fin T),
    (∃ b, RowMinima K s S b) ∧
      ∀ b, RowMinima K s S b →
      (∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {d : List V → Ω → V}, IsSampler K T μ d →
        ∀ {ν : Type} {W : ν → Type}
          {N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)},
          Refines (Sum.inl (α := Option (Fin T))) N (model T g) →
          (∀ u, FiniteReasons N u) →
          onRun μ d s (NessList N S) ≤ nessCeiling K s g S b) ∧
      ∃ (ν : Type) (W : ν → Type)
        (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
        Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧
        (∀ u, FiniteReasons N u) ∧
        onRun uniformRank f s (NessList N S) = nessCeiling K s g S b

/-- For every outcome that fails on the run, the sampler `f` clears every group `D` with the
greatest probability on the run that any sampler and any refinement can give. The refinement may
depend on the group, and one added variable for each old one is enough. -/
def AttainsGroups {V : Type} [Fintype V] [Inhabited V] {T : ℕ} (K : TokenKernel V)
    (s : Fin T → V) (f : List V → ℝ → V) : Prop :=
  ∀ {g : List V → Bool}, g (List.ofFn s) = false → ∀ D : Finset (Fin T),
    (∃ b : Finset (Fin T) → Fin T → ℝ, ∀ S, RowMinima K s S (b S)) ∧
    ∀ b : Finset (Fin T) → Fin T → ℝ, (∀ S, RowMinima K s S (b S)) →
      let upper := clearChance s g (keepProb K s D b) (List.finRange T) ∅
      (∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {d : List V → Ω → V}, IsSampler K T μ d →
        ∀ {ν : Type} {W : ν → Type}
          {N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)},
          Refines (Sum.inl (α := Option (Fin T))) N (model T g) →
          (∀ u, FiniteReasons N u) →
          onRun μ d s (NessClear N D) ≤ upper) ∧
      ∃ N : Model (List V → V) (Option (Fin T) ⊕ Option (Fin T)) (Sum.elim (Value V) (Value V)),
        Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧
        (∀ u, FiniteReasons N u) ∧
        onRun uniformRank f s (NessClear N D) = upper

/-- **One sampler for all lists and all groups.** For every failed run some sampler, which takes one
uniform number at each step and does not know the outcome, gives every list of NESS causes and the
clearance of every group its greatest probability on the run at the same time. -/
def OneNessSampler : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] [Nontrivial V] {T : ℕ} {K : TokenKernel V},
  IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
    ∃ f : List V → ℝ → V, IsSampler K T uniformRank f ∧ AttainsLists K s f ∧ AttainsGroups K s f

end WhichStep.Joint
