module

public import WhichStep.Joint.NessRateStatement

/-! # Which groups can be cleared of structural NESS blame?

Scan the steps in chronological order. A step outside the group can join
the protected set if every prefix agreeing with it so far meets that
step's row condition. At the end, the protected steps must fix failure.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Replay Structural

variable {V : Type} {T : ℕ} {ν : Type} {W : ν → Type}

/-- No old step of the proposed group is a NESS cause. -/
def NessClear (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W))
    (D : Finset (Fin T)) (u : List V → V) : Prop :=
  ∀ i ∈ D, ¬ Ness N u (.inl (some i)) (.inl none)

/-- One refinement clears all members simultaneously under the given quantifier. -/
def CanClear (g : List V → Bool) (D : Finset (Fin T))
    (Q : ((List V → V) → Prop) → Prop) : Prop :=
  ∃ (ν : Type) (W : ν → Type)
    (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
    Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧
    (∀ u, FiniteReasons N u) ∧ Q (NessClear N D)

/-- The test for adding i to the current prefix of a list disjoint from D. -/
def CanKeep (Q : List V → V → Prop) (s : Fin T → V)
    (D : Finset (Fin T)) (i : Fin T) (S : Finset (Fin T)) : Prop :=
  i ∉ D ∧ ∀ h, Requested s (insert i S) i h → Q h (s i)

/-- Grow the largest set of steps outside D that can retain the recorded
answers at all prefixes consistent with the already retained steps. -/
noncomputable def scan (Q : List V → V → Prop) (s : Fin T → V) (D : Finset (Fin T)) :
    List (Fin T) → Finset (Fin T) → Finset (Fin T)
  | [], S => S
  | i :: rest, S => by
    classical
    exact if CanKeep Q s D i S then scan Q s D rest (insert i S) else scan Q s D rest S

/-- Retain all steps admitted by the chronological scan starting from no constraints. -/
noncomputable def retained (Q : List V → V → Prop) (s : Fin T → V) (D : Finset (Fin T)) :
    Finset (Fin T) := scan Q s D (List.finRange T) ∅

/-- Two exact tests for avoiding an entire group. The first needs only one
table of positive conditional mass. The second requires one refinement that
works almost surely under every sampler, without prescribing the list itself. -/
def NessGroupTest : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] [Nontrivial V] {T : ℕ} {K : TokenKernel V},
  IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
  ∀ {g : List V → Bool}, g (List.ofFn s) = false → ∀ D : Finset (Fin T),
    (CanClear g D (PossibleOnRun K s) ↔ FixesFailure s g (retained (Allowed K s) s D)) ∧
    (CanClear g D (Sure K s) ↔ FixesFailure s g
      (retained (fun h a => ∀ b, Allowed K s h b → b = a) s D))

/-- Backward probability calculation on the states of the scan. -/
noncomputable def clearChance (s : Fin T → V) (g : List V → Bool)
    (p : Fin T → Finset (Fin T) → ℝ) : List (Fin T) → Finset (Fin T) → ℝ
  | [], S => by
    classical
    exact if FixesFailure s g S then 1 else 0
  | i :: rest, S => p i S * clearChance s g p rest (insert i S) +
    (1 - p i S) * clearChance s g p rest S

/-- Conditional probability of admitting a step when the requested rows
all put their recorded answer first in inverse sampling. -/
noncomputable def keepProb (K : TokenKernel V) (s : Fin T → V) (D : Finset (Fin T))
    (b : Finset (Fin T) → Fin T → ℝ) (i : Fin T) (S : Finset (Fin T)) : ℝ :=
  if i ∈ D then 0 else b (insert i S) i / K (before [] s i) (s i)

/-- Exact upper bound for the probability of clearing an entire group.
The same priority sampler works for every group and outcome, with one
refinement per question. The maximizer may use a different list at each table. -/
def NessGroupMaximum : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] [Nontrivial V] {T : ℕ} {K : TokenKernel V},
  IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
    ∃ f : List V → ℝ → V, IsSampler K T Basic.Sampling.uniformRank f ∧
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
      ∃ N : Model (List V → V) (Option (Fin T) ⊕ Option (Fin T))
          (Sum.elim (Value V) (Value V)),
        Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧
        (∀ u, FiniteReasons N u) ∧
        onRun Basic.Sampling.uniformRank f s (NessClear N D) = upper

end WhichStep.Joint
