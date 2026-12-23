module

public import WhichStep.Joint.Statement

/-! # Samplers that see only a function of the history

A view partitions histories at each depth by canonical representative.
Within a class the row law must agree, and on the same random input
the natural responses must be identical.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Replay

variable {V : Type} {T : ℕ} {K : TokenKernel V}

/-- A representative from each observational equivalence class. -/
structure View (K : TokenKernel V) where
  rep : List V → List V
  len : ∀ h, (rep h).length = h.length
  fixed : ∀ h, rep (rep h) = rep h
  law : ∀ h, K (rep h) = K h

namespace View

variable (q : View K)

/-- A table may only use the visible part of the history. -/
def respects (u : List V → V) : Prop := ∀ h, u (q.rep h) = u h

/-- Agreement on every input, including those used for a replay. -/
def restricted {Ω : Type} (f : List V → Ω → V) : Prop :=
  ∀ h, f (q.rep h) = f h

/-- The grade and all successors can be computed from a visible state.
This condition is unnecessary for the support statement. -/
def sufficient (T : ℕ) (g : List V → Bool) : Prop :=
  (∀ h : List V, h.length = T → g (q.rep h) = g h) ∧
  ∀ (h : List V) a, h.length < T → q.rep (q.rep h ++ [a]) = q.rep (h ++ [a])

/-- A row sharing its state with a factual row has a prescribed answer. -/
def permitted (s : Fin T → V) (h : List V) (a : V) : Prop :=
  0 < K h a ∧ ∀ i, q.rep h = q.rep (before [] s i) → a = s i

abbrev force (s : Fin T → V) :=
  backward (fun h P => ∀ a, q.permitted s h a → P a) s

abbrev can (s : Fin T → V) :=
  backward (fun h P => ∃ a, q.permitted s h a ∧ P a) s

variable [Inhabited V]

def sure (s : Fin T → V) (P : (List V → V) → Prop) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : List V → Ω → V}, IsSampler K T μ f → q.restricted f →
      ∀ᵐ w ∂ProbabilityTheory.cond (tapeLaw μ T) {w | rollout f [] T w = s}, P (response f w)

def possible (s : Fin T → V) (P : (List V → V) → Prop) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (f : List V → Ω → V),
    IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧ q.restricted f ∧
    0 < ProbabilityTheory.cond (tapeLaw μ T) {w | rollout f [] T w = s} {w | P (response f w)}

end View

/-- No requirement that the visible state retain the grade or the next
state. Even an unobserved part of the history can affect these. -/
def ViewSupport : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V},
    IsRowStochastic K → ∀ (q : View K) (s : Fin T → V) (P : (List V → V) → Prop),
      (q.sure s P ↔ ∀ u, Legal K s u → q.respects u → P u) ∧
      (q.possible s P ↔ ∃ u, Legal K s u ∧ q.respects u ∧ P u)

/-- When the view preserves successors and the terminal grade, the two
budget recursions are exact with the tied factual answers imposed. -/
def ViewBudget : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V},
    IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
    ∀ (q : View K) {g : List V → Bool}, g (List.ofFn s) = false → q.sufficient T g →
    ∀ (C : Finset (Fin T)) (k : ℕ),
      (q.sure s (Within g C k) ↔ q.force s g C T [] k) ∧
      (q.possible s (Within g C k) ↔ q.can s g C T [] k)

end WhichStep.Joint
