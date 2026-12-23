module

public import WhichStep.Joint.RateStatement

/-! # Probabilities over all samplers with independent steps

A table property, such as "the group passes", can concern the answers of one step to several
histories at once. The kernel fixes only the law of each single answer. Once the run is recorded,
the possible laws of the complete row of a step form a polytope (`PosteriorRow`), and the steps
stay independent.

* `RowLaws`: for every sampler with independent steps, the conditional probabilities of all table
  properties given the run are those of independent rows with laws from these polytopes, and every
  choice of laws occurs.
* `passBound`: the backward recursion `L_D`, a cheap lower bound for the probability that a group
  passes.
* `FrequencyBound`: in every refinement and for every sampler with independent steps, some member
  of the group is blamed with at least this conditional probability. The bound is one exactly if
  the group passes for certain. It is zero exactly if a sampler and a refinement can clear the
  whole group.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Replay Basic.Bounds Structural

variable {V : Type} {T : ℕ}

/-- A complete row: the answers of one step to all histories of length `r`. -/
abbrev StepRow (V : Type) (r : ℕ) : Type := (Fin r → V) → V

/-- The recorded tokens before step `r`. -/
def past (s : Fin T → V) (r : Fin T) : Fin r → V := fun j => s ⟨j, j.isLt.trans r.isLt⟩

/-- The response table with the complete row `z r` at every step `r`. -/
def assembled [Inhabited V] (z : (r : Fin T) → StepRow V r) (h : List V) : V :=
  if lt : h.length < T then z ⟨h.length, lt⟩ h.get else default

open Classical in
/-- `q` is a possible law of the complete row of step `r` after the run `s` has been recorded. The
answer to the recorded history is the recorded token. The answer to any history `x` is `a` with
probability at most `K x a / α`, where `α` is the probability of the recorded token. -/
structure PosteriorRow [Fintype V] (K : TokenKernel V) (s : Fin T → V) (r : Fin T)
    (q : StepRow V r → ℝ) : Prop where
  law : IsProbVec q
  recorded : ∀ z, q z ≠ 0 → z (past s r) = s r
  cap : ∀ (x : Fin r → V) (a : V),
    K (before [] s r) (s r) * ∑ z with z x = a, q z ≤ K (List.ofFn x) a

open Classical in
/-- The probability of a table property if the complete rows of the steps are independent and have
the laws `q`. -/
noncomputable def rowMean [Fintype V] [Inhabited V] (q : (r : Fin T) → StepRow V r → ℝ)
    (P : (List V → V) → Prop) : ℝ :=
  ∑ z : (r : Fin T) → StepRow V r, if P (assembled z) then ∏ r, q r (z r) else 0

/-- **All conditional probabilities of table properties.** Take a finite alphabet and a recorded
run of positive probability. Every sampler with independent steps has laws of complete rows, one
per step and each in the polytope `PosteriorRow`, such that the conditional probability of every
table property given the run is the one of independent rows. Conversely every choice of such laws
comes from a sampler with independent steps. -/
def RowLaws : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V}, IsRowStochastic K →
  ∀ {s : Fin T → V}, Observed K s →
    (∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {f : List V → Ω → V}, IsSampler K T μ f →
        ∃ q : (r : Fin T) → StepRow V r → ℝ, (∀ r, PosteriorRow K s r (q r)) ∧
          ∀ P : (List V → V) → Prop, onRun μ f s P = rowMean q P) ∧
    (∀ q : (r : Fin T) → StepRow V r → ℝ, (∀ r, PosteriorRow K s r (q r)) →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (f : List V → Ω → V),
        IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧
          ∀ P : (List V → V) → Prop, onRun μ f s P = rowMean q P)

/-- The conditional probabilities of the table property `P` given the run `s`, over all samplers
with independent steps. -/
def attainable [Inhabited V] (K : TokenKernel V) (s : Fin T → V) (P : (List V → V) → Prop) :
    Set ℝ :=
  {p | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (f : List V → Ω → V),
    IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧ onRun μ f s P = p}

/-- **The range of one probability.** The attainable conditional probabilities of a table property
form a closed interval. Both ends are reached by laws of complete rows that are vertices of their
polytopes. -/
def RowRange : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V}, IsRowStochastic K →
  ∀ {s : Fin T → V}, Observed K s → ∀ P : (List V → V) → Prop,
    ∃ lo hi : (r : Fin T) → StepRow V r → ℝ,
      (∀ r, lo r ∈ Set.extremePoints ℝ {q | PosteriorRow K s r q}) ∧
      (∀ r, hi r ∈ Set.extremePoints ℝ {q | PosteriorRow K s r q}) ∧
      attainable K s P = Set.Icc (rowMean lo P) (rowMean hi P)

open Classical in
/-- The lower bound `L_D` with `n` steps left after the history `h`. A complete history has its
grade. A step in `D` takes the best token. Any other step takes the better of the recorded token
and the smallest mean over the answers whose conditional law is possible given the run. -/
noncomputable def passBound [Fintype V] [Nonempty V] (K : TokenKernel V) (s : Fin T → V)
    (g : List V → Bool) (D : Finset (Fin T)) : ℕ → List V → ℝ
  | 0, h => if g h then 1 else 0
  | n + 1, h =>
    if lt : h.length < T then
      let r : Fin T := ⟨h.length, lt⟩
      if r ∈ D then Finset.univ.sup' Finset.univ_nonempty fun a => passBound K s g D n (h ++ [a])
      else max (passBound K s g D n (h ++ [s r]))
        (lowerTail (K h) (K (before [] s r) (s r)) fun b => passBound K s g D n (h ++ [b]))
    else 0

/-- **A lower bound for how often a group is blamed.** Let the recorded run have positive
probability and fail.

* In every refinement, for every sampler with independent steps and each of the three definitions,
  some member of `D` is blamed with conditional probability at least `passBound`.
* The bound is one exactly if the backward test `Force` succeeds with as many edits as `D` has
  steps.
* The bound is zero exactly if one sampler with independent steps and one refinement clear every
  member of `D` with conditional probability one, under all three definitions. -/
def FrequencyBound : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] [Nontrivial V] {T : ℕ} {K : TokenKernel V},
  IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
  ∀ {g : List V → Bool}, g (List.ofFn s) = false → ∀ D : Finset (Fin T),
    (∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {f : List V → Ω → V}, IsSampler K T μ f →
      ∀ {ν : Type} {W : ν → Type}
        {N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)},
        Refines (Sum.inl (α := Option (Fin T))) N (model T g) → ∀ v : Version,
          passBound K s g D T [] ≤ onRun μ f s fun u => ∃ i ∈ D, i ∈ members N v u) ∧
    (passBound K s g D T [] = 1 ↔ Force K s g D T [] D.card) ∧
    (passBound K s g D T [] = 0 ↔
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (f : List V → Ω → V)
        (ν : Type) (W : ν → Type)
        (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
        IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧
        Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧
        ∀ v : Version, onRun μ f s (fun u => ∃ i ∈ D, i ∈ members N v u) = 0)

end WhichStep.Joint
