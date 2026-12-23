module

public import WhichStep.Replay.RevivalStatement

/-! # How many fresh trials suffice for one joint transcript event?

Choose the transcripts before collecting any runs. One batch of fresh trials supplies a
bit for each step and one extra bit on a designated trial. The bits use the step inputs as
they occur. The observer need not keep them or rerun the sampler.
-/

@[expose] public section

namespace WhichStep.Joint.LinkedExperiment

open MeasureTheory
open Basic.Sequence (before rollout tapeLaw)
open Basic.Sampling (MeasurableFibres)

variable {T : ℕ} {U : Type}

/-- On trial `r`, report whether step `r` passes its test. On trial `j` report also
whether all the steps pass. Subtract the conjunction of the first reports from the extra bit. -/
noncomputable def batchScore (j : Fin T) (A : Fin T → Set U) (w : Fin T → Fin T → U) : ℝ :=
  {z : Fin T → U | ∀ r, z r ∈ A r}.indicator 1 (w j) -
    {z : Fin T → Fin T → U | ∀ r, z r r ∈ A r}.indicator 1 w

/-- The step test for realizing all the prescribed transcripts on a common input tape. -/
def transcriptTests {ι V : Type} (f : ι → List V → U → V)
    (h : ι → List V) (x : ι → Fin T → V) (r : Fin T) : Set U :=
  {a | ∀ i, f i (before (h i) (x i) r) a = x i r}

/-- Estimate the signed change in the probability of a specified joint transcript event
when replacing linked step inputs by independent draws from their respective marginals.
With `N ≥ 2 log(2 / δ) / ε²` batches of `T` independent runs each, the mean score has
error below `ε` with probability at least `1 - δ`. The first probability uses the actual
joint law, the second uses the independent law. There is no conditioning on a failure. -/
def TranscriptSampleBound : Prop :=
  ∀ {T : ℕ} (j : Fin T) {ι U V : Type} [Countable ι] [MeasurableSpace U]
    (f : ι → List V → U → V), (∀ i h, MeasurableFibres (f i h)) →
    ∀ (h : ι → List V) (x : ι → Fin T → V) (Q : Measure (Fin T → U)) [IsProbabilityMeasure Q]
      (N : ℕ) (ε δ : ℝ), 0 < ε → 0 < δ → δ < 1 → 2 * Real.log (2 / δ) / ε ^ 2 ≤ N →
      let E := {u : Fin T → U | ∀ i, rollout (f i) (h i) T u = x i}
      let gap := Q.real E - (Measure.pi fun r => Q.map fun u => u r).real E
      1 - δ ≤ (tapeLaw (tapeLaw Q T) N).real
        {w | |(∑ k, batchScore j (transcriptTests f h x) (w k)) / N - gap| < ε}

open ProbabilityTheory

/-- In a retained batch, the first tape passes all factual tests. The other tapes
need only pass the factual test at their respective steps. Compare the target event
on the first tape to the conjunction of the designated reports from the others. -/
noncomputable def retainedScore (A : Fin T → Set U)
    (w : (Fin T → U) × (Fin T → Fin T → U)) : ℝ :=
  (Set.univ.pi A).indicator 1 w.1 - (Set.univ.pi A).indicator 1 (fun r => w.2 r r)

/-- Estimate the change in a rectangle probability given a record of positive mass.
One fresh tape per batch is drawn conditionally on the whole record. The other `T` tapes
are drawn independently, each conditionally on its own step of the record. This estimates
the two laws conditioned on the same record, even for dependent inputs. The count `N` is
in retained batches. Both the record and the tested event may specify transcripts. -/
def ConditionalSampleBound : Prop :=
  ∀ {T : ℕ} {U : Type} [MeasurableSpace U] (Q : Measure (Fin T → U)) [IsProbabilityMeasure Q]
    (A B : Fin T → Set U), (∀ r, MeasurableSet (A r)) → (∀ r, MeasurableSet (B r)) →
    0 < Q (Set.univ.pi B) →
    ∀ (N : ℕ) (ε δ : ℝ), 0 < ε → 0 < δ → δ < 1 → 2 * Real.log (2 / δ) / ε ^ 2 ≤ N →
      let P := cond Q (Set.univ.pi B)
      let R := Measure.pi fun r => cond Q {u | u r ∈ B r}
      let I := Measure.pi fun r => Q.map fun u => u r
      let gap := P.real (Set.univ.pi A) - (cond I (Set.univ.pi B)).real (Set.univ.pi A)
      1 - δ ≤ (tapeLaw (P.prod R) N).real
        {w | |(∑ k, retainedScore A (w k)) / N - gap| < ε}

open Replay (freshNoise)

/-- The first draw passing each factual test has exactly the required law. The mean
cost of one retained batch counts all draws, including those discarded. -/
def RetainedCost : Prop :=
  ∀ {T : ℕ} {U : Type} [MeasurableSpace U] (Q : Measure (Fin T → U)) [IsProbabilityMeasure Q]
    (B : Fin T → Set U), (∀ r, MeasurableSet (B r)) → 0 < Q (Set.univ.pi B) →
    let C := Set.univ.pi B
    let D := fun r => {u : Fin T → U | u r ∈ B r}
    let J := (freshNoise Q).prod (tapeLaw (freshNoise Q) T)
    let i := fun (S : Set (Fin T → U)) (w : ℕ → Fin T → U) => sInf {n | w n ∈ S}
    let take := fun S (w : ℕ → Fin T → U) => w (i S w)
    J.map (Prod.map (take C) (fun w r => take (D r) (w r))) =
      (cond Q C).prod (Measure.pi fun r => cond Q (D r)) ∧
    (∫ w, ((i C w.1 : ℝ) + 1) + ∑ r, ((i (D r) (w.2 r) : ℝ) + 1) ∂J) =
      1 / Q.real C + ∑ r, 1 / Q.real (D r)

end WhichStep.Joint.LinkedExperiment
