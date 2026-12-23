module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! # Common samplers on continuous histories

A state is the prefix so far, for example a vector of real tokens padded with zeros after
the current time. A row draws the next prefix. The run and replay start after different
fixed edits, so their answer functions are the restrictions to two disjoint history trees.
-/

@[expose] public section

namespace WhichStep.Replay.ContinuousPartners

open MeasureTheory ProbabilityTheory
open scoped unitInterval

variable {H : Type*} [MeasurableSpace H]

/-- The prescribed next-prefix kernels disintegrate consecutive prefixes of a path law. -/
def PrefixRows (m : ℕ) (p : ℕ → H → H) (μ : Measure H) (K : ℕ → Kernel H H) : Prop :=
  ∀ i < m, μ.map (fun x => (p i x, p (i + 1) x)) = μ.map (p i) ⊗ₘ K i

/-- Each answer is jointly measurable and realizes its entire row, even at null histories. -/
def CalibratedRows (m : ℕ) (K : ℕ → Kernel H H) (A : ℕ → H × I → H) : Prop :=
  ∀ i < m, Measurable (A i) ∧ ∀ x, volume.map (fun u => A i (x, u)) = K i x

/-- Start from empty prefixes and draw one independent uniform shared by both sides per step. -/
noncomputable def pairLaw (o : H) (A B : ℕ → H × I → H) : ℕ → Measure (H × H)
  | 0 => Measure.dirac (o, o)
  | i + 1 => ((pairLaw o A B i).prod volume).map
      (fun z => (A i (z.1.1, z.2), B i (z.1.2, z.2)))

/-- A graph coupling of the path laws with mutually determining prefixes almost surely. -/
def PartnerPlan (m : ℕ) (p : ℕ → H → H) (μ ν : Measure H) (ρ : Measure (H × H)) : Prop :=
  ∃ T S : ℕ → H → H, (∀ i, Measurable (T i)) ∧ (∀ i, Measurable (S i)) ∧
    μ.map (T m) = ν ∧ ρ = μ.map (fun x => (x, T m x)) ∧
    ∀ i ≤ m, ∀ᵐ x ∂μ, T i (p i x) = p i (T m x) ∧ S i (p i (T m x)) = p i x

/-- Exact implementation of every biadapted graph coupling with the given rows. -/
def PartnerRealization (m : ℕ) (o : H) (p : ℕ → H → H) (μ ν : Measure H)
    (K L : ℕ → Kernel H H) : Prop :=
  ∀ ρ, PartnerPlan m p μ ν ρ → ∃ A B, CalibratedRows m K A ∧ CalibratedRows m L B ∧
    pairLaw o A B m = ρ

/-- Conditional on both prefixes, each next prefix has its own prescribed row.
This is bicausality in the kernel form of Beiglböck, Pammer and Schrott, Proposition 3.2. -/
def bicausalPlans (m : ℕ) (p : ℕ → H → H) (μ ν : Measure H)
    (K L : ℕ → Kernel H H) : Set (ProbabilityMeasure (H × H)) :=
  {ρ | (ρ : Measure (H × H)).map Prod.fst = μ ∧ (ρ : Measure (H × H)).map Prod.snd = ν ∧
    ∀ i < m, let P := Prod.map (p i) (p i)
              let q := (ρ : Measure (H × H))
              q.map (fun z => (P z, p (i + 1) z.1)) = q.map P ⊗ₘ (K i).prodMkRight H ∧
              q.map (fun z => (P z, p (i + 1) z.2)) = q.map P ⊗ₘ (L i).prodMkLeft H}

/-- Prefix of a real path in fixed coordinates. Time is known, so padding loses no information. -/
noncomputable def realPrefix {m : ℕ} (i : ℕ) (x : Fin m → ℝ) (j : Fin m) : ℝ :=
  if j.val < i then x j else 0

/-- The weak approximation needed from Beiglböck, Pammer and Schrott, Theorem 1.4, for real
paths with densities. Partners and their adapted inverses need only agree almost surely. -/
def RealPartnerDensity : Prop :=
  ∀ {m : ℕ} (μ ν : Measure (Fin m → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (K L : ℕ → Kernel (Fin m → ℝ) (Fin m → ℝ)),
    μ ≪ volume → ν ≪ volume →
    (∀ i < m, IsMarkovKernel (K i)) → (∀ i < m, IsMarkovKernel (L i)) →
    PrefixRows m realPrefix μ K → PrefixRows m realPrefix ν L →
    bicausalPlans m realPrefix μ ν K L ⊆
      closure {ρ : ProbabilityMeasure _ | PartnerPlan m realPrefix μ ν ρ}

variable [TopologicalSpace H] [OpensMeasurableSpace (H × H)]

/-- Both extrema of expected cost over bicausal couplings are limits of sampler values. -/
def SamplerExtrema (m : ℕ) (o : H) (p : ℕ → H → H) (μ ν : Measure H)
    (K L : ℕ → Kernel H H) (w : BoundedContinuousFunction (H × H) ℝ) : Prop :=
  let values := (fun ρ : ProbabilityMeasure (H × H) => ∫ z, w z ∂(ρ : Measure (H × H))) ''
    bicausalPlans m p μ ν K L
  ∀ e ∈ ({sInf values, sSup values} : Set ℝ), ∀ ε : ℝ, 0 < ε →
    ∃ A B, CalibratedRows m K A ∧ CalibratedRows m L B ∧
      |e - ∫ z, w z ∂pairLaw o A B m| < ε

end WhichStep.Replay.ContinuousPartners
