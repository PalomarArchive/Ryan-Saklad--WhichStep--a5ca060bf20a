module

public import WhichStep.Replay.ContinuousPartnersStatement

/-! # Adapted uniform coordinates of a real path -/

@[expose] public section

namespace WhichStep.Replay.ContinuousPartners

open MeasureTheory ProbabilityTheory
open scoped unitInterval

variable {m : ℕ}

/-- The first `i` coordinates of a path of ranks, with zeros after time `i`. -/
noncomputable def rankPrefix (i : ℕ) (u : Fin m → I) (j : Fin m) : I :=
  if j.val < i then u j else 0

@[fun_prop]
theorem measurable_rankPrefix (i : ℕ) : Measurable (rankPrefix (m := m) i) := by
  apply Measurable.of_eval
  intro j
  by_cases h : j.val < i <;> simp only [rankPrefix, h, ↓reduceIte] <;> fun_prop

@[fun_prop]
theorem measurable_realPrefix (i : ℕ) : Measurable (realPrefix (m := m) i) := by
  apply Measurable.of_eval
  intro j
  by_cases h : j.val < i <;> simp only [realPrefix, h, ↓reduceIte] <;> fun_prop

/-- Encode real paths by independent uniform ranks. Each new rank is conditionally
uniform given the past. Encoding and decoding respect prefixes everywhere and
decoding recovers the original path almost surely. -/
def PathRanks (μ : Measure (Fin m → ℝ))
    (K : ℕ → Kernel (Fin m → ℝ) (Fin m → ℝ)) : Prop :=
  ∃ (E : (Fin m → ℝ) → Fin m → I) (D : (Fin m → I) → Fin m → ℝ),
    Measurable E ∧ Measurable D ∧ (∀ᵐ x ∂μ, D (E x) = x) ∧ μ.map E = volume ∧
    (∀ i ≤ m, ∀ x, rankPrefix i (E x) = rankPrefix i (E (realPrefix i x))) ∧
    (∀ i ≤ m, ∀ u, realPrefix i (D u) = realPrefix i (D (rankPrefix i u))) ∧
    (∀ i : Fin m, ∀ᵐ x ∂μ, (K i (realPrefix i x)).map (fun z => E z i) = volume)

end WhichStep.Replay.ContinuousPartners
