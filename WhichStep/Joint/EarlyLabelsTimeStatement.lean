module

public import Mathlib

/-! # Integer and Boolean data for a tuple feasibility test at one depth -/

@[expose] public section

namespace WhichStep.Joint.EarlyLabels

open scoped Classical

/-- An answer's cap numerator, a flag for the extra cutoff and a test for each
label. In the prefix construction the numerator represents the cap truncated
at one. -/
abbrev Offer (Y : Type) := ℕ × Bool × (Y → Bool)

/-- Data for one occupied depth. `alpha` is the numerator of the factual answer,
`a/R` the cutoff and `t/Q` the lower tuple masses. Only active rows are tested. -/
structure DepthInput (I Y A : Type) where
  alpha : ℕ
  a : ℕ
  R : ℕ
  Q : ℕ
  active : I → Bool
  offers : I → List (Offer Y)
  t : A → ℕ

end WhichStep.Joint.EarlyLabels
