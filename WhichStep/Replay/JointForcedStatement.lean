module

public import WhichStep.Replay.JointPairingStatement

/-! # Joint answers on a finite list, including zero probabilities -/

@[expose] public section

namespace WhichStep.Replay

open Basic.Probability (IsProbVec)

universe u

/-- For a finite list of laws on at least three tokens, the joint law of all answers of an
exact stable sampler is forced exactly when the joint law of each pair is forced. Laws can
have different supports and can put all their mass on a single token. -/
def JointIsForcedIffPairs : Prop :=
  ∀ {n : ℕ} {F : Set (Fin (n + 3) → ℝ)}, F.Finite → (∀ p ∈ F, IsProbVec p) →
    (JointIsForced.{u} F ↔ ∀ p ∈ F, ∀ q ∈ F, PairIsForced.{u} F p q)

end WhichStep.Replay
