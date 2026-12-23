module

public import WhichStep.Replay.DecoderPairingOnLaws
public import WhichStep.Replay.JointPairing

/-! # Joint answers of the decoder, including laws with zeros -/

@[expose] public section

namespace WhichStep.Replay

open Basic.Transformer
open Basic.Probability (IsRowStochastic)

universe u

/-- A decoder's next-token laws up to a fixed horizon force the joint law of all answers of
an exact stable sampler precisely when each pair of laws with uncertain answers comes from a
common law on the list by lowering at most one token apiece. Logit stages can exclude tokens. -/
theorem servedLaws_jointIsForced_iff_lowersOne {n d h r f l : ℕ} {U B S Ω : Type*}
    [MeasurableSpace Ω] {R : DecoderRun (Fin (n + 3)) d h r f l U B S Ω}
    {u : U} {first : Fin (n + 3)} {tail : List (Fin (n + 3))}
    (rows : IsRowStochastic (R.kernel u first tail)) (T : ℕ) :
    JointIsForced.{u} (servedLaws R u first tail T) ↔
      ∀ p ∈ servedLaws R u first tail T, ∀ q ∈ servedLaws R u first tail T,
        (∃ a, p a = 1) ∨ (∃ a, q a = 1) ∨
          ∃ m ∈ servedLaws R u first tail T, LowersOne m p ∧ LowersOne m q :=
  jointIsForced_iff_lowersOne (servedLaws_finite T)
    (by rintro _ ⟨output, -, rfl⟩; exact rows output)

end WhichStep.Replay
