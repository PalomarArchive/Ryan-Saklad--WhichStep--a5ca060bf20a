module

public import WhichStep.Replay.JointPairingStatement

/-! # Statements: what a short list of laws settles

Two laws `p` and `q` of a list leave the joint law of their answers open, as a rule. These
statements say what is settled all the same, and what no finite list can settle.

* `StayingIsForced`: one further law settles how often both answers are the token `a`. It has
  weights proportional to the larger of `p b / p a` and `q b / q a` (`stayLaw`).
* `FewLawsForceStaying`: on `n + 3` tokens, `n + 1` further laws settle this for all tokens.
* `PairIsForcedIffLowersOne`: a finite list, in which laws may have zeros, forces the joint law of
  the answers to `p` and `q` only if `p` or `q` puts all mass on one token, or if both lower at most
  one token of a law in the list. This is also sufficient.
* `NoFiniteListIsEnough`: so if no law at all has this property, no finite list forces the joint
  law, however long it is.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open scoped Finset
open Basic.Probability (IsFullSupport IsProbVec)
open Basic.Sampling (IsCalibratedOn agreementCell)

universe u

/-- The law with weights proportional to the larger of `p b / p a` and `q b / q a`. No token gains
odds against `a` from this law to `p` or to `q`. -/
noncomputable def stayLaw {n : ℕ} (p q : Fin (n + 3) → ℝ) (a b : Fin (n + 3)) : ℝ :=
  max (p b / p a) (q b / q a) / ∑ c, max (p c / p a) (q c / q a)

/-- **One law settles how often a token stays.** Let `p` and `q` be laws of the list `F` with
`p a > 0` and `q a > 0`, and let `F` contain `stayLaw p q a`. For every sampler that is exact and
stable on `F`, both answers are `a` if and only if the answer to this law is `a`, almost surely. So
both are `a` with the same probability as for Gumbel-max. -/
def StayingIsForced : Prop :=
  ∀ {n : ℕ} {F : Set (Fin (n + 3) → ℝ)} {p q : Fin (n + 3) → ℝ} {a : Fin (n + 3)}, p ∈ F → q ∈ F →
    IsProbVec p → IsProbVec q → 0 < p a → 0 < q a → stayLaw p q a ∈ F →
    ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)}, IsCalibratedOn F μ S → IsStableOn F μ S →
      (∀ᵐ ω ∂μ, S (stayLaw p q a) ω = a ↔ S p ω = a ∧ S q ω = a) ∧
        μ.real {ω | S p ω = a ∧ S q ω = a} = agreementCell p q a

/-- **A short list settles this for all tokens.** For two positive laws `p` and `q` on `n + 3`
tokens there are at most `n + 1` further positive laws such that every sampler that is exact and
stable on the whole list gives both answers the token `a` with the same probability as Gumbel-max,
for every `a`. -/
def FewLawsForceStaying : Prop :=
  ∀ {n : ℕ} {p q : Fin (n + 3) → ℝ}, IsProbVec p → IsProbVec q → IsFullSupport p →
    IsFullSupport q →
    ∃ L : Finset (Fin (n + 3) → ℝ), #L ≤ n + 1 ∧ (∀ r ∈ L, IsProbVec r ∧ IsFullSupport r) ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)}, IsCalibratedOn ({p, q} ∪ L) μ S →
        IsStableOn ({p, q} ∪ L) μ S →
        ∀ a, μ.real {ω | S p ω = a ∧ S q ω = a} = agreementCell p q a

/-- **When a finite list forces a pairing, with zeros.** Let `F` be a finite list of laws on at
least three tokens, and let `p` and `q` be in `F`. The joint law of the two answers is forced if and
only if `p` or `q` puts all mass on one token, or `F` contains a law from which `p` and `q` arise by
lowering at most one token each. -/
def PairIsForcedIffLowersOne : Prop :=
  ∀ {n : ℕ} {F : Set (Fin (n + 3) → ℝ)}, F.Finite → (∀ r ∈ F, IsProbVec r) → ∀ p ∈ F, ∀ q ∈ F,
    (PairIsForced.{u} F p q ↔
      (∃ a, p a = 1) ∨ (∃ a, q a = 1) ∨ ∃ m ∈ F, LowersOne m p ∧ LowersOne m q)

/-- **No finite list is enough.** Let `p` and `q` be laws on at least three tokens, neither with all
mass on one token. If they do not both arise from one law by lowering at most one token each, then
no finite list of laws forces the joint law of the two answers. Laws of the list may have zeros. -/
def NoFiniteListIsEnough : Prop :=
  ∀ {n : ℕ} {p q : Fin (n + 3) → ℝ}, (∀ a, p a ≠ 1) → (∀ a, q a ≠ 1) →
    (¬∃ m, IsProbVec m ∧ LowersOne m p ∧ LowersOne m q) →
    ∀ F : Set (Fin (n + 3) → ℝ), F.Finite → (∀ r ∈ F, IsProbVec r) → p ∈ F → q ∈ F →
      ¬PairIsForced.{u} F p q

end WhichStep.Replay
