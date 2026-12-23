module

public import WhichStep.Replay.PairingOnLawsStatement

/-! # Long lists of laws nearly force a pairing: the statement

If it takes more than one raise and one lowering to get from the law `p` to the law `q`, no finite
list of laws forces the joint law of the two answers. `LongListsComeClose` says that long lists come
close. The list has all laws whose log-odds are multiples of a number `h` and have at most the size
`2 * L`, also the laws on fewer tokens. A smaller `h` and a larger `L` leave less room, with an
explicit bound. The proof is in `LongLists`.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open Basic.Probability (IsFullSupport IsProbVec totalVariation)
open Basic.Sampling (IsCalibratedOn MeasurableFibres sharedNoiseTable)

universe u v

/-- The log-odds between any two tokens of positive probability are multiples of `h` and have at
most the size `L`. -/
def OddsOnGrid {V : Type*} (h L : ℝ) (r : V → ℝ) : Prop :=
  ∀ a b, 0 < r a → 0 < r b →
    (∃ z : ℤ, Real.log (r a / r b) = z * h) ∧ |Real.log (r a / r b)| ≤ L

/-- All laws, also those on fewer tokens, whose log-odds are multiples of `h` of size at most
`L`. -/
def gridList {V : Type*} [Fintype V] (h L : ℝ) : Set (V → ℝ) :=
  {r | IsProbVec r ∧ OddsOnGrid h L r}

/-- **Long lists come close.** Let `L = k * h` be a multiple of `h > 0`, and let `p` and `q` be laws
on `n + 3` tokens, all of positive probability, whose log-odds are multiples of `h` of size at most
`L`. The list of all laws whose log-odds are multiples of `h` of size at most `2 * L` is finite. Any
two samplers that are exact and stable on this list give joint laws to their answers to `p` and `q`
with at most the total variation distance `(n + 2) * (n + 1) / 2 * h + (n + 2) * exp (-L)`. -/
def LongListsComeClose : Prop :=
  ∀ {n : ℕ} (k : ℕ) {h : ℝ}, 0 < h →
    (gridList h (2 * (k * h)) : Set (Fin (n + 3) → ℝ)).Finite ∧
    ∀ {p q : Fin (n + 3) → ℝ}, IsProbVec p → IsProbVec q → IsFullSupport p → IsFullSupport q →
      OddsOnGrid h (k * h) p → OddsOnGrid h (k * h) q →
    ∀ {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}
      {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
      {S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)} {S' : (Fin (n + 3) → ℝ) → Ω' → Fin (n + 3)},
      (∀ r, MeasurableFibres (S r)) → (∀ r, MeasurableFibres (S' r)) →
      IsCalibratedOn (gridList h (2 * (k * h))) μ S →
      IsCalibratedOn (gridList h (2 * (k * h))) μ' S' →
      IsStableOn (gridList h (2 * (k * h))) μ S → IsStableOn (gridList h (2 * (k * h))) μ' S' →
      totalVariation (fun x : Fin (n + 3) × Fin (n + 3) => sharedNoiseTable μ (S p) (S q) x.1 x.2)
          (fun x => sharedNoiseTable μ' (S' p) (S' q) x.1 x.2) ≤
        (n + 2) * (n + 1) / 2 * h + (n + 2) * Real.exp (-(k * h))

end WhichStep.Replay
