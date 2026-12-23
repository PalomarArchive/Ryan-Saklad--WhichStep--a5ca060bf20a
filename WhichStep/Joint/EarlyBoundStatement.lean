module

public import WhichStep.Joint.EarlyAccuracyStatement
public import WhichStep.Joint.EarlyLabelsCount
public import WhichStep.Joint.EarlyPassStatement

/-! # Additive accuracy at arbitrary horizons with few early choices -/

@[expose] public section

namespace WhichStep.Joint.EarlyPass

open Basic.Sequence Basic.Probability
open EarlyDefaults EarlyComponents EarlySlots PassGrid EarlyLabels
open scoped Classical

set_option synthInstance.maxSize 4096 in
/-- **Bounded early uncertainty.** The upper estimate is the minimum feasible guess
score plus three eighths of the target tolerance. Some actual conditional probability
is at most the estimate, and the estimate is within the target tolerance of the
minimum. The number of guesses depends only on the tolerance and the number of early
choice sites. The theorem counts guesses, leaving the cost of solving each linear
program separate. -/
def BoundedPass : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V},
    IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
    ∀ {g : List V → Bool}, g (List.ofFn s) = false →
    ∀ (D : Finset (Fin T)) (r u : Fin T), r < u → u ∉ D →
    (∀ i : Fin T, r < i → i < u → ¬ Varies K s D i) →
    (∀ i j, u < i → u < j → Varies K s D i → Varies K s D j → i = j) →
    ∀ (A : (i : Fin T) → Finset (Fin i → V)) (d : (i : Fin T) → StepRow V i)
      (I : Finset (Fin T)) (b : Fin T → ℝ), (∀ i ∈ I, i < r) →
      (∀ i ∈ I, b i ∈ Set.Icc (0 : ℝ) 1 ∧ SmallExceptions K s i (A i) (d i) (b i)) →
      ∀ ε : ℝ, 0 < ε → (∑ i ∈ I, b i) ≤ ε / 8 →
      let P := tree K s D r A d I
      let n := P.sites.card + 1
      let δ := ε / 8
      let m := columns δ
      let M := slots n δ
      let N := resolution n δ
      let Q := precision n δ
      let τ := cutoff n δ
      Fintype.card (Guess m M N Q τ P) ≤ guessBound ((4 ^ m) ^ M) n N Q ⌊1 / τ⌋₊ ∧
      ∃ (charge : Group V T → (Fin M → Grid m) → ℝ)
        (pen : ↥P.sites → V → (Fin M → Grid m) → Fin (N + 1)) (v p w : ℝ),
        (∀ x σ, ∃ t, IsLeast (chargeValues K s r P.group
          (EarlyProfiles.profile K s g D r u) x σ) t ∧
          ⌈(N : ℝ) * t⌉₊ ≤ N ∧ charge x σ = (⌈(N : ℝ) * t⌉₊ : ℝ) / N) ∧
        (∀ i x l, charge (some (i.val, x)) l = fee (encode P.tag pen i x l)) ∧
        IsLeast (guessScores K P charge pen Q τ) v ∧
        IsLeast (attainable K s (Pass g D)) p ∧ w ∈ attainable K s (Pass g D) ∧
        p ≤ w ∧ w ≤ v + 3 * δ ∧ v + 3 * δ ≤ p + 7 * δ ∧ p + 7 * δ ≤ p + ε

end WhichStep.Joint.EarlyPass
