module

public import WhichStep.Replay.Examples.TwoFairBits
public import WhichStep.Replay.ReplayPrice

/-! # Paying for a step that leaves the rerun mean unchanged

Two fair bits follow an edit. Success means that they differ. Replay with a bias at the
last bit only. The earlier bit now moves the expected outcome by `1/8` either way.
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open Basic.Choice (boolSign)
open Basic.Probability (IsRowStochastic)
open Basic.Sequence (before)
open MeasureTheory ProbabilityTheory Set
open Basic.Testing (asked testingCost)
open scoped ENNReal

universe w z

/-- **The first of two fair bits has a positive price.** The original demand for this
step is zero. Leaning the last coin by `1/4` gives a replay demand of `1/64` for the first,
and the price theorem applies to this very same agent. -/
theorem stillStep_replayPrice :
    let s := fun _ : Fin 3 => false
    let β : ℕ → ℝ := Pi.single 2 (1 / 4 : ℝ)
    let J := leanRows fairBits (fun _ => boolSign) β
    moveNeed fairBits laterBitsDiffer s 0 true 1 = 0 ∧
    meanMove J laterBitsDiffer s 0 true 1 = 1 / 8 ∧
    replayNeed J β laterBitsDiffer s 0 true 1 = 1 / 64 ∧
    ReplayPrice.{0, w, z} fairBits J β laterBitsDiffer s 0 true := by
  intro s β J
  have pos (r : Fin 3) : 0 < fairBits (before [] s r) (s r) := by norm_num [fairBits]
  have lean : IsLean fairBits s β := by
    have h := isLean_single stillStep_needs_noise.1 pos (2 : Fin 3)
      (x := 1 / 4) (by norm_num) (by norm_num [taken, fairBits])
    exact h
  have dir : IsDirection fairBits (fun _ => boolSign) := by
    constructor
    · intro h b
      cases b <;> norm_num [boolSign]
    · intro h
      norm_num [fairBits, Fintype.sum_bool, boolSign]
  have rows : IsRowStochastic J := by
    intro h
    constructor
    · intro b
      by_cases e : h.length = 2 <;> cases b <;>
        norm_num [J, leanRows, β, fairBits, boolSign, e, Pi.single_apply]
    · by_cases e : h.length = 2 <;>
        norm_num [J, leanRows, β, fairBits, Fintype.sum_bool, boolSign, e, Pi.single_apply]
  have move : meanMove J laterBitsDiffer s 0 true 1 = 1 / 8 := by
    change value J (fun h => ∑ b, J h b *
      |value J laterBitsDiffer 1 (h ++ [b]) - value J laterBitsDiffer 2 h|) 0 [true] = _
    norm_num [value_at_end, value_one_step, Fintype.sum_bool, J, leanRows, fairBits,
      laterBitsDiffer, boolSign, β, Pi.single_apply]
  refine ⟨?_, move, ?_, replayPrice stillStep_needs_noise.1 pos dir lean rows rfl
    laterBitsDiffer (by decide)⟩
  · have still : meanMove fairBits laterBitsDiffer s 0 true 1 = 0 := by
      change value fairBits (fun h => ∑ b, fairBits h b *
        |value fairBits laterBitsDiffer 1 (h ++ [b]) - value fairBits laterBitsDiffer 2 h|)
          0 [true] = _
      simp [value_at_end, stillStep_needs_noise.2.1]
    simp [moveNeed, still]
  · have prob : taken J s (1 : Fin 3) = 1 / 2 := by
      rw [taken_fin]
      simp [J, leanRows, length_before_nil, β, fairBits]
    rw [replayNeed, moveNeed, move, prob]
    norm_num [β, Pi.single_apply]

/-- **A bound on the draws at the first bit itself.** Even with all off-record answers
given, adaptive methods for this one agent need order `1 / ε²` draws there on average. -/
theorem stillStep_draws :
    let s := fun _ : Fin 3 => false
    ∃ (U₀ : Type) (_ : MeasurableSpace U₀) (μ₀ : Measure U₀) (f₀ : List Bool → U₀ → Bool),
      IsProbabilityMeasure μ₀ ∧ IsSampler fairBits 3 μ₀ f₀ ∧
      ∀ {ε δ : ℝ}, ε ∈ Ioo (0 : ℝ) (1 / 128) → δ ∈ Ioo (0 : ℝ) (1 / 2) →
      ∀ {C : Type z} [MeasurableSpace C] {κ : Measure C} [IsProbabilityMeasure κ]
        {M : C → OffRecord s → LookMethod Bool 3 (Fin 3)}, (∀ x, IsMeasurableMethod (M x)) →
        (∀ {U : Type} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
          {f : List Bool → U → Bool}, IsSampler fairBits 3 μ f →
          IsRight Look.draw f s μ κ M (blame μ f laterBitsDiffer s 0 true) ε δ) →
        ENNReal.ofReal (testingCost δ / (640 * ε ^ 2)) ≤
          ∫⁻ x, ∫⁻ ω, asked (carryOut Look.draw f₀ s) (M x (offRecord f₀ s ω)) (.inl 1) ω
            ∂supply μ₀ 3 ∂κ := by
  intro s
  obtain ⟨_, move, need, U, inst, μ, f, prob, sampler, _, price⟩ :=
    stillStep_replayPrice.{0, z}
  refine ⟨U, inst, μ, f, prob, sampler, ?_⟩
  intro ε δ hε hδ C _ κ _ M hM right
  have bound := (price (c := fun _ => 1) (fun _ => one_pos) hε.1 hδ hM right).1 1
    (by rw [need]; norm_num) (by
      rw [move]
      norm_num [taken, fairBits]
      linarith [hε.2])
  rw [need, show testingCost δ / (10 * ε ^ 2) * (1 / 64) = testingCost δ / (640 * ε ^ 2) by
    ring] at bound
  refine bound.trans (le_of_eq (lintegral_congr fun x => lintegral_congr fun ω => ?_))
  rw [Finset.sum_eq_single (1 : Fin 3)]
  · simp [s, Look.draw, Look.maxTrials]
  · intro i _ ne
    simp [Look.draw, Look.maxTrials, ne]
  · simp

end WhichStep.Replay.Examples
