module

public import WhichStep.Replay.LabelsStatement
public import WhichStep.Replay.OnlyGumbel

/-! # A method that agrees like Gumbel-max names the tokens

This file proves `LabelsAreTokens`. Two Gumbel-max samplers never agree on two different point
masses, so the values at the point masses are different names. The value at `p` is the name of the
token `a` with probability `p a`. These numbers add up to one, so the value at `p` is always one of
the names. The named token is a draw from `p`, and two named tokens agree exactly if the values do.
By `onlyGumbel` the named tokens have the joint law of Gumbel-max.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Decision (isProbVec_single)
open Basic.Probability (IsProbVec)
open Basic.Sampling (clocks draw draw_isCalibratedOn)

universe u v

/-- Gumbel-max draws the token `a` from `p` with probability `p a`. -/
private theorem clocks_draw {n : ℕ} {p : Fin (n + 3) → ℝ} (hp : IsProbVec p) (a : Fin (n + 3)) :
    clocks (Fin (n + 3)) {z | draw p z = a} = ENNReal.ofReal (p a) := by
  rw [← draw_isCalibratedOn p hp a, ofReal_measureReal]

/-- Two Gumbel-max samplers, for `p` and for the point mass at `a`, agree with probability
`p a`. -/
private theorem clocks_draw_single {n : ℕ} {p : Fin (n + 3) → ℝ} (hp : IsProbVec p)
    (a : Fin (n + 3)) :
    clocks (Fin (n + 3)) {z | draw p z = draw (Pi.single a 1) z} = ENNReal.ofReal (p a) := by
  have sure : ∀ᵐ z ∂clocks (Fin (n + 3)), draw (Pi.single a 1) z = a := by
    have one := clocks_draw (isProbVec_single a) a
    rw [Pi.single_eq_same, ENNReal.ofReal_one] at one
    exact (mem_ae_iff_prob_eq_one
      (Basic.Sampling.draw_measurableFibres (Pi.single a 1) a)).mpr one
  rw [← clocks_draw hp a]
  exact measure_congr (sure.mono fun z hz => Iff.of_eq (congrArg (draw p z = ·) hz))

theorem labelsAreTokens : LabelsAreTokens.{u, v} := by
  intro Ω _ μ _ n W f meas agree
  let δ : Fin (n + 3) → Fin (n + 3) → ℝ := fun a => Pi.single a 1
  have hδ (a) : IsProbVec (δ a) := isProbVec_single a
  have named {p} (hp : IsProbVec p) (a) : μ {ω | f p ω = f (δ a) ω} = ENNReal.ofReal (p a) :=
    (agree p (δ a) hp (hδ a)).trans (clocks_draw_single hp a)
  have apart : ∀ᵐ ω ∂μ, ∀ a b, f (δ a) ω = f (δ b) ω → a = b := by
    refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ?_
    by_cases ab : a = b
    · exact .of_forall fun ω _ => ab
    · have zero := named (hδ a) b
      rw [show δ a b = 0 from Pi.single_eq_of_ne (Ne.symm ab) 1, ENNReal.ofReal_zero] at zero
      exact (measure_eq_zero_iff_ae_notMem.mp zero).mono fun ω no eq => absurd eq no
  have one {p} (hp : IsProbVec p) : ∀ᵐ ω ∂μ, ∃ a, f p ω = f (δ a) ω := by
    have disjoint : Pairwise (Function.onFun (AEDisjoint μ) fun a => {ω | f p ω = f (δ a) ω}) :=
      fun a b ab => measure_eq_zero_iff_ae_notMem.mpr
        (apart.mono fun ω inj both => ab (inj a b (both.1.symm.trans both.2)))
    have full : μ (⋃ a, {ω | f p ω = f (δ a) ω}) = 1 := by
      rw [measure_iUnion₀ disjoint fun a => (meas p (δ a) hp (hδ a)).nullMeasurableSet,
        tsum_fintype, Finset.sum_congr rfl fun a _ => named hp a,
        ← ENNReal.ofReal_sum_of_nonneg fun a _ => hp.1 a, hp.2, ENNReal.ofReal_one]
    filter_upwards [(mem_ae_iff_prob_eq_one
      (MeasurableSet.iUnion fun a => meas p (δ a) hp (hδ a))).mpr full] with ω h
    exact mem_iUnion.mp h
  -- the named token, as a measurable function of the noise
  have pick (p) : ∃ s : Ω → Fin (n + 3), Measurable s ∧
      (IsProbVec p → ∀ᵐ ω ∂μ, f p ω = f (δ (s ω)) ω) := by
    by_cases hp : IsProbVec p
    swap
    · exact ⟨fun _ => 0, measurable_const, fun h => absurd h hp⟩
    let t : Fin (n + 3) → Set Ω := fun a =>
      {ω | f p ω = f (δ a) ω} \ ⋃ b, ⋃ _ : b ≠ a, {ω | f p ω = f (δ b) ω}
    have mt (a) : MeasurableSet (t a) := (meas p (δ a) hp (hδ a)).diff <|
      .iUnion fun b => .iUnion fun _ => meas p (δ b) hp (hδ b)
    obtain ⟨s, ms, hs⟩ := exists_measurable_piecewise t mt (fun a _ => a)
      (fun a => measurable_const) fun a b ab ω hω => by
        exact absurd (mem_iUnion₂.mpr ⟨b, ab.symm, hω.2.1⟩) hω.1.2
    refine ⟨s, ms, fun _ => ?_⟩
    filter_upwards [one hp, apart] with ω ⟨a, ha⟩ inj
    have mem : ω ∈ t a := ⟨ha, fun h => by
      obtain ⟨b, ba, hb⟩ := mem_iUnion₂.mp h
      exact ba (inj b a (hb.symm.trans ha))⟩
    rw [hs a mem]
    exact ha
  choose S mS name using pick
  have exact_ : Basic.BanInvariance.Exact μ S := by
    intro p hp a
    rw [measureReal_def, ← ENNReal.toReal_ofReal (hp.1 a), ← named hp a]
    refine congrArg _ (measure_congr ?_)
    filter_upwards [name p hp, apart] with ω h inj
    exact ⟨fun e => e ▸ h, fun e => inj _ _ (h.symm.trans e)⟩
  refine ⟨apart.mono fun ω inj a b => inj a b, S, mS, exact_, name, ?_⟩
  refine (onlyGumbel mS mS exact_ exact_ fun p q hp hq => ?_).1
  rw [← agree p q hp hq]
  refine (measure_congr ?_).le
  filter_upwards [name p hp, name q hq, apart] with ω h h' inj
  exact ⟨fun e => inj _ _ (h.symm.trans (e.trans h')),
    fun e => h.trans ((congrArg (fun a => f (δ a) ω) e).trans h'.symm)⟩

end WhichStep.Replay
