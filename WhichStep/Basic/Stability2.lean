module

public import WhichStep.Basic.InverseCDF

/-! # Samplers for three tokens that are nearly stable, part 2 -/

@[expose] public section

section

/-! ## A square-root lower bound on robust ban stability -/

namespace WhichStep.Basic.Stability.Jitter

open Probability (IsProbVec)
open MeasureTheory Set
open Probability (IsCoupling disagreement totalVariation)

noncomputable section

private theorem cells_of_reverse (s : ℝ) (J : Choice.ThreeToken → Choice.ThreeToken → ℝ)
    (couple : IsCoupling (balancedRow 0) (balancedRow s) J) (r : ℝ) (reverse : J 1 0=r) :
    J 0 0=1/2-s-r ∧ J 0 1=s+r ∧ J 1 0=r ∧ J 1 1=1/2-r ∧
      (∀ a, J 2 a=0) ∧ (∀ a, J a 2=0) := by
  have left (a : Choice.ThreeToken) : J 2 a=0 := Ternary.entries_zero couple _ _ (Or.inl rfl)
  have right (a : Choice.ThreeToken) : J a 2=0 := Ternary.entries_zero couple _ _ (Or.inr rfl)
  have row0 := couple.row 0
  have row1 := couple.row 1
  have col0 := couple.col 0
  rw [Fin.sum_univ_three] at row0 row1 col0
  change J 0 0+J 0 1+J 0 2=1/2-0 at row0
  change J 1 0+J 1 1+J 1 2=1/2+0 at row1
  change J 0 0+J 1 0+J 2 0=1/2-s at col0
  rw [right 0] at row0
  rw [reverse,right 1] at row1
  rw [reverse,left 0] at col0
  exact ⟨by linarith,by linarith,reverse,by linarith,left,right⟩

theorem balanced_tv {s : ℝ} (s0 : 0 ≤ s) :
    totalVariation (balancedRow 0) (balancedRow s)=s := by
  unfold totalVariation
  rw [Fin.sum_univ_three]
  change (|1/2-0-(1/2-s)|+|1/2+0-(1/2+s)|+|0-(0:ℝ)|)/2=s
  rw [show (1:ℝ)/2-0-(1/2-s)=s by ring,show (1:ℝ)/2+0-(1/2+s)=-s by ring,
    abs_neg,abs_of_nonneg s0,sub_self,abs_zero]
  ring

/-- For every edit inside the perturbation band, the calibrated law has
a reverse cell of mass `s`, and differs from Gumbel-max in TV by `2*s`. -/
theorem exact_witness_laws {w s : ℝ} (s0 : 0 ≤ s) (sw : s ≤ w) (w8 : w ≤ 1/8) :
    let J := Ternary.pairAtom (pairTapeLaw.prod Sampling.uniformRank) (calibrated w) (balancedRow 0) (balancedRow s)
    let K := Sampling.raceTable (balancedRow 0) (balancedRow s)
    J 1 0=s ∧ totalVariation (fun ab : Choice.ThreeToken × Choice.ThreeToken => J ab.1 ab.2) (fun ab => K ab.1 ab.2)=2*s ∧
      disagreement J=3*s ∧ disagreement K=s := by
  dsimp only
  let p := balancedRow 0
  let q := balancedRow s
  let J := Ternary.pairAtom (pairTapeLaw.prod Sampling.uniformRank) (calibrated w) p q
  let K := Sampling.raceTable p q
  have vp : IsProbVec p := balanced_valid (by norm_num) (by norm_num)
  have vq : IsProbVec q := balanced_valid s0 (sw.trans w8)
  have j := Ternary.pairAtom_coupling (pairTapeLaw.prod Sampling.uniformRank) (calibrated w)
    (fun r a => calibrated_measurable w r (measurableSet_singleton a))
    (calibrated_exact w) p q vp vq
  have k := Sampling.raceTable_coupling p q ⟨vp.1, vp.2⟩ ⟨vq.1, vq.2⟩
  have jr : J 1 0=s := reverse_cell s0 sw w8
  have kr : K 1 0=0 := by
    apply InverseCDF.no_crossed_reversal p q vp vq (by decide)
    change (1/2-s)*(1/2+0) ≤ (1/2+s)*(1/2-0)
    linarith
  obtain ⟨j00,j01,j10,j11,j2,j'2⟩ := cells_of_reverse s J j s jr
  obtain ⟨k00,k01,k10,k11,k2,k'2⟩ := cells_of_reverse s K k 0 kr
  change J 1 0=s ∧ totalVariation (fun ab : Choice.ThreeToken × Choice.ThreeToken => J ab.1 ab.2)
    (fun ab => K ab.1 ab.2)=2*s ∧ disagreement J=3*s ∧ disagreement K=s
  refine ⟨jr,?_,?_,?_⟩
  · unfold totalVariation
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three,j00,j01,j10,j11,j2,j'2,k00,k01,k10,k11,k2,k'2]
    have b : (s+s:ℝ)-(s+0)=s := by ring
    simp only [b,sub_zero,sub_self,abs_zero,abs_of_nonneg s0]
    ring_nf
    rw [abs_neg,abs_of_nonneg s0]
    ring
  · have e : disagreement J=J 0 1+J 1 0 := by
      simp [disagreement,Fin.sum_univ_three,j2,j'2]
    rw [e,j01,jr]
    ring
  · have e : disagreement K=K 0 1+K 1 0 := by
      simp [disagreement,Fin.sum_univ_three,k2,k'2]
    rw [e,k01,kr]
    ring

end

end WhichStep.Basic.Stability.Jitter

end

section

/-! ## A bound on the probability of changing a retained token

The two survival curves agree at the central rank. On either side of that rank
the lower curve can only fall. The masses under its two adjacent slices therefore
differ by at most the width of one slice times the maximum fall.
-/

namespace WhichStep.Basic.Stability.Jitter

open MeasureTheory Set
open Choice (ThreeToken)
open Sampling (uniformRank raceTable)
open Probability (IsProbVec totalVariation disagreement)
open BanInvariance (Exact ApproxBanAt pairViolation restrictLaw)
open Ternary (pairAtom)

/-- A survival curve from a centre of at least one quarter to a rank of at
least one eighth has secant slope bounded by two, uniformly in the rate. -/
theorem cut_band_slope {s c v : ℝ} (hs : 0 ≤ s) (hc : 1 / 4 ≤ c) (hv : 1 / 8 ≤ v) :
    |cut s v - cut s c| ≤ 2 * |v - c| := by
  let f (x : ℝ) := 1 + s * x
  have inc : Monotone f := fun x y xy => add_le_add_right (mul_le_mul_of_nonneg_left xy hs) _
  have h₁ : 0 < f (1 / 8) := by unfold f; positivity
  have h₂ : 0 < f (1 / 4) := by unfold f; positivity
  have hv' := h₁.trans_le (inc hv)
  have hc' := h₂.trans_le (inc hc)
  have factor : cut s v - cut s c =
      s * (1 / f v + 1 / f c) / (f v * f c) * (c - v) := by
    change 1 / (f v)^2 - 1 / (f c)^2 = _
    field_simp
    unfold f
    ring
  have bound : s * (1 / f v + 1 / f c) / (f v * f c) ≤ 2 := by
    calc
      _ ≤ s * (1 / f (1 / 8) + 1 / f (1 / 4)) / (f (1 / 8) * f (1 / 4)) := by
        gcongr <;> exact inc (by assumption)
      _ ≤ 2 := by
        field_simp
        unfold f
        linarith only [sq_nonneg (s / 8 - 1), pow_nonneg hs 3, pow_nonneg hs 4]
  rw [factor, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ s * (1 / f v + 1 / f c) / (f v * f c)), abs_sub_comm c v]
  exact mul_le_mul_of_nonneg_right bound (abs_nonneg _)

private theorem area_bounds {g : ℝ → ℝ} {a b l u : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) (m : Measurable g)
    (valid : ∀ x ∈ Ico a b, g x ∈ Icc 0 1) (range : ∀ x ∈ Ico a b, g x ∈ Icc l u) :
    pairTapeLaw.real (below (Ico a b) g) ∈ Icc ((b - a) * l) ((b - a) * u) := by
  have ig : IntegrableOn g (Ico a b) uniformRank := by
    apply (integrable_const (1 : ℝ)).mono' m.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := uniformRank) measurableSet_Ico] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (valid v hv).1]
    exact (valid v hv).2
  have lo := setIntegral_mono_on (integrable_const l).integrableOn ig measurableSet_Ico
    (fun x hx => (range x hx).1)
  have hi := setIntegral_mono_on ig (integrable_const u).integrableOn measurableSet_Ico
    (fun x hx => (range x hx).2)
  rw [setIntegral_const, rank_length ha hb hab, smul_eq_mul] at lo hi
  rw [below_mass measurableSet_Ico m valid]
  exact ⟨lo, hi⟩

private theorem band_bounds {s t c w : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (lo : 1 / 4 ≤ c) (hi : c ≤ 3 / 4) (hw : 0 ≤ w) (small : w ≤ 1 / 8)
    (eq : s * c = t * (1 - c)) :
    pairTapeLaw.real {z : RankPair | z.1 ∈ Ico (c-w) (c+w) ∧
      lowCut s t z.1 ≤ z.2 ∧ z.2 < highCut s t z.1} ≤ 8 * w^2 ∧
    |pairTapeLaw.real (below (Ico (c-w) c) (lowCut s t)) -
      pairTapeLaw.real (below (Ico c (c+w)) (lowCut s t))| ≤ 2 * w^2 := by
  have valid (x : ℝ) (hx : x ∈ Ico (c-w) (c+w)) : x ∈ Icc 0 1 :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have both (x : ℝ) (hx : x ∈ Ico (c-w) (c+w)) :
      cut s c - 2 * w ≤ lowCut s t x ∧ highCut s t x ≤ cut s c + 2 * w := by
    have a := abs_le.mp (cut_band_slope hs lo (show 1 / 8 ≤ x by linarith [hx.1]))
    have h := cut_band_slope ht (show 1 / 4 ≤ 1 - c by linarith)
      (show 1 / 8 ≤ 1 - x by linarith [hx.2])
    rw [show cut t (1 - c) = cut s c by unfold cut; rw [eq],
      show (1 - x) - (1 - c) = c - x by ring, abs_sub_comm c x] at h
    have b := abs_le.mp h
    have near : |x - c| ≤ w := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact ⟨le_min (by linarith [a.1]) (by linarith [b.1]),
      max_le (by linarith [a.2]) (by linarith [b.2])⟩
  have slope (x : ℝ) (hx : x ∈ Ico (c-w) (c+w)) :
      lowCut s t x ∈ Icc (cut s c - 2 * w) (cut s c) := by
    refine ⟨(both x hx).1, ?_⟩
    rcases le_total c x with h | h
    · exact (min_le_left _ _).trans (survival_antitone
        (mul_nonneg hs (by linarith)) (mul_le_mul_of_nonneg_left h hs))
    · apply (min_le_right _ _).trans
      rw [show cut s c = cut t (1 - c) by unfold cut; rw [eq]]
      exact survival_antitone (mul_nonneg ht (by linarith))
        (mul_le_mul_of_nonneg_left (by linarith) ht)
  constructor
  · have strip := band_strip_le (d := 4 * w) (by linarith : 0 ≤ c-w)
      (by linarith : c+w ≤ 1) (by linarith) (measurable_lowCut s t) (measurable_highCut s t)
      (fun x hx => lowCut_mem hs ht (valid x hx))
      (fun x hx => highCut_mem hs ht (valid x hx))
      (fun _ _ => (min_le_left _ _).trans (le_max_left _ _))
      (fun x hx => by linarith [(both x hx).1, (both x hx).2])
    exact strip.trans_eq (by ring)
  · have slice (a b : ℝ) (h : Ico a b ⊆ Ico (c-w) (c+w))
        (ha : 0 ≤ a) (hb : b ≤ 1) (hab : b - a = w) :
        pairTapeLaw.real (below (Ico a b) (lowCut s t)) ∈
          Icc (w * (cut s c - 2 * w)) (w * cut s c) := by
      have m := area_bounds ha hb (by linarith) (measurable_lowCut s t)
        (fun x hx => lowCut_mem hs ht (valid x (h hx))) (fun x hx => slope x (h hx))
      rw [hab] at m
      exact m
    have l := slice (c-w) c (Ico_subset_Ico le_rfl (by linarith))
      (by linarith) (by linarith) (by ring)
    have r := slice c (c+w) (Ico_subset_Ico (by linarith) le_rfl)
      (by linarith) (by linarith) (by ring)
    exact abs_le.mpr ⟨by linarith [l.1,r.2], by linarith [l.2,r.1]⟩

private theorem raw_bounds {w : ℝ} (hw : 0 ≤ w) (small : w ≤ 1 / 8)
    (p : Row) (vp : IsProbVec p) :
    pairTapeLaw.real (betweenCuts w p) ≤ 8 * w^2 ∧
      totalVariation (original pairTapeLaw (raw w) p) p ≤ 2 * w^2 := by
  by_cases h : 1 / 4 ≤ share p ∧ share p ≤ 3 / 4
  · obtain ⟨a,b⟩ := window_has_pair p h
    have ab : p 0+p 1 ≠ 0 := (add_pos (lt_of_le_of_ne (vp.1 0) (Ne.symm a))
      (lt_of_le_of_ne (vp.1 1) (Ne.symm b))).ne'
    have balance : p 2 / p 1 * share p = p 2 / p 0 * (1 - share p) := by
      unfold share
      field_simp
      ring
    have r := band_bounds (div_nonneg (vp.1 2) (vp.1 1)) (div_nonneg (vp.1 2) (vp.1 0))
      h.1 h.2 hw small balance
    rw [raw_calibration_slices w hw p vp h]
    refine ⟨(measureReal_mono ?_).trans r.1, r.2⟩
    intro z hz
    change flipped w (share p) z.1 ∧ min (leftCut p z.1) (rightCut p z.1) ≤ z.2 ∧
      z.2 < max (leftCut p z.1) (rightCut p z.1) at hz
    rw [leftCut, ite_eq_right a, rightCut, ite_eq_right b, min_comm, max_comm] at hz
    exact ⟨hz.1.2.2,hz.2⟩
  · have empty : betweenCuts w p = ∅ := by
      ext z
      exact iff_of_false (fun hz => h ⟨hz.1.1,hz.1.2.1⟩) (notMem_empty z)
    rw [empty, measureReal_empty, raw_calibration_outside w p vp h]
    simp only [totalVariation, sub_self, abs_zero, Finset.sum_const_zero, zero_div]
    exact ⟨by positivity, by positivity⟩

/-- On every ternary distribution the calibrated sampler changes a retained
token under any one-token removal with probability at most twelve times
the square of the perturbation width. -/
theorem calibrated_pair_ban {w : ℝ} (hw : 0 ≤ w) (small : w ≤ 1 / 8)
    (p : Row) (vp : IsProbVec p) :
    ApproxBanAt (pairTapeLaw.prod uniformRank) (calibrated w) p (12 * w^2) := by
  intro S card mass
  have vq := mask_valid p vp S mass
  obtain ⟨strip,cp⟩ := raw_bounds hw small p vp
  have inc : ∀ᵐ z ∂pairTapeLaw,
      z ∈ pairViolation (raw w) p S → z ∈ betweenCuts w p := by
    filter_upwards [rank_support] with z hz test
    by_contra off
    exact test.2 (off_strip_ban w p vp S card mass z hz off test.1)
  have old := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae inc)).trans strip
  have r := repaired_ban_le pairTapeLaw (raw w) (measurable_raw w) p vp S vq (8 * w^2) old
  have cq := (raw_bounds hw small (restrictLaw p S) vq).2
  unfold pairViolation
  simp only [calibrated, dite_eq_left vp, dite_eq_left vq]
  exact r.trans (by linarith)

/-- An exact ternary sampler with pair-ban error at most 12w² and two rows
at distance w whose paired law differs in total variation by 2w from
shared Gumbel-max. Their disagreement probabilities are 3w and w. -/
theorem square_root_witness_twelve (w : ℝ) (hw : 0 < w) (small : w ≤ 1 / 8) :
    Exact (pairTapeLaw.prod uniformRank) (calibrated w) ∧
    (∀ p, IsProbVec p →
      ApproxBanAt (pairTapeLaw.prod uniformRank) (calibrated w) p (12 * w^2)) ∧
    totalVariation (balancedRow 0) (balancedRow w) = w ∧
    let J := pairAtom (pairTapeLaw.prod uniformRank) (calibrated w)
      (balancedRow 0) (balancedRow w)
    let K := raceTable (balancedRow 0) (balancedRow w)
    J 1 0 = w ∧
      totalVariation (fun ab : ThreeToken × ThreeToken => J ab.1 ab.2)
        (fun ab => K ab.1 ab.2) = 2 * w ∧
      disagreement J = 3 * w ∧ disagreement K = w :=
  ⟨calibrated_exact w, calibrated_pair_ban hw.le small, balanced_tv hw.le,
    exact_witness_laws hw.le le_rfl small⟩

open Sampling (MeasurableFibres)
open BanInvariance (RemovalUpTo)

/-- For an exact sampler on three tokens, tests with two retained tokens
imply the same bound for arbitrary retained sets of positive mass. -/
theorem removalUpTo_of_pair_bans {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Row → Ω → ThreeToken} (meas : ∀ p, MeasurableFibres (S p))
    (cal : Exact μ S) {ε : ℝ} (nonneg : 0 ≤ ε)
    (ban : ∀ p, IsProbVec p → ApproxBanAt μ S p ε)
    (L : Finset Row) (laws : ∀ p ∈ L, IsProbVec p) : RemovalUpTo ε L μ S := by
  intro p incl M mass
  have vp := laws p incl
  change μ.real (pairViolation S p M) ≤ ε
  have bounds : M.card ≤ 3 := by simpa [ThreeToken] using M.card_le_univ
  interval_cases card : M.card
  · have e := Finset.card_eq_zero.mp card
    simp [e] at mass
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp card
    let q := restrictLaw p {i}
    have valid : IsProbVec q := mask_valid p vp {i} mass
    have pos : 0 < p i := by simpa using mass
    have one : q i = 1 := by
      simp [q, Probability.restrictLaw, pos.ne']
    have sub : pairViolation S p {i} ⊆ {ω | S q ω = i}ᶜ := by
      rintro ω ⟨hi, diff⟩ hq
      exact diff (Eq.trans hq (Finset.mem_singleton.mp hi).symm)
    apply (measureReal_mono sub).trans
    rw [measureReal_compl (meas q i), probReal_univ, cal q valid i, one, sub_self]
    exact nonneg
  · exact ban p vp M card mass
  · have full : M = Finset.univ := M.eq_univ_of_card (by simpa [ThreeToken] using card)
    have eq : restrictLaw p M = p := by
      rw [full]
      exact Probability.restrictLaw_univ vp
    simpa [pairViolation, eq] using nonneg

theorem ternaryRemovalLower : TernaryRemovalLower := by
  intro w hw small
  obtain ⟨cal, ban, tv, pair⟩ := square_root_witness_twelve w hw small
  have meas (p : Row) : MeasurableFibres (calibrated w p) :=
    fun a => calibrated_measurable w p (measurableSet_singleton a)
  exact ⟨⟨pairTapeLaw.prod uniformRank, [], calibrated w⟩, rfl,
    inferInstanceAs (IsProbabilityMeasure (pairTapeLaw.prod uniformRank)), cal, meas,
    removalUpTo_of_pair_bans meas cal (by positivity : 0 ≤ 12 * w^2) ban,
    balancedRow 0, balancedRow w, balanced_valid (by norm_num) (by norm_num),
    balanced_valid hw.le small, tv, pair.2.1⟩

end WhichStep.Basic.Stability.Jitter

end
