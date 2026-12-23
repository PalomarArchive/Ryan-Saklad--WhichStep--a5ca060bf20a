module

public import WhichStep.Basic.BanInvariance
public import WhichStep.Basic.Probability2
public import WhichStep.Basic.Transformer

/-! # Samplers for three tokens that are nearly stable -/

@[expose] public section

section

/-! ## One-rank calibration repair

Disintegrate a finite maximal coupling by its old token, then sample the
conditional row with one independent rank. The extra rank is shared
across all query rows. The violation estimate uses a union bound.
-/

namespace WhichStep.Basic.Stability

open Probability (IsProbVec)
open MeasureTheory ProbabilityTheory Set
open Probability (IsCoupling disagreement totalVariation totalVariation_eq)

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
local notation "Tok" => Fin (n+1)

variable (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (pick : (Fin (n+1) → ℝ) → Ω → Fin (n+1))

def original (p : Tok → ℝ) (a : Tok) : ℝ := μ.real {w | pick p w = a}

private theorem original_valid (p : Tok → ℝ) (meas : Measurable (pick p)) :
    IsProbVec (original μ pick p) := by
  let ν := μ.map (pick p)
  have prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff meas.aemeasurable).2 inferInstance
  have atoms (a : Tok) : original μ pick p a = ν.real {a} :=
    (map_measureReal_apply meas (measurableSet_singleton a)).symm
  refine ⟨fun a => measureReal_nonneg,?_⟩
  simp_rw [atoms]
  rw [sum_measureReal_singleton,Finset.coe_univ,probReal_univ]

set_option backward.privateInPublic true in
private theorem select_joint (r p : Tok → ℝ) (rv : IsProbVec r) (pv : IsProbVec p) :
    ∃ J, IsCoupling r p J ∧
      (∀ a, J a a = min (r a) (p a)) ∧ disagreement J = totalVariation r p :=
  Probability.maximal_coupling rv.1 pv.1 (rv.2.trans pv.2.symm)

set_option backward.privateInPublic true in
private def joint (r p : Tok → ℝ) (rv : IsProbVec r) (pv : IsProbVec p) : Tok → Tok → ℝ :=
  (select_joint r p rv pv).choose

private theorem joint_spec (r p : Tok → ℝ) (rv : IsProbVec r) (pv : IsProbVec p) :
    IsCoupling r p (joint r p rv pv) ∧
      (∀ a, joint r p rv pv a a = min (r a) (p a)) ∧
      disagreement (joint r p rv pv) = totalVariation r p :=
  (select_joint r p rv pv).choose_spec

set_option backward.privateInPublic true in
private def condRow (r p : Tok → ℝ) (rv : IsProbVec r) (pv : IsProbVec p) (a b : Tok) : ℝ :=
  if r a = 0 then p b else joint r p rv pv a b / r a

private theorem condRow_valid (r p : Tok → ℝ) (rv : IsProbVec r) (pv : IsProbVec p) (a : Tok) :
    IsProbVec (condRow r p rv pv a) := by
  have h := (joint_spec r p rv pv).1
  by_cases z : r a = 0
  · have e : condRow r p rv pv a = p := by funext b; simp [condRow,z]
    rw [e]
    exact pv
  · refine ⟨fun b => ?_,?_⟩
    · simpa only [condRow,z,ite_false] using div_nonneg (h.nonneg a b) (rv.1 a)
    · simp only [condRow,z,ite_false,← Finset.sum_div,h.row,div_self z]

private theorem cond_unnormalize (r p : Tok → ℝ) (rv : IsProbVec r) (pv : IsProbVec p) (a b : Tok) :
    r a * condRow r p rv pv a b = joint r p rv pv a b := by
  have h := (joint_spec r p rv pv).1
  by_cases z : r a = 0
  · have le : joint r p rv pv a b ≤ r a :=
      (Finset.single_le_sum (f := joint r p rv pv a) (fun v _ => h.nonneg a v)
        (Finset.mem_univ b)).trans_eq (h.row a)
    rw [z] at le
    simp [z,le_antisymm le (h.nonneg a b)]
  · simp only [condRow,z,ite_false]
    field_simp

variable (meas : ∀ p, Measurable (pick p))

set_option backward.privateInPublic true in
/-- The calibrated response consumes the old tape and a single extra rank. -/
def repair (p : Tok → ℝ) (pv : IsProbVec p) (w : Ω × ℝ) : Tok :=
  Sampling.inverseCDF (condRow (original μ pick p) p (by exact original_valid μ pick p (meas p)) pv (pick p w.1)) w.2

private theorem joint_event_eq (p : Tok → ℝ) (pv : IsProbVec p) (a b : Tok) :
    {w : Ω × ℝ | pick p w.1 = a ∧ repair μ pick meas p pv w = b} =
      {w | pick p w = a} ×ˢ {u | Sampling.inverseCDF
        (condRow (original μ pick p) p (original_valid μ pick p (meas p)) pv a) u = b} := by
  let r := original μ pick p
  let rv := original_valid μ pick p (meas p)
  ext w
  change (pick p w.1 = a ∧
        Sampling.inverseCDF (condRow r p rv pv (pick p w.1)) w.2 = b) ↔
    (pick p w.1 = a ∧ Sampling.inverseCDF (condRow r p rv pv a) w.2 = b)
  constructor
  · rintro ⟨h,e⟩
    exact ⟨h,h ▸ e⟩
  · rintro ⟨h,e⟩
    exact ⟨h,h.symm ▸ e⟩

private theorem atomwise (p : Tok → ℝ) (pv : IsProbVec p) (a b : Tok) :
    (μ.prod Sampling.uniformRank).real {w |
      pick p w.1 = a ∧ repair μ pick meas p pv w = b} =
      joint (original μ pick p) p (original_valid μ pick p (meas p)) pv a b := by
  let r := original μ pick p
  let rv := original_valid μ pick p (meas p)
  rw [joint_event_eq,measureReal_prod_prod,(Sampling.inverseCDF_isCalibrated (condRow_valid r p rv pv a)).apply b]
  exact cond_unnormalize r p rv pv a b

private theorem joint_event_measurable (p : Tok → ℝ) (pv : IsProbVec p) (a b : Tok) :
    MeasurableSet {w : Ω × ℝ | pick p w.1 = a ∧ repair μ pick meas p pv w = b} := by
  let r := original μ pick p
  let rv := original_valid μ pick p (meas p)
  rw [joint_event_eq]
  exact (meas p (measurableSet_singleton a)).prod
    (Sampling.measurable_inverseCDF _ (condRow_valid r p rv pv a).1 (measurableSet_singleton b))

private theorem repair_fiber (p : Tok → ℝ) (pv : IsProbVec p) (b : Tok) :
    {w | repair μ pick meas p pv w = b} =
      ⋃ a : Tok, {w | pick p w.1=a ∧ repair μ pick meas p pv w=b} := by
  ext w
  simp only [mem_ofPred_eq,mem_iUnion]
  exact ⟨fun h => ⟨pick p w.1,rfl,h⟩,fun ⟨_,_,h⟩ => h⟩

theorem repair_measurable (p : Tok → ℝ) (pv : IsProbVec p) :
    Measurable (repair μ pick meas p pv) := by
  apply measurable_to_countable'
  intro b
  change MeasurableSet {w | repair μ pick meas p pv w = b}
  rw [repair_fiber]
  exact MeasurableSet.iUnion fun a => joint_event_measurable μ pick meas p pv a b

theorem repair_atom (p : Tok → ℝ) (pv : IsProbVec p) (b : Tok) :
    (μ.prod Sampling.uniformRank).real {w | repair μ pick meas p pv w = b} = p b := by
  let cell (a : Tok) := {w | pick p w.1=a ∧ repair μ pick meas p pv w=b}
  have dis : Pairwise (fun a a' => Disjoint (cell a) (cell a')) :=
    fun _ _ ne => Set.disjoint_left.mpr fun _ h h' => ne (h.1.symm.trans h'.1)
  rw [repair_fiber,measureReal_iUnion_fintype dis (fun a => joint_event_measurable μ pick meas p pv a b)]
  simp only [cell,atomwise]
  exact (joint_spec (original μ pick p) p (original_valid μ pick p (meas p)) pv).1.col b

theorem repair_change (p : Tok → ℝ) (pv : IsProbVec p) :
    (μ.prod Sampling.uniformRank).real {w | repair μ pick meas p pv w ≠ pick p w.1} =
      totalVariation (original μ pick p) p := by
  let cell (a : Tok) := {w | pick p w.1=a ∧ repair μ pick meas p pv w=a}
  have equal : {w | repair μ pick meas p pv w = pick p w.1} = ⋃ a, cell a := by
    ext w
    simp only [mem_ofPred_eq,mem_iUnion,cell]
    exact ⟨fun h => ⟨pick p w.1,rfl,h⟩,fun ⟨_,e,h⟩ => h.trans e.symm⟩
  have dis : Pairwise (fun a a' => Disjoint (cell a) (cell a')) :=
    fun _ _ ne => Set.disjoint_left.mpr fun _ h h' => ne (h.1.symm.trans h'.1)
  have m : MeasurableSet {w | repair μ pick meas p pv w = pick p w.1} := by
    rw [equal]
    exact MeasurableSet.iUnion fun a => joint_event_measurable μ pick meas p pv a a
  have hv := original_valid μ pick p (meas p)
  have joint := joint_spec (original μ pick p) p hv pv
  change (μ.prod Sampling.uniformRank).real {w | repair μ pick meas p pv w = pick p w.1}ᶜ = _
  rw [measureReal_compl m,probReal_univ,equal,
    measureReal_iUnion_fintype dis (fun a => joint_event_measurable μ pick meas p pv a a)]
  simp only [cell,atomwise,joint.2.1,totalVariation_eq (hv.2.trans pv.2.symm),hv.2]

/-- For any retained set `S`, the repaired sampler's ban violation is at most
the original violation `η` plus the TV calibration defects of the original
sampler at `p` and at `p` restricted to `S`. The two calibrations use the
same independent rank, with no independence needed between their edits. -/
theorem repaired_ban_le (p : Tok → ℝ) (pv : IsProbVec p) (S : Finset Tok)
    (qv : IsProbVec (BanInvariance.restrictLaw p S)) (η : ℝ)
    (old : μ.real (BanInvariance.pairViolation pick p S) ≤ η) :
    (μ.prod Sampling.uniformRank).real {w | repair μ pick meas p pv w ∈ S ∧
      repair μ pick meas (BanInvariance.restrictLaw p S) qv w ≠ repair μ pick meas p pv w} ≤
      η + totalVariation (original μ pick p) p +
        totalVariation (original μ pick (BanInvariance.restrictLaw p S)) (BanInvariance.restrictLaw p S) := by
  let q := BanInvariance.restrictLaw p S
  let oldExt : Set (Ω × ℝ) := BanInvariance.pairViolation pick p S ×ˢ univ
  let cp := {w | repair μ pick meas p pv w ≠ pick p w.1}
  let cq := {w | repair μ pick meas q qv w ≠ pick q w.1}
  have incl : {w | repair μ pick meas p pv w ∈ S ∧
      repair μ pick meas q qv w ≠ repair μ pick meas p pv w} ⊆ (oldExt ∪ cp) ∪ cq := by
    intro w hw
    by_cases e : repair μ pick meas p pv w = pick p w.1
    · by_cases f : repair μ pick meas q qv w = pick q w.1
      · have h : repair μ pick meas p pv w ∈ S ∧
            repair μ pick meas q qv w ≠ repair μ pick meas p pv w := hw
        rw [e,f] at h
        exact Or.inl (Or.inl ⟨h,mem_univ _⟩)
      · exact Or.inr f
    · exact Or.inl (Or.inr e)
  have oldMass : (μ.prod Sampling.uniformRank).real oldExt ≤ η := by
    unfold oldExt
    rw [measureReal_prod_prod,probReal_univ,mul_one]
    exact old
  have b₁ : (μ.prod Sampling.uniformRank).real cp = totalVariation (original μ pick p) p :=
    repair_change μ pick meas p pv
  have b₂ : (μ.prod Sampling.uniformRank).real cq = totalVariation (original μ pick q) q :=
    repair_change μ pick meas q qv
  calc
    _ ≤ (μ.prod Sampling.uniformRank).real ((oldExt ∪ cp) ∪ cq) := measureReal_mono incl
    _ ≤ (μ.prod Sampling.uniformRank).real (oldExt ∪ cp) + (μ.prod Sampling.uniformRank).real cq :=
      measureReal_union_le _ _
    _ ≤ ((μ.prod Sampling.uniformRank).real oldExt + (μ.prod Sampling.uniformRank).real cp) +
        (μ.prod Sampling.uniformRank).real cq := add_le_add_left (measureReal_union_le _ _) _
    _ ≤ _ := by rw [b₁,b₂]; linarith

end

end WhichStep.Basic.Stability

end

section

/-! ## Positive neighborhoods under the shared Gumbel tape -/

namespace WhichStep.Basic.Stability

open Filter MeasureTheory ProbabilityTheory Real Set
open Probability (IsFullSupport)
open Sampling (winner clocks clocks_positive)
open scoped Topology

noncomputable section

variable {V : Type*} [Fintype V]

/-- Apply the usual negative-log transformation to independent rate-one
exponential clocks. -/
def gumbelNoise (w : V → ℝ) (i : V) : ℝ := -log (w i)

def gumbelLaw (V : Type*) [Fintype V] : Measure (V → ℝ) :=
  (clocks V).map gumbelNoise

omit [Fintype V] in
private theorem measurable_gumbelNoise : Measurable (gumbelNoise (V := V)) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_log.comp (measurable_pi_apply i)).neg

private theorem exp_interval_pos {a b : ℝ} (a0 : 0 ≤ a) (ab : a < b) :
    0 < expMeasure 1 (Ioo a b) := by
  have hPDF : Measurable (exponentialPDF 1) :=
    ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal 1)
  change 0 < (volume.withDensity (exponentialPDF 1)) (Ioo a b)
  rw [withDensity_apply _ measurableSet_Ioo,setLIntegral_pos_iff hPDF]
  exact (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr ab)).trans_le
    (measure_mono (fun z hz => by
      refine ⟨?_,hz⟩
      change exponentialPDF 1 z ≠ 0
      rw [exponentialPDF_of_nonneg (le_trans a0 hz.1.le)]
      exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'))

instance : Measure.IsOpenPosMeasure (gumbelLaw V) where
  open_pos U opened nonempty := by
    obtain ⟨g,hg⟩ := nonempty
    let w : V → ℝ := fun i => exp (-(g i))
    have wpos (i : V) : 0 < w i := exp_pos _
    have recover : gumbelNoise w = g := by
      funext i
      simp [gumbelNoise,w]
    have cont : ContinuousAt gumbelNoise w := by
      apply continuousAt_pi.mpr
      intro i
      have eval : ContinuousAt (fun z : V → ℝ => z i) w := (continuous_apply i).continuousAt
      have logAt : ContinuousAt (fun r : ℝ => -log r) (w i) := (continuousAt_log (wpos i).ne').neg
      exact ContinuousAt.comp (f := fun z : V → ℝ => z i) (x := w) logAt eval
    have pre : gumbelNoise ⁻¹' U ∈ 𝓝 w := cont
      (show U ∈ 𝓝 (gumbelNoise w) from recover.symm ▸ opened.mem_nhds hg)
    obtain ⟨ε,pos,inside⟩ := Metric.mem_nhds_iff.mp pre
    let r (i : V) := min ε (w i/2)
    have rpos (i : V) : 0 < r i := lt_min pos (by linarith [wpos i])
    let box : Set (V → ℝ) := univ.pi fun i => Ioo (w i-r i) (w i+r i)
    have subset : box ⊆ gumbelNoise ⁻¹' U := by
      intro z hz
      apply inside
      rw [Metric.mem_ball,dist_eq_norm,pi_norm_lt_iff pos]
      intro i
      have hi := hz i (mem_univ i)
      change w i-r i < z i ∧ z i < w i+r i at hi
      have bound : r i ≤ ε := min_le_left _ _
      change ‖z i-w i‖ < ε
      rw [Real.norm_eq_abs,abs_lt]
      constructor <;> linarith [hi.1,hi.2]
    have rect : 0 < (clocks V) box := by
      rw [show (clocks V) box = ∏ i, expMeasure 1 (Ioo (w i-r i) (w i+r i)) from Measure.pi_pi _ _]
      apply pos_iff_ne_zero.mpr
      rw [Finset.prod_ne_zero_iff]
      intro i _
      have rh : r i ≤ w i/2 := min_le_right _ _
      exact (exp_interval_pos (by linarith [wpos i]) (by linarith [rpos i])).ne'
    rw [gumbelLaw, Measure.map_apply measurable_gumbelNoise opened.measurableSet]
    exact (rect.trans_le (measure_mono subset)).ne'

/-- A finite strict exponential-clock winner cell is open. -/
theorem winner_isOpen (p : V → ℝ) (i : V) : IsOpen (winner p i) := by
  by_cases hi : 0 < p i
  · simp only [winner, hi, true_and, Set.ofPred_and, Set.ofPred_forall]
    apply (isOpen_lt continuous_const (continuous_apply i)).inter
    apply isOpen_iInter_of_finite
    intro j
    by_cases hji : j = i
    · simp [hji]
    · let _ : Nonempty (j ≠ i) := ⟨hji⟩
      rw [iInter_eq_const fun _ => rfl]
      exact isOpen_lt (continuous_const.mul (continuous_apply i))
        (continuous_const.mul (continuous_apply j))
  · simp [winner, hi]

/-- An open set containing a vector of positive clocks has positive mass
under the independent exponential-clock law. -/
theorem clocks_open_pos {U : Set (V → ℝ)} (hU : IsOpen U)
    {x : V → ℝ} (hx : x ∈ U) (hpos : IsFullSupport x) : 0 < clocks V U := by
  let recover : (V → ℝ) → V → ℝ := fun g i => Real.exp (-g i)
  have hcont : Continuous recover :=
    continuous_pi fun i => Real.continuous_exp.comp (continuous_apply i).neg
  have hrec (y : V → ℝ) (hy : IsFullSupport y) : recover (gumbelNoise y) = y := by
    funext i
    simp [recover, gumbelNoise, Real.exp_log (hy i)]
  have hpre := hU.preimage hcont
  have hn : (recover ⁻¹' U).Nonempty :=
    ⟨gumbelNoise x, show recover (gumbelNoise x) ∈ U by rw [hrec x hpos]; exact hx⟩
  have hh := hpre.measure_pos (gumbelLaw V) hn
  rw [gumbelLaw, Measure.map_apply measurable_gumbelNoise hpre.measurableSet] at hh
  have same : (gumbelNoise ⁻¹' (recover ⁻¹' U)) =ᵐ[clocks V] U := by
    filter_upwards [clocks_positive (V := V)] with y hy
    change recover (gumbelNoise y) ∈ U ↔ y ∈ U
    rw [hrec y hy]
  rwa [measure_congr same] at hh

end

end WhichStep.Basic.Stability

end

section

/-! ## Measure the perturbed band on two independent ranks -/

namespace WhichStep.Basic.Stability.Jitter

open MeasureTheory ProbabilityTheory Set

noncomputable section

abbrev RankPair := ℝ × ℝ

def pairTapeLaw : Measure RankPair := Sampling.uniformRank.prod Sampling.uniformRank

instance : IsProbabilityMeasure pairTapeLaw := by unfold pairTapeLaw; infer_instance

def below (A : Set ℝ) (g : ℝ → ℝ) : Set RankPair := {z | z.1 ∈ A ∧ z.2 < g z.1}

theorem measurableSet_below {A : Set ℝ} (mA : MeasurableSet A) {g : ℝ → ℝ}
    (mg : Measurable g) : MeasurableSet (below A g) :=
  (measurable_fst mA).inter (measurableSet_lt measurable_snd (mg.comp measurable_fst))

private theorem integrable_curve {A : Set ℝ} (mA : MeasurableSet A) {g : ℝ → ℝ}
    (mg : Measurable g) (bounds : ∀ x ∈ A, g x ∈ Icc 0 1) :
    IntegrableOn g A Sampling.uniformRank := by
  apply (integrable_const (1:ℝ)).mono' mg.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := Sampling.uniformRank) mA] with v hv
  rw [Real.norm_eq_abs,abs_of_nonneg (bounds v hv).1]
  exact (bounds v hv).2

/-- Exact mass below a bounded measurable curve on the two-rank tape. -/
theorem below_mass {A : Set ℝ} (mA : MeasurableSet A) {g : ℝ → ℝ}
    (mg : Measurable g) (bounds : ∀ x ∈ A, g x ∈ Icc 0 1) :
    pairTapeLaw.real (below A g) = ∫ x in A, g x ∂Sampling.uniformRank := by
  unfold pairTapeLaw
  rw [measureReal_def,Measure.prod_apply (measurableSet_below mA mg)]
  have e (x : ℝ) : Sampling.uniformRank (Prod.mk x ⁻¹' below A g) =
      A.indicator (ENNReal.ofReal ∘ g) x := by
    by_cases h : x ∈ A
    · have h' : Prod.mk x ⁻¹' below A g = Iio (g x) := by
        ext y; simp [below,h]
      rw [h',Sampling.uniformRank_Iio (bounds x h).2,Set.indicator_of_mem h]
      rfl
    · have h' : Prod.mk x ⁻¹' below A g = ∅ := by
        ext y; simp [below,h]
      rw [h',measure_empty,Set.indicator_of_notMem h]
  simp_rw [e]
  rw [lintegral_indicator mA]
  change (∫⁻ x in A, ENNReal.ofReal (g x) ∂Sampling.uniformRank).toReal = _
  have nn : 0 ≤ᵐ[Sampling.uniformRank.restrict A] g := by
    filter_upwards [ae_restrict_mem (μ := Sampling.uniformRank) mA] with v hv
    exact (bounds v hv).1
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_curve mA mg bounds) nn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae nn)]

theorem rank_length {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    Sampling.uniformRank.real (Ico a b) = b-a :=
  Sampling.uniformRank_real_Ico ha hab hb

theorem band_strip_le {a b d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
    {lo hi : ℝ → ℝ} (mlo : Measurable lo) (mhi : Measurable hi)
    (vlo : ∀ x ∈ Ico a b, lo x ∈ Icc 0 1) (vhi : ∀ x ∈ Ico a b, hi x ∈ Icc 0 1)
    (ord : ∀ x ∈ Ico a b, lo x ≤ hi x) (gap : ∀ x ∈ Ico a b, hi x-lo x ≤ d) :
    pairTapeLaw.real {z : RankPair | z.1 ∈ Ico a b ∧ lo z.1 ≤ z.2 ∧ z.2 < hi z.1} ≤ (b-a)*d := by
  have sub : below (Ico a b) lo ⊆ below (Ico a b) hi := fun z hz =>
    ⟨hz.1,hz.2.trans_le (ord _ hz.1)⟩
  have eq : {z : RankPair | z.1 ∈ Ico a b ∧ lo z.1 ≤ z.2 ∧ z.2 < hi z.1} =
      below (Ico a b) hi \ below (Ico a b) lo := by
    ext z
    simp only [below,mem_sdiff,mem_ofPred_eq]
    constructor
    · rintro ⟨h,hlo,hhi⟩
      exact ⟨⟨h,hhi⟩,fun h' => not_lt_of_ge hlo h'.2⟩
    · rintro ⟨⟨h,hhi⟩,hlo⟩
      exact ⟨h,le_of_not_gt (fun h' => hlo ⟨h,h'⟩),hhi⟩
  have li := integrable_curve measurableSet_Ico mlo vlo
  have hi' := integrable_curve measurableSet_Ico mhi vhi
  rw [eq,measureReal_sdiff sub (measurableSet_below measurableSet_Ico mlo),
    below_mass measurableSet_Ico mhi vhi,below_mass measurableSet_Ico mlo vlo,
    ← integral_sub hi' li]
  have h := setIntegral_mono_on (hi'.sub li) (integrable_const d).integrableOn
    measurableSet_Ico gap
  rwa [setIntegral_const,rank_length ha hb hab,smul_eq_mul] at h

end

end WhichStep.Basic.Stability.Jitter

end

section

/-! ## Ternary removal tests and paired responses -/

namespace WhichStep.Basic.Stability.Jitter

open MeasureTheory
open Transformer (DecodingRule)
open Choice (ThreeToken)
open Probability (IsProbVec totalVariation)
open Sampling (MeasurableFibres raceTable sharedNoiseTable)
open BanInvariance (Exact RemovalUpTo)

/-- At every width up to one eighth, an exact three-token decoding rule without
logit stages satisfies every finite list of removal tests with error 12w².
Its answers on two laws with total variation distance w have joint law at
total variation distance 2w from the joint law of shared Gumbel-max.
The two laws are inputs to the sampling rule and may have zero entries. -/
def TernaryRemovalLower : Prop :=
  ∀ w : ℝ, 0 < w → w ≤ 1 / 8 →
    ∃ D : DecodingRule ThreeToken ((ℝ × ℝ) × ℝ),
      D.stages = [] ∧ IsProbabilityMeasure D.noise ∧ Exact D.noise D.sample ∧
      (∀ r, MeasurableFibres (D.sample r)) ∧
      (∀ L, (∀ r ∈ L, IsProbVec r) → RemovalUpTo (12 * w^2) L D.noise D.sample) ∧
      ∃ p q, IsProbVec p ∧ IsProbVec q ∧ totalVariation p q = w ∧
        totalVariation (fun x : ThreeToken × ThreeToken =>
          sharedNoiseTable D.noise (D.sample p) (D.sample q) x.1 x.2)
          (fun x => raceTable p q x.1 x.2) = 2 * w

end WhichStep.Basic.Stability.Jitter

end

section

/-! ## Survival curves for the three-token lower bound

Use the binary rank as the normalized second clock and represent the
third clock through its survival curve. All estimates are uniform in
the scale of the third token, including scale zero.
-/

namespace WhichStep.Basic.Stability.Jitter

open MeasureTheory ProbabilityTheory Set Real

noncomputable section

/-- Survival of an independent exponential clock divided by a shape-two
Erlang clock of the same rate. Here the rational formula defines the
scale-free comparison rule. -/
def survival (t : ℝ) : ℝ := 1 / (1+t)^2

theorem survival_mem {t : ℝ} (t0 : 0 ≤ t) : survival t ∈ Icc 0 1 := by
  constructor
  · unfold survival; positivity
  · apply (div_le_one (by positivity)).2
    nlinarith [sq_nonneg t]

theorem survival_antitone {x y : ℝ} (x0 : 0 ≤ x) (h : x ≤ y) :
    survival y ≤ survival x := by
  have y0 := x0.trans h
  unfold survival
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

theorem measurable_survival : Measurable survival := by
  unfold survival
  fun_prop

/-- The conditional probability that the first token beats the third
at a fixed binary rank. The second token uses the reflected first rank. -/
def cut (scale : ℝ) (v : ℝ) : ℝ := survival (scale*v)

theorem measurable_cut (scale : ℝ) : Measurable (cut scale) :=
  measurable_survival.comp (measurable_const.mul measurable_id)

/-- The correct unperturbed marginal follows by integrating this
cut over the part of the rank interval won by the binary candidate. -/
theorem integral_cut {s a : ℝ} (s0 : 0 ≤ s) (a0 : 0 ≤ a) :
    (∫ v in (0:ℝ)..a, cut s v) = a/(1+s*a) := by
  have deriv (v : ℝ) (hv : v ∈ uIcc (0:ℝ) a) :
      HasDerivAt (fun x => x/(1+s*x)) (cut s v) v := by
    have v0 : 0 ≤ v := (uIcc_of_le a0 ▸ hv).1
    have nz : 1+s*v ≠ 0 := ne_of_gt (by positivity)
    have hd := (hasDerivAt_id v).div
      ((hasDerivAt_const v (1:ℝ)).add ((hasDerivAt_id v).const_mul s)) nz
    convert hd using 1
    · rfl
    · simp [id,cut,survival,show 1+s*v-v*s=1 by ring]
  have cont : ContinuousOn (cut s) (uIcc 0 a) := by
    rw [uIcc_of_le a0]
    unfold cut survival
    apply continuousOn_const.div (by fun_prop)
    intro v hv
    have v0 := hv.1
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt deriv cont.intervalIntegrable]
  simp

end

end WhichStep.Basic.Stability.Jitter

end

section

/-! ## Quadratic cycle and calibration terms -/

namespace WhichStep.Basic.Stability.Jitter

open MeasureTheory ProbabilityTheory Set

noncomputable section

def lowCut (s t : ℝ) (v : ℝ) : ℝ := min (cut s v) (cut t (1-v))
def highCut (s t : ℝ) (v : ℝ) : ℝ := max (cut s v) (cut t (1-v))

theorem measurable_lowCut (s t : ℝ) : Measurable (lowCut s t) :=
  (measurable_cut s).min ((measurable_cut t).comp (measurable_const.sub measurable_id))

theorem measurable_highCut (s t : ℝ) : Measurable (highCut s t) :=
  (measurable_cut s).max ((measurable_cut t).comp (measurable_const.sub measurable_id))

theorem lowCut_mem {s t v : ℝ} (s0 : 0 ≤ s) (t0 : 0 ≤ t) (hv : v ∈ Icc 0 1) :
    lowCut s t v ∈ Icc 0 1 := by
  have l := survival_mem (mul_nonneg s0 hv.1)
  have r := survival_mem (mul_nonneg t0 (sub_nonneg.mpr hv.2))
  exact ⟨le_min l.1 r.1,(min_le_left _ _).trans l.2⟩

theorem highCut_mem {s t v : ℝ} (s0 : 0 ≤ s) (t0 : 0 ≤ t) (hv : v ∈ Icc 0 1) :
    highCut s t v ∈ Icc 0 1 := by
  have l := survival_mem (mul_nonneg s0 hv.1)
  have r := survival_mem (mul_nonneg t0 (sub_nonneg.mpr hv.2))
  exact ⟨l.1.trans (le_max_left _ _),max_le l.2 r.2⟩

/-- The two unperturbed candidate cells have the required probability.
With positive (a,b), take (c=b/(a+b)) and cuts (s=d/b,t=d/a). -/
theorem baseline_cut_masses {a b d : ℝ} (a0 : 0 < a) (b0 : 0 < b) (d0 : 0 ≤ d)
    (norm : a+b+d=1) :
    let c := b/(a+b)
    pairTapeLaw.real (below (Ico 0 c) (cut (d/b))) = b ∧
    pairTapeLaw.real (below (Ico c 1) (fun v => cut (d/a) (1-v))) = a := by
  dsimp only
  let c := b/(a+b)
  change pairTapeLaw.real (below (Ico 0 c) (cut (d/b))) = b ∧
    pairTapeLaw.real (below (Ico c 1) (fun v => cut (d/a) (1-v))) = a
  have ab : 0 < a+b := by positivity
  have c0 : 0 ≤ c := by positivity
  have c1 : c ≤ 1 := (div_le_one ab).2 (by linarith)
  have s0 : 0 ≤ d/b := by positivity
  have t0 : 0 ≤ d/a := by positivity
  constructor
  · rw [below_mass measurableSet_Ico (measurable_cut _) (fun v hv => survival_mem (mul_nonneg s0 hv.1)),
      Sampling.uniformRank_restrict_Ico (show 0 ≤ (0:ℝ) by rfl) c1]
    rw [integral_Ico_eq_integral_Ioc,←intervalIntegral.integral_of_le c0,integral_cut s0 c0]
    have nz : 1+d/b*c ≠ 0 := ne_of_gt (by positivity)
    dsimp [c] at nz ⊢
    apply (div_eq_iff nz).2
    field_simp
    nlinarith
  · have m : Measurable (fun v : ℝ => cut (d/a) (1-v)) :=
      (measurable_cut _).comp (measurable_const.sub measurable_id)
    rw [below_mass measurableSet_Ico m (fun v hv => survival_mem (mul_nonneg t0 (sub_nonneg.mpr hv.2.le))),
      Sampling.uniformRank_restrict_Ico c0 (show (1:ℝ)≤1 from le_rfl)]
    rw [integral_Ico_eq_integral_Ioc,←intervalIntegral.integral_of_le c1,
      intervalIntegral.integral_comp_sub_left,sub_self,integral_cut t0 (sub_nonneg.mpr c1)]
    have cc : 1-c = a/(a+b) := by dsimp [c]; field_simp; ring
    rw [cc]
    apply (div_eq_iff (by positivity)).2
    field_simp
    nlinarith

end

end WhichStep.Basic.Stability.Jitter

end

section

/-! ## A three-token jitter sampler driven by two independent ranks -/

namespace WhichStep.Basic.Stability.Jitter

open Probability (IsProbVec)
open MeasureTheory ProbabilityTheory Set

noncomputable section

abbrev Row := Choice.ThreeToken → ℝ

theorem rank_support : ∀ᵐ z : RankPair ∂pairTapeLaw, z.1 ∈ Ico 0 1 ∧ z.2 ∈ Ico 0 1 := by
  have r : ∀ᵐ x ∂Sampling.uniformRank, x ∈ Ico (0:ℝ) 1 :=
    Sampling.ae_mem_Ico_uniformRank
  have h := (measurePreserving_fst (μ := Sampling.uniformRank) (ν := Sampling.uniformRank)).quasiMeasurePreserving.ae r
  have h' := (measurePreserving_snd (μ := Sampling.uniformRank) (ν := Sampling.uniformRank)).quasiMeasurePreserving.ae r
  filter_upwards [h,h'] with z a b
  exact ⟨a,b⟩

def share (p : Row) : ℝ := p 1/(p 0+p 1)
def leftCut (p : Row) (v : ℝ) : ℝ := if p 0 = 0 then 0 else cut (p 2/p 0) (1-v)
def rightCut (p : Row) (v : ℝ) : ℝ := if p 1 = 0 then 0 else cut (p 2/p 1) v

private theorem row_sum {p : Row} (vp : IsProbVec p) : p 0+p 1+p 2=1 := by
  simpa [Fin.sum_univ_three,add_assoc] using vp.2

theorem measurable_leftCut (p : Row) : Measurable (leftCut p) := by
  by_cases zero : p 0 = 0
  · rw [show leftCut p = fun _ => 0 from funext fun _ => ite_eq_left zero]
    exact measurable_const
  · rw [show leftCut p = fun v => cut (p 2/p 0) (1-v) from funext fun _ => ite_eq_right zero]
    exact
      (measurable_cut (p 2/p 0)).comp (measurable_const.sub measurable_id)

theorem measurable_rightCut (p : Row) : Measurable (rightCut p) := by
  by_cases zero : p 1 = 0
  · rw [show rightCut p = fun _ => 0 from funext fun _ => ite_eq_left zero]
    exact measurable_const
  · rw [show rightCut p = cut (p 2/p 1) from funext fun _ => ite_eq_right zero]
    exact measurable_cut (p 2/p 1)

def baseline (p : Row) (z : RankPair) : Choice.ThreeToken :=
  if z.1 < share p then
    if z.2 < rightCut p z.1 then 1 else 2
  else
    if z.2 < leftCut p z.1 then 0 else 2

theorem measurable_baseline (p : Row) : Measurable (baseline p) := by
  unfold baseline
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_const)
    (Measurable.ite (measurableSet_lt measurable_snd ((measurable_rightCut _).comp measurable_fst))
      measurable_const measurable_const)
    (Measurable.ite (measurableSet_lt measurable_snd ((measurable_leftCut _).comp measurable_fst))
      measurable_const measurable_const)

def flipped (w c : ℝ) (v : ℝ) : Prop :=
  1/4 ≤ c ∧ c ≤ 3/4 ∧ v ∈ Ico (c-w) (c+w)

def raw (w : ℝ) (p : Row) (z : RankPair) : Choice.ThreeToken := by
  classical
  exact if flipped w (share p) z.1 ∧ z.2 < min (leftCut p z.1) (rightCut p z.1) then
    if z.1 < share p then 0 else 1
  else baseline p z

theorem measurable_raw (w : ℝ) (p : Row) : Measurable (raw w p) := by
  classical
  have flip : MeasurableSet {z : RankPair | flipped w (share p) z.1} := by
    by_cases h : 1/4 ≤ share p ∧ share p ≤ 3/4
    · have e : {z : RankPair | flipped w (share p) z.1} = Prod.fst ⁻¹' Ico (share p-w) (share p+w) := by
        ext z
        exact ⟨fun hz => hz.2.2,fun hz => ⟨h.1,h.2,hz⟩⟩
      rw [e]; exact measurable_fst measurableSet_Ico
    · have e : {z : RankPair | flipped w (share p) z.1} = ∅ := by
        ext z
        exact iff_of_false (fun hz => h ⟨hz.1,hz.2.1⟩) (notMem_empty z)
      rw [e]; exact MeasurableSet.empty
  unfold raw
  exact Measurable.ite (flip.inter (measurableSet_lt measurable_snd
    (((measurable_leftCut p).min (measurable_rightCut p)).comp measurable_fst)))
    (Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_const measurable_const)
    (measurable_baseline p)

private theorem left_fiber (p : Row) : {z | baseline p z = 0} =ᵐ[pairTapeLaw]
    below (Ico (share p) 1) (leftCut p) := by
  filter_upwards [rank_support] with z hz
  by_cases h : z.1 < share p
  · have nh := not_le_of_gt h
    simp [baseline,h,below,nh]
    split <;> decide
  · simp [baseline,h,below,le_of_not_gt h,hz.1.2]

private theorem right_fiber (p : Row) : {z | baseline p z = 1} =ᵐ[pairTapeLaw]
    below (Ico 0 (share p)) (rightCut p) := by
  filter_upwards [rank_support] with z hz
  by_cases h : z.1 < share p
  · simp [baseline,h,below,hz.1.1]
  · simp [baseline,h,below]
    split <;> simp_all

private theorem cut_constant_one_rank {g : ℝ → ℝ} (mg : Measurable g)
    (v : ∀ x ∈ Ico (0:ℝ) 1, g x ∈ Icc 0 1) :
    pairTapeLaw.real (below (Ico 0 1) g) = ∫ x in (0:ℝ)..1, g x := by
  rw [below_mass measurableSet_Ico mg v,Sampling.uniformRank,Measure.restrict_restrict measurableSet_Ico,
    inter_self,integral_Ico_eq_integral_Ioc,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]

private theorem baseline_two_atoms (p : Row) (vp : IsProbVec p) :
    original pairTapeLaw baseline p 0 = p 0 ∧ original pairTapeLaw baseline p 1 = p 1 := by
  have norm := row_sum vp
  have a := vp.1 0
  have b := vp.1 1
  have d := vp.1 2
  simp only [original,measureReal_congr (left_fiber p),measureReal_congr (right_fiber p)]
  by_cases hA : p 0 = 0 <;> by_cases hB : p 1 = 0
  · have left : below (Ico (share p) 1) (leftCut p) =ᵐ[pairTapeLaw] (∅ : Set RankPair) := by
      filter_upwards [rank_support] with z hz
      simp [below,leftCut,hA,not_lt_of_ge hz.2.1]
    have right : below (Ico 0 (share p)) (rightCut p) =ᵐ[pairTapeLaw] (∅ : Set RankPair) := by
      filter_upwards [rank_support] with z hz
      simp [below,rightCut,hB,not_lt_of_ge hz.2.1]
    simp [measureReal_congr left,measureReal_congr right,hA,hB]
  · have c : share p = 1 := by simp [share,hA,hB]
    have s0 : 0 ≤ p 2/p 1 := by positivity
    rw [c,show Ico (1:ℝ) 1 = ∅ by simp]
    have h : below ∅ (leftCut p) = ∅ := by ext z; simp [below]
    rw [h,measureReal_empty,hA]
    refine ⟨rfl,?_⟩
    rw [show rightCut p = cut (p 2/p 1) from funext fun _ => ite_eq_right hB]
    rw [cut_constant_one_rank (measurable_cut _)
      (fun x hx => survival_mem (mul_nonneg s0 hx.1)),integral_cut s0 (by norm_num)]
    apply (div_eq_iff (by positivity)).2
    field_simp
    linarith
  · have c : share p = 0 := by simp [share,hB]
    have s0 : 0 ≤ p 2/p 0 := by positivity
    rw [c,show Ico (0:ℝ) 0 = ∅ by simp]
    have h : below ∅ (rightCut p) = ∅ := by ext z; simp [below]
    rw [h,measureReal_empty,hB]
    refine ⟨?_,rfl⟩
    rw [show leftCut p = fun v => cut (p 2/p 0) (1-v) from funext fun _ => ite_eq_right hA]
    have m : Measurable (fun x : ℝ => cut (p 2/p 0) (1-x)) :=
      (measurable_cut _).comp (measurable_const.sub measurable_id)
    rw [cut_constant_one_rank m (fun x hx => survival_mem (mul_nonneg s0 (sub_nonneg.mpr hx.2.le))),
      intervalIntegral.integral_comp_sub_left,sub_self,sub_zero,integral_cut s0 (by norm_num)]
    apply (div_eq_iff (by positivity)).2
    field_simp
    linarith
  · have both := baseline_cut_masses (lt_of_le_of_ne a (Ne.symm hA)) (lt_of_le_of_ne b (Ne.symm hB)) d norm
    rw [show leftCut p = fun v => cut (p 2/p 0) (1-v) from funext fun _ => ite_eq_right hA,
      show rightCut p = cut (p 2/p 1) from funext fun _ => ite_eq_right hB]
    exact ⟨both.2,both.1⟩

theorem baseline_exact : BanInvariance.Exact pairTapeLaw baseline := by
  intro p vp i
  have ⟨a,b⟩ := baseline_two_atoms p vp
  fin_cases i
  · exact a
  · exact b
  · let A : Set RankPair := {z | baseline p z = 0}
    let B : Set RankPair := {z | baseline p z = 1}
    have eq : {z | baseline p z=2} = (A ∪ B)ᶜ := by
      ext z
      generalize hz : baseline p z = k
      fin_cases k <;> simp [A,B,hz]
    have sep : Disjoint A B := disjoint_left.mpr fun _ hz hw =>
      (by decide : (0:Choice.ThreeToken) ≠ 1) (hz.symm.trans hw)
    have mA : MeasurableSet A := measurable_baseline p (measurableSet_singleton _)
    have mB : MeasurableSet B := measurable_baseline p (measurableSet_singleton _)
    have goal : pairTapeLaw.real {z | baseline p z=2} = p 2 := by
      rw [eq,measureReal_compl (mA.union mB),probReal_univ,measureReal_union sep mB]
      change 1-(original pairTapeLaw baseline p 0+original pairTapeLaw baseline p 1)=p 2
      rw [a,b]
      linarith [row_sum vp]
    exact goal

end

end WhichStep.Basic.Stability.Jitter

end

section

/-! ## Pointwise binary tests for the jitter sampler -/

namespace WhichStep.Basic.Stability.Jitter

open Probability (IsProbVec)
open Set

noncomputable section

def binaryPick (w c v : ℝ) : Choice.ThreeToken := by
  classical
  exact if flipped w c v then (if v < c then 0 else 1) else (if v < c then 1 else 0)

theorem leftCut_nonneg (p : Row) (v : ℝ) : 0 ≤ leftCut p v := by
  unfold leftCut cut survival
  split <;> positivity

theorem rightCut_nonneg (p : Row) (v : ℝ) : 0 ≤ rightCut p v := by
  unfold rightCut cut survival
  split <;> positivity

theorem cut_order (p : Row) (vp : IsProbVec p) {v : ℝ} (hv : v ∈ Ico 0 1) :
    (v < share p → leftCut p v ≤ rightCut p v) ∧
    (share p ≤ v → rightCut p v ≤ leftCut p v) := by
  have p0 := vp.1 0
  have p1 := vp.1 1
  have p2 := vp.1 2
  by_cases za : p 0 = 0
  · by_cases zb : p 1 = 0
    · simp [leftCut,rightCut,za,zb]
    · have c : share p=1 := by simp [share,za,zb]
      exact ⟨fun _ => by rw [leftCut,ite_eq_left za]; exact rightCut_nonneg _ _,
        fun s => ((not_le_of_gt hv.2) (c ▸ s)).elim⟩
  · by_cases zb : p 1 = 0
    · have c : share p=0 := by simp [share,zb]
      exact ⟨fun s => ((not_lt_of_ge hv.1) (c ▸ s)).elim,
        fun _ => by rw [rightCut,ite_eq_left zb]; exact leftCut_nonneg _ _⟩
    · have a : 0 < p 0 := lt_of_le_of_ne p0 (Ne.symm za)
      have b : 0 < p 1 := lt_of_le_of_ne p1 (Ne.symm zb)
      have ab : 0 < p 0+p 1 := add_pos a b
      rw [leftCut,ite_eq_right za,rightCut,ite_eq_right zb]
      constructor
      · intro h
        have h' := (lt_div_iff₀ ab).1 h
        apply survival_antitone (mul_nonneg (div_nonneg p2 p1) hv.1)
        rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ b a]
        have h'' : v * p 0 ≤ (1-v)*p 1 := by linarith [h']
        simpa only [←mul_assoc] using mul_le_mul_of_nonneg_left h'' p2
      · intro h
        have h' := (div_le_iff₀ ab).1 h
        apply survival_antitone (mul_nonneg (div_nonneg p2 p0) (sub_nonneg.mpr hv.2.le))
        rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ a b]
        have h'' : (1-v)*p 1 ≤ v*p 0 := by linarith [h']
        simpa only [←mul_assoc] using mul_le_mul_of_nonneg_left h'' p2

/-- The selected token agrees with any surviving pair containing the
third candidate. Its consistency with the perturbed pair is the only
test that can fail. -/
theorem raw_cuts (w : ℝ) (p : Row) (vp : IsProbVec p) (z : RankPair) (hv : z.1 ∈ Ico 0 1) :
    (raw w p z=0 → z.2 < leftCut p z.1) ∧
    (raw w p z=1 → z.2 < rightCut p z.1) ∧
    (raw w p z=2 → leftCut p z.1 ≤ z.2 ∧ rightCut p z.1 ≤ z.2) := by
  classical
  have o := cut_order p vp hv
  by_cases switched : flipped w (share p) z.1 ∧ z.2 < min (leftCut p z.1) (rightCut p z.1)
  · have l := switched.2.trans_le (min_le_left _ _)
    have r := switched.2.trans_le (min_le_right _ _)
    by_cases s : z.1 < share p <;> simp [raw,switched,s,l,r]
  · rw [raw,ite_eq_right switched]
    by_cases s : z.1 < share p
    · by_cases r : z.2 < rightCut p z.1
      · simp [baseline,s,r]
      · have hr := le_of_not_gt r
        have hl := (o.1 s).trans hr
        simp [baseline,s,r,hr,hl]
    · by_cases l : z.2 < leftCut p z.1
      · simp [baseline,s,l]
      · have hl := le_of_not_gt l
        have hr := (o.2 (le_of_not_gt s)).trans hl
        simp [baseline,s,l,hl,hr]

def betweenCuts (w : ℝ) (p : Row) : Set RankPair := {z |
  flipped w (share p) z.1 ∧ min (leftCut p z.1) (rightCut p z.1) ≤ z.2 ∧
    z.2 < max (leftCut p z.1) (rightCut p z.1)}

theorem raw_matches_binary (w : ℝ) (p : Row) (z : RankPair) (hp : raw w p z ≠ 2)
    (off : z ∉ betweenCuts w p) : raw w p z = binaryPick w (share p) z.1 := by
  classical
  by_cases active : flipped w (share p) z.1
  · by_cases low : z.2 < min (leftCut p z.1) (rightCut p z.1)
    · rw [raw,ite_eq_left ⟨active,low⟩,binaryPick,ite_eq_left active]
    · have non : ¬(flipped w (share p) z.1 ∧ z.2 < min (leftCut p z.1) (rightCut p z.1)) :=
        fun h => low h.2
      rw [raw,ite_eq_right non] at hp
      have top : max (leftCut p z.1) (rightCut p z.1) ≤ z.2 := by
        by_contra nh
        exact off ⟨active,le_of_not_gt low,lt_of_not_ge nh⟩
      have lf := not_lt_of_ge ((le_max_left _ _).trans top)
      have rt := not_lt_of_ge ((le_max_right _ _).trans top)
      by_cases h : z.1 < share p <;> exact (hp (by simp [baseline,h,lf,rt])).elim
  · have non : ¬(flipped w (share p) z.1 ∧ z.2 < min (leftCut p z.1) (rightCut p z.1)) :=
      fun h => active h.1
    rw [raw,ite_eq_right non, binaryPick,ite_eq_right active]
    rw [raw,ite_eq_right non] at hp
    by_cases h : z.1 < share p
    · by_cases r : z.2 < rightCut p z.1
      · simp [baseline,h,r]
      · exact (hp (by simp [baseline,h,r])).elim
    · by_cases l : z.2 < leftCut p z.1
      · simp [baseline,h,l]
      · exact (hp (by simp [baseline,h,l])).elim

private theorem flip_zero (w v : ℝ) : ¬flipped w 0 v := fun h => by linarith [h.1]
private theorem flip_one (w v : ℝ) : ¬flipped w 1 v := fun h => by linarith [h.2.1]

/-- On the perturbed binary face the third rank has no effect. -/
theorem raw_binary_face (w : ℝ) (p : Row) (vp : IsProbVec p) (zero : p 2=0)
    (z : RankPair) (hv : z.1 ∈ Ico 0 1) (hz : z.2 ∈ Ico 0 1) :
    raw w p z = binaryPick w (share p) z.1 := by
  classical
  have sum := vp.2
  rw [Fin.sum_univ_three,zero,add_zero] at sum
  by_cases a : p 0=0
  · have b : p 1≠0 := by intro h; rw [a,h] at sum; norm_num at sum
    have c : share p=1 := by simp [share,a,b]
    have rc : rightCut p z.1=1 := by simp [rightCut,b,zero,cut,survival]
    rw [raw,binaryPick,c,ite_eq_right (flip_one w z.1),
      ite_eq_right (fun h => flip_one w z.1 h.1)]
    simp [baseline,c,rc,hv.2,hz.2]
  · by_cases b : p 1=0
    · have c : share p=0 := by simp [share,b]
      have lc : leftCut p z.1=1 := by simp [leftCut,a,zero,cut,survival]
      rw [raw,binaryPick,c,ite_eq_right (flip_zero w z.1),
        ite_eq_right (fun h => flip_zero w z.1 h.1)]
      simp [baseline,c,lc,not_lt_of_ge hv.1,hz.2]
    · have lc : leftCut p z.1=1 := by simp [leftCut,a,zero,cut,survival]
      have rc : rightCut p z.1=1 := by simp [rightCut,b,zero,cut,survival]
      rw [raw,binaryPick,lc,rc,min_self]
      simp only [hz.2,and_true]
      by_cases hs : flipped w (share p) z.1 <;> simp [hs,baseline,lc,rc,hz.2]

/-- On the unperturbed binary faces the comparison uses the same
third-token cutoff. -/
theorem raw_face_left (w : ℝ) (p : Row) (zero : p 1=0) (z : RankPair) (hv : z.1 ∈ Ico 0 1) :
    raw w p z = if z.2 < leftCut p z.1 then 0 else 2 := by
  classical
  have c : share p=0 := by simp [share,zero]
  rw [raw,c,ite_eq_right (fun h => flip_zero w z.1 h.1)]
  simp [baseline,c,not_lt_of_ge hv.1]

theorem raw_face_right (w : ℝ) (p : Row) (zero : p 0=0)
    (z : RankPair) (hv : z.1 ∈ Ico 0 1) (hz : z.2 ∈ Ico 0 1) :
    raw w p z = if z.2 < rightCut p z.1 then 1 else 2 := by
  classical
  by_cases b : p 1=0
  · rw [raw_face_left w p b z hv]
    simp [leftCut,rightCut,zero,b,not_lt_of_ge hz.1]
  · have c : share p=1 := by simp [share,zero,b]
    rw [raw,c,ite_eq_right (fun h => flip_one w z.1 h.1)]
    simp [baseline,c,hv.2]

end

end WhichStep.Basic.Stability.Jitter

end

section

/-! ## Quadratic calibration error for the jitter sampler -/

namespace WhichStep.Basic.Stability.Jitter

open Probability (IsProbVec)
open MeasureTheory ProbabilityTheory Set
open Probability (totalVariation)

noncomputable section

theorem exact_third (w : ℝ) (p : Row) (z : RankPair) :
    raw w p z = 2 ↔ baseline p z = 2 := by
  classical
  by_cases h : flipped w (share p) z.1 ∧ z.2 < min (leftCut p z.1) (rightCut p z.1)
  · have l := lt_of_lt_of_le h.2 (min_le_left _ _)
    have r := lt_of_lt_of_le h.2 (min_le_right _ _)
    by_cases s : z.1 < share p <;> simp [raw,h,baseline,s,l,r]
  · rw [raw,ite_eq_right h]

private theorem shifted_right (w : ℝ) (p : Row) (w0 : 0 ≤ w)
    (h : 1/4 ≤ share p ∧ share p ≤ 3/4) :
    let c := share p
    let g := fun v => min (leftCut p v) (rightCut p v)
    let B : Set RankPair := {z | baseline p z=1}
    let J : Set RankPair := {z | raw w p z=1}
    B \ J = below (Ico (c-w) c) g ∧ J \ B = below (Ico c (c+w)) g := by
  classical
  dsimp only
  constructor
  · ext z
    change (baseline p z=1 ∧ raw w p z≠1) ↔
      z.1 ∈ Ico (share p-w) (share p) ∧ z.2 < min (leftCut p z.1) (rightCut p z.1)
    by_cases moved : flipped w (share p) z.1 ∧ z.2 < min (leftCut p z.1) (rightCut p z.1)
    · have l := lt_of_lt_of_le moved.2 (min_le_left _ _)
      have r := lt_of_lt_of_le moved.2 (min_le_right _ _)
      by_cases s : z.1 < share p
      · simp [baseline,raw,moved,s,r,show z.1 ∈ Ico (share p-w) (share p) from ⟨moved.1.2.2.1,s⟩]
      · simp [baseline,raw,moved,s,l]
    · rw [raw,ite_eq_right moved]
      constructor
      · rintro ⟨e,ne⟩
        exact (ne e).elim
      · rintro ⟨hv,hcut⟩
        exact (moved ⟨⟨h.1,h.2,⟨hv.1,by linarith [hv.2]⟩⟩,hcut⟩).elim
  · ext z
    change (raw w p z=1 ∧ baseline p z≠1) ↔
      z.1 ∈ Ico (share p) (share p+w) ∧ z.2 < min (leftCut p z.1) (rightCut p z.1)
    by_cases moved : flipped w (share p) z.1 ∧ z.2 < min (leftCut p z.1) (rightCut p z.1)
    · have l := lt_of_lt_of_le moved.2 (min_le_left _ _)
      have r := lt_of_lt_of_le moved.2 (min_le_right _ _)
      by_cases s : z.1 < share p
      · simp [baseline,raw,moved,s,r,not_le_of_gt s]
      · simp [baseline,raw,moved,s,l,show z.1 ∈ Ico (share p) (share p+w) from
          ⟨le_of_not_gt s,moved.1.2.2.2⟩]
    · rw [raw,ite_eq_right moved]
      constructor
      · rintro ⟨e,ne⟩
        exact (ne e).elim
      · rintro ⟨hv,hcut⟩
        exact (moved ⟨⟨h.1,h.2,⟨by linarith [hv.1],hv.2⟩⟩,hcut⟩).elim

private theorem original_sum (f : Row → RankPair → Choice.ThreeToken) (p : Row) (m : Measurable (f p)) :
    ∑ i, original pairTapeLaw f p i = 1 := by
  let law := pairTapeLaw.map (f p)
  let _ : IsProbabilityMeasure law :=
    (Measure.isProbabilityMeasure_map_iff m.aemeasurable).2 inferInstance
  have h (i : Choice.ThreeToken) : original pairTapeLaw f p i = law.real {i} :=
    (map_measureReal_apply m (measurableSet_singleton i)).symm
  simp_rw [h]
  rw [sum_measureReal_singleton,Finset.coe_univ,probReal_univ]

theorem window_has_pair (p : Row) (h : 1/4 ≤ share p ∧ share p ≤ 3/4) :
    p 0 ≠ 0 ∧ p 1 ≠ 0 := by
  constructor
  · intro z
    by_cases z' : p 1=0
    · have e : share p=0 := by simp [share,z']
      linarith [h.1]
    · have e : share p=1 := by simp [share,z,z']
      linarith [h.2]
  · intro z
    have e : share p=0 := by simp [share,z]
    linarith [h.1]

theorem raw_calibration_slices (w : ℝ) (w0 : 0 ≤ w) (p : Row) (vp : IsProbVec p)
    (h : 1/4 ≤ share p ∧ share p ≤ 3/4) :
    totalVariation (original pairTapeLaw (raw w) p) p =
      |pairTapeLaw.real (below (Ico (share p-w) (share p)) (lowCut (p 2/p 1) (p 2/p 0))) -
        pairTapeLaw.real (below (Ico (share p) (share p+w)) (lowCut (p 2/p 1) (p 2/p 0)))| := by
  obtain ⟨a,b⟩ := window_has_pair p h
  have cutEq : (fun v => min (leftCut p v) (rightCut p v)) = lowCut (p 2/p 1) (p 2/p 0) := by
    funext v
    rw [leftCut,ite_eq_right a,rightCut,ite_eq_right b,lowCut,min_comm]
  have swaps := shifted_right w p w0 h
  dsimp only at swaps
  rw [cutEq] at swaps
  let B : Set RankPair := {z | baseline p z=1}
  let J : Set RankPair := {z | raw w p z=1}
  have mB : MeasurableSet B := measurable_baseline p (measurableSet_singleton _)
  have mJ : MeasurableSet J := measurable_raw w p (measurableSet_singleton _)
  have hB := measureReal_inter_add_sdiff (μ := pairTapeLaw) mJ (s := B)
  have hJ := measureReal_inter_add_sdiff (μ := pairTapeLaw) mB (s := J)
  have hb : pairTapeLaw.real B=p 1 := baseline_exact p vp 1
  have eq : pairTapeLaw.real J - p 1 =
      pairTapeLaw.real (J \ B) - pairTapeLaw.real (B \ J) := by
    rw [inter_comm J B] at hJ
    linarith
  change B \ J = _ ∧ J \ B = _ at swaps
  have j2 : original pairTapeLaw (raw w) p 2 = p 2 := by
    unfold original
    have e : {z | raw w p z = 2} =ᵐ[pairTapeLaw] {z | baseline p z = 2} :=
      Filter.Eventually.of_forall (exact_third w p)
    exact (measureReal_congr e).trans (baseline_exact p vp 2)
  have sum := original_sum (raw w) p (measurable_raw w p)
  have psum := vp.2
  rw [Fin.sum_univ_three] at sum psum
  have j0 : original pairTapeLaw (raw w) p 0 - p 0 = -(original pairTapeLaw (raw w) p 1 - p 1) := by
    linarith
  unfold totalVariation
  rw [Fin.sum_univ_three,j0,j2,abs_neg,sub_self,abs_zero]
  have change_eq : original pairTapeLaw (raw w) p 1 - p 1 =
      pairTapeLaw.real (J \ B) - pairTapeLaw.real (B \ J) := eq
  rw [change_eq,swaps.1,swaps.2,abs_sub_comm]
  ring

theorem raw_calibration_outside (w : ℝ) (p : Row) (vp : IsProbVec p)
    (h : ¬(1/4 ≤ share p ∧ share p ≤ 3/4)) : original pairTapeLaw (raw w) p = p := by
  classical
  have same : raw w p = baseline p := by
    funext z
    rw [raw,ite_eq_right (fun hm => h ⟨hm.1.1,hm.1.2.1⟩)]
  funext i
  unfold original
  rw [same]
  exact baseline_exact p vp i

end

end WhichStep.Basic.Stability.Jitter

end

section

/-! ## Uniform quadratic pair-ban invariance -/

namespace WhichStep.Basic.Stability.Jitter

open Probability (IsProbVec)
open MeasureTheory Set

noncomputable section

theorem mask_valid (p : Row) (vp : IsProbVec p) (S : Finset Choice.ThreeToken) (mass : 0 < ∑ a ∈ S, p a) :
    IsProbVec (BanInvariance.restrictLaw p S) :=
  Probability.isProbVec_restrictLaw vp.1 mass

private theorem mask_leftCut (p : Row) (S : Finset Choice.ThreeToken) (inc0 : 0 ∈ S) (inc2 : 2 ∈ S)
    (mass : 0 < ∑ a ∈ S, p a) (v : ℝ) : leftCut (BanInvariance.restrictLaw p S) v = leftCut p v := by
  have h0 : BanInvariance.restrictLaw p S 0 = p 0 / ∑ a ∈ S,p a := ite_eq_left inc0
  have h2 : BanInvariance.restrictLaw p S 2 = p 2 / ∑ a ∈ S,p a := ite_eq_left inc2
  rw [leftCut,leftCut,h0,h2]
  by_cases z : p 0=0
  · simp [z]
  · have nz := div_ne_zero z mass.ne'
    rw [ite_eq_right nz,ite_eq_right z]
    congr 1
    field_simp

private theorem mask_rightCut (p : Row) (S : Finset Choice.ThreeToken) (inc1 : 1 ∈ S) (inc2 : 2 ∈ S)
    (mass : 0 < ∑ a ∈ S, p a) (v : ℝ) : rightCut (BanInvariance.restrictLaw p S) v = rightCut p v := by
  have h1 : BanInvariance.restrictLaw p S 1 = p 1 / ∑ a ∈ S,p a := ite_eq_left inc1
  have h2 : BanInvariance.restrictLaw p S 2 = p 2 / ∑ a ∈ S,p a := ite_eq_left inc2
  rw [rightCut,rightCut,h1,h2]
  by_cases z : p 1=0
  · simp [z]
  · have nz := div_ne_zero z mass.ne'
    rw [ite_eq_right nz,ite_eq_right z]
    congr 1
    field_simp

private theorem mask_share (p : Row) (mass : 0 < ∑ a ∈ ({0,1} : Finset Choice.ThreeToken), p a) :
    share (BanInvariance.restrictLaw p ({0,1} : Finset Choice.ThreeToken)) = share p := by
  have h0 : BanInvariance.restrictLaw p ({0,1} : Finset Choice.ThreeToken) 0 = p 0 / (p 0+p 1) := by
    simp [BanInvariance.restrictLaw, Probability.restrictLaw,Finset.sum_pair (by decide : (0:Choice.ThreeToken) ≠ 1)]
  have h1 : BanInvariance.restrictLaw p ({0,1} : Finset Choice.ThreeToken) 1 = p 1 / (p 0+p 1) := by
    simp [BanInvariance.restrictLaw, Probability.restrictLaw,Finset.sum_pair (by decide : (0:Choice.ThreeToken) ≠ 1)]
  have ab : p 0+p 1 ≠ 0 := (show 0 < p 0+p 1 from by
    simpa [Finset.sum_pair (by decide : (0:Choice.ThreeToken) ≠ 1)] using mass).ne'
  rw [share,share,h0,h1,←add_div,div_self ab,div_one]

private theorem pair_split (S : Finset Choice.ThreeToken) (card : S.card=2) :
    S = {0,1} ∨ S={0,2} ∨ S={1,2} := by
  rcases Finset.card_eq_two.mp card with ⟨a,b,ne,rfl⟩
  fin_cases a <;> fin_cases b <;> first | contradiction | decide

/-- Outside the band strip, every positive pair ban preserves a surviving
sample, pointwise on the support of the tape. -/
theorem off_strip_ban (w : ℝ) (p : Row) (vp : IsProbVec p) (S : Finset Choice.ThreeToken)
    (card : S.card=2) (mass : 0 < ∑ a ∈ S,p a) (z : RankPair)
    (hz : z.1 ∈ Ico 0 1 ∧ z.2 ∈ Ico 0 1) (off : z ∉ betweenCuts w p)
    (pre : raw w p z ∈ S) : raw w (BanInvariance.restrictLaw p S) z = raw w p z := by
  have cuts := raw_cuts w p vp z hz.1
  rcases pair_split S card with rfl|rfl|rfl
  · have zero : BanInvariance.restrictLaw p ({0,1} : Finset Choice.ThreeToken) 2=0 :=
      ite_eq_right (by decide)
    rw [raw_binary_face w _ (mask_valid _ vp _ mass) zero z hz.1 hz.2,mask_share p mass]
    apply Eq.symm
    exact raw_matches_binary w p z
      (fun eq => (by decide : (2:Choice.ThreeToken) ∉ ({0,1} : Finset Choice.ThreeToken)) (eq ▸ pre)) off
  · have zero : BanInvariance.restrictLaw p ({0,2} : Finset Choice.ThreeToken) 1=0 :=
      ite_eq_right (by decide)
    rw [raw_face_left w _ zero z hz.1,mask_leftCut p _ (by decide) (by decide) mass]
    rcases Finset.mem_insert.mp pre with rfl'|val
    · rw [ite_eq_left (cuts.1 rfl'),rfl']
    · have e := Finset.mem_singleton.mp val
      rw [ite_eq_right (not_lt_of_ge (cuts.2.2 e).1),e]
  · have zero : BanInvariance.restrictLaw p ({1,2} : Finset Choice.ThreeToken) 0=0 :=
      ite_eq_right (by decide)
    rw [raw_face_right w _ zero z hz.1 hz.2,mask_rightCut p _ (by decide) (by decide) mass]
    rcases Finset.mem_insert.mp pre with rfl'|val
    · rw [ite_eq_left (cuts.2.1 rfl'),rfl']
    · have e := Finset.mem_singleton.mp val
      rw [ite_eq_right (not_lt_of_ge (cuts.2.2 e).2),e]

/-- Calibrate every queried row using a single added rank on the shared
tape. Invalid rows are outside the sampler's simplex domain. -/
def calibrated (w : ℝ) (p : Row) (z : RankPair × ℝ) : Choice.ThreeToken := by
  classical
  exact if vp : IsProbVec p then repair pairTapeLaw (raw w) (measurable_raw w) p vp z else 0

theorem calibrated_exact (w : ℝ) :
    BanInvariance.Exact (pairTapeLaw.prod Sampling.uniformRank) (calibrated w) := by
  intro p (vp : IsProbVec p) i
  simpa only [calibrated,dite_eq_left vp] using
    repair_atom pairTapeLaw (raw w) (measurable_raw w) p vp i

end

end WhichStep.Basic.Stability.Jitter

end

section

/-! Support reductions and both point-mass boundaries apply to
arbitrary sampler couplings, including their comparison with Gumbel.
-/

namespace WhichStep.Basic.Stability

open Finset
open Probability (IsCoupling)
variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem boundary_cell {p : X → ℝ} {q : Y → ℝ} {J : X → Y → ℝ}
    (law : IsCoupling p q J) (x : X) (y : Y) (absent : p x=0 ∨ q y=0) : J x y=0 := by
  apply le_antisymm _ (law.nonneg x y)
  rcases absent with hx|hy
  · rw [← hx,← law.row]
    exact single_le_sum (fun v _ => law.nonneg x v) (mem_univ y)
  · rw [← hy,← law.col]
    exact single_le_sum (fun v _ => law.nonneg v y) (mem_univ x)

end WhichStep.Basic.Stability

end

section

/-! ## Approximate three-token comparison cells

The pivot is clamped to the two compared log-odds. Each active piece loses
at most one monotonicity error and one cyclic-tournament error. The two
one-sided bounds keep the reversed choice difference from adding another
monotonicity error.
-/

namespace WhichStep.Basic.Stability.Ternary

open MeasureTheory Set

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]
variable (μ : Measure Ω) [IsFiniteMeasure μ]

def leftCut (E F : ℝ → Set Ω) (a b : ℝ) : Set Ω := (E a)ᶜ ∩ (F b)ᶜ
def rightCut (E H : ℝ → Set Ω) (a c : ℝ) : Set Ω := E a ∩ (H c)ᶜ

def cycles (E F H : ℝ → Set Ω) (a b : ℝ) : Set Ω :=
  (E a ∩ H (b-a) ∩ (F b)ᶜ) ∪ ((E a)ᶜ ∩ (H (b-a))ᶜ ∩ F b)

def Inversions (E : ℝ → Set Ω) (ε : ℝ) : Prop :=
  ∀ a b, a ≤ b → μ.real (E a \ E b) ≤ ε

private theorem mass_slice (Y W Z : Set Ω) (mY : MeasurableSet Y) (mW : MeasurableSet W)
    (mZ : MeasurableSet Z) (incl : Z ⊆ Y \ W) {p q d ε γ : ℝ} (γ0 : 0 ≤ γ)
    (hy : |μ.real Y-p| ≤ d) (hw : |μ.real W-q| ≤ d)
    (rev : μ.real (W \ Y) ≤ ε) (lost : μ.real ((Y \ W) \ Z) ≤ γ+ε) :
    |μ.real Z-(p-q)| ≤ 2*d+γ+ε := by
  have yeq := measureReal_inter_add_sdiff (μ := μ) (s := Y) mW
  have weq := measureReal_inter_add_sdiff (μ := μ) (s := W) mY
  rw [inter_comm] at weq
  have h₁ := measureReal_mono (μ := μ) incl
  have h₂ := measureReal_sdiff (μ := μ) incl mZ (measure_ne_top _ _)
  have pos : 0 ≤ μ.real (W \ Y) := measureReal_nonneg
  obtain ⟨hY₁,hY₂⟩ := abs_le.mp hy
  obtain ⟨hW₁,hW₂⟩ := abs_le.mp hw
  apply abs_le.mpr
  constructor <;> linarith

variable (E F H : ℝ → Set Ω)
variable (em : ∀ r, MeasurableSet (E r)) (fm : ∀ r, MeasurableSet (F r))
variable (hm : ∀ r, MeasurableSet (H r))
variable (P Q : ℝ → ℝ → ℝ)
variable (d ε γ : ℝ)
variable (eInv : Inversions μ E ε) (fInv : Inversions μ F ε) (hInv : Inversions μ H ε)
variable (cycles_le : ∀ a b, μ.real (cycles E F H a b) ≤ γ)
variable (left_law : ∀ a b, |μ.real (leftCut E F a b)-P a b| ≤ d)
variable (right_law : ∀ a c, |μ.real (rightCut E H a c)-Q a c| ≤ d)

def comparisonCell (a b a' c : ℝ) : Set Ω := leftCut E F a b ∩ rightCut E H a' c

include em fm hm eInv cycles_le left_law in
private theorem left_slice (a b a' c r : ℝ) (ar : a ≤ r) (γ0 : 0 ≤ γ)
    (tail : μ.real (E r \ E a') + μ.real (H c \ H (b-r)) ≤ ε) :
    |μ.real (comparisonCell E F H a b a' c ∩ E r) - (P a b-P r b)| ≤ 2*d+γ+ε := by
  let Y := leftCut E F a b
  let W := leftCut E F r b
  let Z := comparisonCell E F H a b a' c ∩ E r
  have mY : MeasurableSet Y := (em a).compl.inter (fm b).compl
  have mW : MeasurableSet W := (em r).compl.inter (fm b).compl
  have mR : MeasurableSet (rightCut E H a' c) := (em a').inter (hm c).compl
  have mZ : MeasurableSet Z := (mY.inter mR).inter (em r)
  have incl : Z ⊆ Y \ W := by
    intro w h
    exact ⟨h.1.1,fun wW => wW.1 h.2⟩
  have reverse : W \ Y ⊆ E a \ E r := by
    classical
    intro w h
    exact ⟨by by_contra no; exact h.2 ⟨no,h.1.2⟩,h.1.1⟩
  have lost : (Y \ W) \ Z ⊆
      ((E r \ E a') ∪ (H c \ H (b-r))) ∪ cycles E F H r b := by
    classical
    intro w h
    have er : w ∈ E r := by by_contra no; exact h.1.2 ⟨no,h.1.1.2⟩
    by_cases ea : w ∈ E a'
    · by_cases third : w ∈ H c
      · by_cases upper : w ∈ H (b-r)
        · exact Or.inr (Or.inl ⟨⟨er,upper⟩,h.1.1.2⟩)
        · exact Or.inl (Or.inr ⟨third,upper⟩)
      · exact False.elim (h.2 ⟨⟨h.1.1,⟨ea,third⟩⟩,er⟩)
    · exact Or.inl (Or.inl ⟨er,ea⟩)
  have loss : μ.real ((Y \ W) \ Z) ≤ γ+ε := by
    have h := measureReal_mono (μ := μ) lost
    have u := measureReal_union_le (μ := μ) ((E r \ E a') ∪ (H c \ H (b-r))) (cycles E F H r b)
    have v := measureReal_union_le (μ := μ) (E r \ E a') (H c \ H (b-r))
    linarith [cycles_le r b]
  exact mass_slice μ Y W Z mY mW mZ incl γ0 (left_law a b) (left_law r b)
    ((measureReal_mono reverse).trans (eInv a r ar)) loss

include em fm hm eInv cycles_le right_law in
private theorem right_slice (a b a' c r : ℝ) (ra : r ≤ a') (γ0 : 0 ≤ γ)
    (tail : μ.real (E a \ E r) + μ.real (F b \ F (r+c)) ≤ ε) :
    |μ.real (comparisonCell E F H a b a' c \ E r) - (Q a' c-Q r c)| ≤ 2*d+γ+ε := by
  let Y := rightCut E H a' c
  let W := rightCut E H r c
  let Z := comparisonCell E F H a b a' c \ E r
  have mY : MeasurableSet Y := (em a').inter (hm c).compl
  have mW : MeasurableSet W := (em r).inter (hm c).compl
  have mL : MeasurableSet (leftCut E F a b) := (em a).compl.inter (fm b).compl
  have mZ : MeasurableSet Z := (mL.inter mY).diff (em r)
  have incl : Z ⊆ Y \ W :=
    fun _ h => ⟨h.1.2,fun wW => h.2 wW.1⟩
  have reverse : W \ Y ⊆ E r \ E a' :=
    fun _ h => ⟨h.1.1,fun ea => h.2 ⟨ea,h.1.2⟩⟩
  have lost : (Y \ W) \ Z ⊆
      ((E a \ E r) ∪ (F b \ F (r+c))) ∪ cycles E F H r (r+c) := by
    classical
    intro w h
    have er : w ∉ E r := fun er => h.1.2 ⟨er,h.1.1.2⟩
    by_cases ea : w ∈ E a
    · exact Or.inl (Or.inl ⟨ea,er⟩)
    · by_cases fb : w ∈ F b
      · by_cases fc : w ∈ F (r+c)
        · have atC : w ∉ H c := h.1.1.2
          have hc : w ∉ H (r+c-r) := by simpa only [show r+c-r=c by ring] using atC
          exact Or.inr (Or.inr ⟨⟨er,hc⟩,fc⟩)
        · exact Or.inl (Or.inr ⟨fb,fc⟩)
      · exact False.elim (h.2 ⟨⟨⟨ea,fb⟩,h.1.1⟩,er⟩)
  have loss : μ.real ((Y \ W) \ Z) ≤ γ+ε := by
    have h := measureReal_mono (μ := μ) lost
    have u := measureReal_union_le (μ := μ) ((E a \ E r) ∪ (F b \ F (r+c))) (cycles E F H r (r+c))
    have v := measureReal_union_le (μ := μ) (E a \ E r) (F b \ F (r+c))
    linarith [cycles_le r (r+c)]
  exact mass_slice μ Y W Z mY mW mZ incl γ0 (right_law a' c) (right_law r c)
    ((measureReal_mono reverse).trans (eInv r a' ra)) loss

include em fm hm eInv fInv hInv cycles_le left_law right_law in
/-- The mass of a comparison cell is within `2(2d+γ+ε)` of its four-branch
unary formula, with the pivot clamped to the two compared log-odds.
The unary errors, cycle bound, and inversion rate remain separate. -/
theorem cell_error (a b a' c : ℝ) (d0 : 0 ≤ d) (ε0 : 0 ≤ ε) (γ0 : 0 ≤ γ) :
    |μ.real (comparisonCell E F H a b a' c) -
      (if a' ≤ a then 0
       else if b ≤ a+c then Q a' c-Q a c
       else if a'+c ≤ b then P a b-P a' b
       else (P a b-P (b-c) b)+(Q a' c-Q (b-c) c))| ≤ 2*(2*d+γ+ε) := by
  classical
  let Z := comparisonCell E F H a b a' c
  by_cases no : a' ≤ a
  · rw [ite_eq_left no]
    have incl : Z ⊆ E a' \ E a := fun _ h => ⟨h.2.1,h.1.1⟩
    have mass := (measureReal_mono (μ := μ) incl).trans (eInv a' a no)
    rw [sub_zero,abs_of_nonneg measureReal_nonneg]
    linarith
  rw [ite_eq_right no]
  have aa : a ≤ a' := (lt_of_not_ge no).le
  by_cases lo : b ≤ a+c
  · rw [ite_eq_left lo]
    have e : Z \ E a = Z := by
      ext w
      exact ⟨And.left,fun h => ⟨h,h.1.1⟩⟩
    have err : μ.real (E a \ E a) + μ.real (F b \ F (a+c)) ≤ ε := by
      simpa only [sdiff_self,measureReal_empty,zero_add] using fInv b (a+c) lo
    have h := right_slice μ E F H em fm hm Q d ε γ eInv cycles_le right_law
      a b a' c a aa γ0 err
    change |μ.real (Z \ E a)-(Q a' c-Q a c)| ≤ _ at h
    rw [e] at h
    exact h.trans (by linarith)
  rw [ite_eq_right lo]
  by_cases hi : a'+c ≤ b
  · rw [ite_eq_left hi]
    have e : Z ∩ E a' = Z := by
      ext w
      exact ⟨And.left,fun h => ⟨h,h.2.1⟩⟩
    have err : μ.real (E a' \ E a') + μ.real (H c \ H (b-a')) ≤ ε := by
      simpa only [sdiff_self,measureReal_empty,zero_add] using hInv c (b-a') (by linarith)
    have h := left_slice μ E F H em fm hm P d ε γ eInv cycles_le left_law
      a b a' c a' aa γ0 err
    change |μ.real (Z ∩ E a')-(P a b-P a' b)| ≤ _ at h
    rw [e] at h
    exact h.trans (by linarith)
  rw [ite_eq_right hi]
  let r := b-c
  have ar : a ≤ r := by dsimp [r]; linarith
  have ra : r ≤ a' := by dsimp [r]; linarith
  have errL : μ.real (E r \ E a') + μ.real (H c \ H (b-r)) ≤ ε := by
    rw [show b-r=c by dsimp [r]; ring,sdiff_self,measureReal_empty,add_zero]
    exact eInv r a' ra
  have errR : μ.real (E a \ E r) + μ.real (F b \ F (r+c)) ≤ ε := by
    rw [show r+c=b by dsimp [r]; ring,sdiff_self,measureReal_empty,add_zero]
    exact eInv a r ar
  have hl := left_slice μ E F H em fm hm P d ε γ eInv cycles_le left_law
    a b a' c r ar γ0 errL
  have hr := right_slice μ E F H em fm hm Q d ε γ eInv cycles_le right_law
    a b a' c r ra γ0 errR
  have add := measureReal_inter_add_sdiff (μ := μ) (s := Z) (em r)
  have tri := abs_add_le (μ.real (Z ∩ E r)-(P a b-P r b)) (μ.real (Z \ E r)-(Q a' c-Q r c))
  change |μ.real (Z ∩ E r)-(P a b-P r b)| ≤ _ at hl
  change |μ.real (Z \ E r)-(Q a' c-Q r c)| ≤ _ at hr
  have e : μ.real Z - ((P a b-P r b)+(Q a' c-Q r c)) =
      (μ.real (Z ∩ E r)-(P a b-P r b))+(μ.real (Z \ E r)-(Q a' c-Q r c)) := by
    rw [← add]
    ring
  change |μ.real Z - ((P a b-P r b)+(Q a' c-Q r c))| ≤ _
  rw [e]
  exact tri.trans (by linarith)

end

end WhichStep.Basic.Stability.Ternary

end

section

/-! ## Exact event identities for three alternatives

The two comparisons against the third alternative are linked by addition
of the utility differences. This gives nested event differences in the
two outer regimes and a disjoint union of two differences in the middle.
-/

namespace WhichStep.Basic.Stability.Ternary

open MeasureTheory Set

noncomputable section

variable {Ω : Type*}

def left (u v : Ω → ℝ) (A B : ℝ) : Set Ω :=
  {w | A ≤ u w ∧ B ≤ u w+v w}

def right (u v : Ω → ℝ) (A C : ℝ) : Set Ω :=
  {w | u w < A ∧ C ≤ v w}

def thresholdCell (u v : Ω → ℝ) (A B A' C : ℝ) : Set Ω :=
  left u v A B ∩ right u v A' C

theorem left_antitone (u v : Ω → ℝ) (B : ℝ) : Antitone (fun A => left u v A B) :=
  fun _ _ h _ hw => ⟨h.trans hw.1, hw.2⟩

theorem right_monotone (u v : Ω → ℝ) (C : ℝ) : Monotone (fun A => right u v A C) :=
  fun _ _ h _ hw => ⟨hw.1.trans_le h,hw.2⟩

theorem empty_cell (u v : Ω → ℝ) (A B A' C : ℝ) (order : A' ≤ A) :
    thresholdCell u v A B A' C = ∅ := by
  ext w
  exact ⟨fun h => (h.2.1.not_ge (order.trans h.1.1)).elim, False.elim⟩

theorem cell_right_diff (u v : Ω → ℝ) (A B A' C : ℝ) (third : B ≤ A+C) :
    thresholdCell u v A B A' C = right u v A' C \ right u v A C := by
  ext w
  constructor
  · intro h
    exact ⟨h.2,fun l => l.1.not_ge h.1.1⟩
  · rintro ⟨h,notRight⟩
    have lo : A ≤ u w := le_of_not_gt (fun a => notRight ⟨a,h.2⟩)
    have hi := h.2
    exact ⟨⟨lo,by linarith⟩,h⟩

theorem cell_left_diff (u v : Ω → ℝ) (A B A' C : ℝ) (third : A'+C ≤ B) :
    thresholdCell u v A B A' C = left u v A B \ left u v A' B := by
  ext w
  constructor
  · intro h
    exact ⟨h.1,fun l => h.2.1.not_ge l.1⟩
  · rintro ⟨h,notLeft⟩
    have hi : u w < A' := lt_of_not_ge (fun a => notLeft ⟨a,h.2⟩)
    have lo := h.2
    exact ⟨h,⟨hi,by linarith⟩⟩

theorem cell_middle (u v : Ω → ℝ) (A B A' C : ℝ)
    (lower : A+C ≤ B) (upper : B ≤ A'+C) :
    thresholdCell u v A B A' C =
      (left u v A B \ left u v (B-C) B) ∪
        (right u v A' C \ right u v (B-C) C) := by
  ext w
  constructor
  · intro h
    by_cases l : u w < B-C
    · exact Or.inl ⟨h.1,fun p => l.not_ge p.1⟩
    · exact Or.inr ⟨h.2,fun p => l p.1⟩
  · rintro (⟨h,other⟩|⟨h,other⟩)
    · have hi : u w < B-C := lt_of_not_ge (fun e => other ⟨e,h.2⟩)
      have sum := h.2
      exact ⟨h,⟨by linarith,by linarith⟩⟩
    · have lo : B-C ≤ u w := le_of_not_gt (fun e => other ⟨e,h.2⟩)
      have ge := h.2
      exact ⟨⟨by linarith,by linarith⟩,h⟩

theorem middle_disjoint (u v : Ω → ℝ) (A B A' C : ℝ) :
    Disjoint (left u v A B \ left u v (B-C) B)
      (right u v A' C \ right u v (B-C) C) := by
  apply Set.disjoint_left.mpr
  intro w hl hr
  have hi : u w < B-C := lt_of_not_ge (fun e => hl.2 ⟨e,hl.1.2⟩)
  exact hr.2 ⟨hi,hr.1.2⟩

variable [MeasurableSpace Ω]

theorem left_measurable (u v : Ω → ℝ) (hu : Measurable u) (hv : Measurable v) (A B : ℝ) :
    MeasurableSet (left u v A B) :=
  (measurableSet_le measurable_const hu).inter (measurableSet_le measurable_const (hu.add hv))

theorem right_measurable (u v : Ω → ℝ) (hu : Measurable u) (hv : Measurable v) (A C : ℝ) :
    MeasurableSet (right u v A C) :=
  (measurableSet_lt hu measurable_const).inter (measurableSet_le measurable_const hv)

/-- The exact four-branch cell law uses only the unary choice-event
probabilities of the appropriate shifted parameters. -/
theorem cell_mass (μ : Measure Ω) [IsFiniteMeasure μ]
    (u v : Ω → ℝ) (hu : Measurable u) (hv : Measurable v) (A B A' C : ℝ) :
    μ.real (thresholdCell u v A B A' C) =
      if A' ≤ A then 0
      else if B ≤ A+C then μ.real (right u v A' C) - μ.real (right u v A C)
      else if A'+C ≤ B then μ.real (left u v A B) - μ.real (left u v A' B)
      else (μ.real (left u v A B) - μ.real (left u v (B-C) B)) +
        (μ.real (right u v A' C) - μ.real (right u v (B-C) C)) := by
  classical
  by_cases order : A' ≤ A
  · rw [ite_eq_left order,empty_cell u v _ _ _ _ order,measureReal_empty]
  rw [ite_eq_right order]
  have h : A < A' := lt_of_not_ge order
  by_cases lo : B ≤ A+C
  · rw [ite_eq_left lo,cell_right_diff _ _ _ _ _ _ lo,
      measureReal_sdiff (right_monotone u v C h.le) (right_measurable _ _ hu hv _ _)]
  rw [ite_eq_right lo]
  by_cases hi : A'+C ≤ B
  · rw [ite_eq_left hi,cell_left_diff _ _ _ _ _ _ hi,
      measureReal_sdiff (left_antitone u v B h.le) (left_measurable _ _ hu hv _ _)]
  rw [ite_eq_right hi,cell_middle _ _ _ _ _ _ (le_of_not_ge lo) (le_of_not_ge hi),
    measureReal_union (middle_disjoint u v A B A' C)
      ((right_measurable _ _ hu hv _ _).diff (right_measurable _ _ hu hv _ _)),
    measureReal_sdiff (left_antitone u v B (by linarith)) (left_measurable _ _ hu hv _ _),
    measureReal_sdiff (right_monotone u v C (by linarith)) (right_measurable _ _ hu hv _ _)]

end

end WhichStep.Basic.Stability.Ternary

end

section

/-! ## Exact off-diagonal Gumbel cells on three tokens -/

namespace WhichStep.Basic.Stability.Ternary

open MeasureTheory ProbabilityTheory Set Real
open Choice (maskedSoftmax)

noncomputable section

variable {n : ℕ}
local notation "Tok" => Fin (n+1)

private def score (j k : Tok) (r s : ℝ) (a : Tok) : ℝ :=
  if a = j then r else if a = k then s else 0

private theorem positive (i j k : Tok) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (r s : ℝ) (a : Tok) :
    0 < BanInvariance.triple i j k r s a ↔ a ∈ ({i,j,k} : Finset Tok) := by
  rw [← BanInvariance.mem_positiveSupport, BanInvariance.triple_positiveSupport i j k ij ik jk]

private theorem log_score (i j k : Tok) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (r s : ℝ) (a : Tok) (member : a ∈ ({i,j,k} : Finset Tok)) :
    log (BanInvariance.triple i j k r s a) = score j k r s a - log (1+exp r+exp s) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at member
  rcases member with rfl|rfl|rfl
  · simp only [BanInvariance.triple,score,ij,ik,ite_true,ite_false,add_zero]
    rw [log_div (by norm_num) (by positivity),log_one]
  · simp only [BanInvariance.triple,score,Ne.symm ij,jk,ite_true,ite_false,zero_add,add_zero]
    rw [log_div (exp_pos _).ne' (by positivity),log_exp]
  · simp only [BanInvariance.triple,score,Ne.symm ik,Ne.symm jk,ite_true,ite_false,zero_add]
    rw [log_div (exp_pos _).ne' (by positivity),log_exp]

private theorem weak_iff_scores (i j k : Tok) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (r s : ℝ) (a : Tok) (g : Tok → ℝ) (ha : a ∈ ({i,j,k} : Finset Tok)) :
    BanInvariance.Weak (BanInvariance.triple i j k r s) g a ↔
      ∀ b ∈ ({i,j,k} : Finset Tok), score j k r s b + g b ≤ score j k r s a + g a := by
  constructor
  · intro h b hb
    have e := h.2 b ((positive i j k ij ik jk r s b).2 hb)
    beta_reduce at e
    rw [log_score i j k ij ik jk r s b hb,log_score i j k ij ik jk r s a ha] at e
    linarith
  · intro h
    refine ⟨(positive i j k ij ik jk r s a).2 ha,?_⟩
    intro b bp
    have hb := (positive i j k ij ik jk r s b).1 bp
    beta_reduce
    rw [log_score i j k ij ik jk r s b hb,log_score i j k ij ik jk r s a ha]
    linarith [h b hb]

def clockGap (i j : Tok) (w : Tok → ℝ) : ℝ := BanInvariance.utility w i - BanInvariance.utility w j

theorem clockGap_measurable (i j : Tok) : Measurable (clockGap i j) := by
  unfold clockGap BanInvariance.utility
  fun_prop

private theorem weak_left (i j k : Tok) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (r s : ℝ) (w : Tok → ℝ) :
    BanInvariance.Weak (BanInvariance.triple i j k r s) (BanInvariance.utility w) i ↔ w ∈ left (clockGap i j) (clockGap j k) r s := by
  rw [weak_iff_scores i j k ij ik jk r s i _ (by simp)]
  have si : score j k r s i = 0 := by simp [score,ij,ik]
  have sj : score j k r s j = r := by simp [score]
  have sk : score j k r s k = s := by simp [score,Ne.symm jk]
  change _ ↔ (r ≤ clockGap i j w ∧ s ≤ clockGap i j w + clockGap j k w)
  constructor
  · intro h
    have one := h j (by simp)
    have two := h k (by simp)
    rw [si,sj] at one
    rw [si,sk] at two
    unfold clockGap
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨hle,hge⟩ a ha
    unfold clockGap at hle hge
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · rfl
    · rw [si,sj]
      linarith
    · rw [si,sk]
      linarith

private theorem weak_right (i j k : Tok) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (r s : ℝ) (w : Tok → ℝ) :
    BanInvariance.Weak (BanInvariance.triple i j k r s) (BanInvariance.utility w) j ↔
      clockGap i j w ≤ r ∧ s-r ≤ clockGap j k w := by
  rw [weak_iff_scores i j k ij ik jk r s j _ (by simp)]
  have si : score j k r s i = 0 := by simp [score,ij,ik]
  have sj : score j k r s j = r := by simp [score]
  have sk : score j k r s k = s := by simp [score,Ne.symm jk]
  constructor
  · intro h
    have one := h i (by simp)
    have two := h k (by simp)
    rw [si,sj] at one
    rw [sk,sj] at two
    unfold clockGap
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨hle,hge⟩ a ha
    unfold clockGap at hle hge
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · rw [si,sj]
      linarith
    · rfl
    · rw [sk,sj]
      linarith

theorem draw_left (i j k : Tok) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (A B : ℝ) :
    {w | Sampling.draw (BanInvariance.triple i j k A B) w = i} =ᵐ[Sampling.clocks (Tok)]
      left (clockGap i j) (clockGap j k) A B := by
  let p := BanInvariance.triple i j k A B
  have hp := BanInvariance.triple_valid i j k A B
  filter_upwards [BanInvariance.gumbel_weak p hp] with w same
  exact (same i).trans (weak_left i j k ij ik jk A B w)

theorem draw_right (i j k : Tok) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (A C : ℝ) :
    {w | Sampling.draw (BanInvariance.triple i j k A (A+C)) w = j} =ᵐ[Sampling.clocks (Tok)]
      right (clockGap i j) (clockGap j k) A C := by
  let p := BanInvariance.triple i j k A (A+C)
  have hp := BanInvariance.triple_valid i j k A (A+C)
  filter_upwards [BanInvariance.gumbel_weak p hp] with w same
  have e := (same j).trans (weak_right i j k ij ik jk A (A+C) w)
  rw [show A+C-A=C by ring] at e
  change Sampling.draw p w = j ↔ (clockGap i j w < A ∧ C ≤ clockGap j k w)
  constructor
  · intro hj
    obtain ⟨le,hC⟩ := e.mp hj
    have ne : clockGap i j w ≠ A := by
      intro tie
      have wi : w ∈ left (clockGap i j) (clockGap j k) A (A+C) := by
        change A ≤ clockGap i j w ∧ A+C ≤ clockGap i j w+clockGap j k w
        rw [tie]
        exact ⟨le_rfl,by linarith⟩
      have eq := (same i).mpr ((weak_left i j k ij ik jk A (A+C) w).mpr wi)
      exact ij (eq.symm.trans hj)
    exact ⟨lt_of_le_of_ne le ne,hC⟩
  · exact fun ⟨lo,hi⟩ => e.mpr ⟨lo.le,hi⟩

theorem left_mass (i j k : Tok) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (A B : ℝ) :
    (Sampling.clocks (Tok)).real (left (clockGap i j) (clockGap j k) A B) = BanInvariance.triple i j k A B i := by
  have hp := BanInvariance.triple_valid i j k A B
  rw [← measureReal_congr (draw_left i j k ij ik jk A B), Sampling.draw_law _ ⟨hp.1, hp.2⟩]

theorem right_mass (i j k : Tok) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (A C : ℝ) :
    (Sampling.clocks (Tok)).real (right (clockGap i j) (clockGap j k) A C) = BanInvariance.triple i j k A (A+C) j := by
  have hp := BanInvariance.triple_valid i j k A (A+C)
  rw [← measureReal_congr (draw_right i j k ij ik jk A C),Sampling.draw_law _ ⟨hp.1, hp.2⟩]

/-- Closed form of the off-diagonal shared-Gumbel cell for two rows on a common
three-token support, as a four-branch formula in the three-point laws. The canonical logit normalization sets the first logit to zero. -/
theorem ternary_gumbel_cell (i j k : Tok) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (A B A' C : ℝ) :
    (let p := BanInvariance.triple i j k A B
     let q := BanInvariance.triple i j k A' (A'+C)
     Sampling.raceTable p q i j =
       if A' ≤ A then 0
       else if B ≤ A+C then q j - BanInvariance.triple i j k A (A+C) j
       else if A'+C ≤ B then p i - BanInvariance.triple i j k A' B i
       else (p i - BanInvariance.triple i j k (B-C) B i) + (q j - BanInvariance.triple i j k (B-C) B j)) := by
  dsimp only
  let p := BanInvariance.triple i j k A B
  let q := BanInvariance.triple i j k A' (A'+C)
  have hp := BanInvariance.triple_valid i j k A B
  have hq := BanInvariance.triple_valid i j k A' (A'+C)
  have m : Sampling.raceTable p q i j =
      (Sampling.clocks (Tok)).real (thresholdCell (clockGap i j) (clockGap j k) A B A' C) := by
    have e := congrFun (congrFun (Gumbel.draw_table p q hp hq) i) j
    rw [← e]
    apply measureReal_congr
    filter_upwards [draw_left i j k ij ik jk A B,draw_right i j k ij ik jk A' C] with w l r
    exact and_congr l r
  rw [m,cell_mass _ _ _ (clockGap_measurable i j) (clockGap_measurable j k)]
  simp only [left_mass i j k ij ik jk,right_mass i j k ij ik jk,show B-C+C=B by ring]

/-- Softmax over three distinct alternatives `i, j, k` with all others banned, written
through the closed-form three-point law `triple`. -/
theorem maskedSoftmax_three_eq_triple (i j k : Tok) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (x : Tok → ℝ) :
    maskedSoftmax {i,j,k} x = BanInvariance.triple i j k (x j-x i) (x k-x i) := by
  have Z : (∑ b ∈ ({i,j,k} : Finset Tok), exp (x b)) =
      exp (x i) * (1+exp (x j-x i)+exp (x k-x i)) := by
    simp [Finset.sum_insert,ij,ik,jk,exp_sub]
    field_simp [exp_ne_zero]
    ring
  funext a
  by_cases ai : a = i
  · subst a
    simp [maskedSoftmax,BanInvariance.triple,ij,ik,Z]
    field_simp [exp_ne_zero]
  · by_cases aj : a = j
    · subst a
      simp [maskedSoftmax,BanInvariance.triple,Ne.symm ij,jk,Z,exp_sub]
      have pos : 0 < 1+exp (x j) / exp (x i)+exp (x k) / exp (x i) := by positivity
      field_simp [exp_ne_zero,pos.ne']
    · by_cases ak : a = k
      · subst a
        simp [maskedSoftmax,BanInvariance.triple,Ne.symm ik,Ne.symm jk,Z,exp_sub]
        have pos : 0 < 1+exp (x j) / exp (x i)+exp (x k) / exp (x i) := by positivity
        field_simp [exp_ne_zero,pos.ne']
      · simp [maskedSoftmax,BanInvariance.triple,ai,aj,ak]

end

end WhichStep.Basic.Stability.Ternary

end

section

/-! ## Three-token stability on a common positive support

The anchored Condorcet argument needs just two masks per choice event.
This gives the interior constants and leaves room to transfer the bound
to boundary distributions.
-/

namespace WhichStep.Basic.Stability.Ternary

open Probability (IsProbVec)
open MeasureTheory Set Real

noncomputable section

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (pick : (V → ℝ) → Ω → V)

private def beats (p : V → ℝ) (a b : V) : Set Ω :=
  {u | pick (BanInvariance.restrictLaw p {a,b}) u=a}

private def winEvent (p : V → ℝ) (a : V) :=
  BanInvariance.winner (BanInvariance.positiveSupport p) (beats pick p) a

omit [MeasurableSpace Ω] in
private theorem win_pair (p : V → ℝ) (a b c : V) (ab : a ≠ b) (ac : a ≠ c)
    (sup : BanInvariance.positiveSupport p = {a,b,c}) :
    winEvent pick p a = beats pick p a b ∩ beats pick p a c := by
  ext w
  simp only [winEvent,BanInvariance.winner,sup,mem_ofPred_eq,mem_inter_iff,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro h
    exact ⟨h.2 b (Or.inr (Or.inl rfl)) ab.symm,h.2 c (Or.inr (Or.inr rfl)) ac.symm⟩
  · rintro ⟨left,right⟩
    exact ⟨Or.inl trivial,fun _ h ne => h.elim (fun eq => (ne eq).elim)
      (fun h => h.elim (fun eq => eq.symm ▸ left) (fun eq => eq.symm ▸ right))⟩

variable (exactLaw : BanInvariance.Exact μ pick)

include exactLaw in
private theorem binary_pick_support (a b : V) (ab : a ≠ b) (r : ℝ) :
    ∀ᵐ u ∂μ, pick (BanInvariance.binary a b r) u=a ∨ pick (BanInvariance.binary a b r) u=b := by
  have v := BanInvariance.binary_valid a b r
  filter_upwards [BanInvariance.calibrated_support μ (BanInvariance.binary a b r) (pick (BanInvariance.binary a b r))
    (exactLaw (BanInvariance.binary a b r) v)] with u pos
  have h := (BanInvariance.mem_positiveSupport _ _).mpr pos
  rw [BanInvariance.binary_positiveSupport a b ab r,Finset.mem_insert,Finset.mem_singleton] at h
  exact h

include exactLaw in
private theorem anchor_disagreement (p : V → ℝ) (pv : IsProbVec p) (a b c : V)
    (ab : a ≠ b) (ac : a ≠ c)
    (sup : BanInvariance.positiveSupport p = {a,b,c})
    (η : ℝ) (ban : BanInvariance.ApproxBanAt μ pick p η) :
    μ.real (PairedEvaluation.disagreement {u | pick p u=a} (winEvent pick p a)) ≤ 2*η := by
  have incl : PairedEvaluation.disagreement {u | pick p u=a} (winEvent pick p a) ≤ᵐ[μ]
      BanInvariance.pairViolation pick p {a,b} ∪ BanInvariance.pairViolation pick p {a,c} := by
    filter_upwards [BanInvariance.calibrated_support μ p (pick p) (exactLaw p pv)] with u hu
    intro h
    obtain ⟨j,hj,bad⟩ := BanInvariance.anchored_inclusion (BanInvariance.positiveSupport p) (pick p) (beats pick p) a
      ((BanInvariance.mem_positiveSupport _ _).mpr hu) h
    have jne := (Finset.mem_erase.mp hj).1
    have hmem := (Finset.mem_erase.mp hj).2
    rw [sup,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hmem
    have violate : u ∈ BanInvariance.pairViolation pick p {a,j} := by
      rcases bad with ⟨eq,fail⟩|⟨eq,win⟩
      · exact ⟨by simp [eq],fun h => fail (h.trans eq)⟩
      · exact ⟨by simp [eq],fun h => jne (eq.symm.trans (h.symm.trans win))⟩
    rcases hmem with eq|eq|eq
    · exact False.elim (jne eq)
    · exact Or.inl (eq ▸ violate)
    · exact Or.inr (eq ▸ violate)
  have pa : 0 < p a := (BanInvariance.mem_positiveSupport _ _).mp (by simp [sup])
  have e (j : V) (ne : a ≠ j) :
      μ.real (BanInvariance.pairViolation pick p {a,j}) ≤ η :=
    ban _ (Finset.card_pair ne) (pa.trans_le
      (Finset.single_le_sum (fun i _ => pv.1 i) (by simp)))
  have first := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae incl)
  change μ.real (PairedEvaluation.disagreement {u | pick p u=a} (winEvent pick p a)) ≤
    μ.real (BanInvariance.pairViolation pick p {a,b} ∪ BanInvariance.pairViolation pick p {a,c}) at first
  have last := (measureReal_union_le (μ := μ) (BanInvariance.pairViolation pick p {a,b})
    (BanInvariance.pairViolation pick p {a,c})).trans (add_le_add (e b ab) (e c ac))
  linarith

variable (i j k : V) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
variable (η : ℝ) (ban : BanInvariance.TripleBan μ pick η)

include exactLaw ij ik jk ban in
private theorem left_disagree (r s : ℝ) :
    μ.real (PairedEvaluation.disagreement {u | pick (BanInvariance.triple i j k r s) u=i}
      (leftCut (BanInvariance.edge pick i j) (BanInvariance.edge pick i k) r s)) ≤ 2*η := by
  let p := BanInvariance.triple i j k r s
  let raw := leftCut (BanInvariance.edge pick i j) (BanInvariance.edge pick i k) r s
  have sup := BanInvariance.triple_positiveSupport i j k ij ik jk r s
  have cv := BanInvariance.triple_valid i j k r s
  have card : (BanInvariance.positiveSupport p).card = 3 := by
    rw [sup,Finset.card_insert_of_notMem (by simp [ij,ik]),Finset.card_pair jk]
  have rows := BanInvariance.triple_rows i j k ij ik jk r s
  have equiv : winEvent pick p i =ᵐ[μ] raw := by
    rw [win_pair pick p i j k ij ik sup]
    filter_upwards [binary_pick_support μ pick exactLaw i j ij r,
      binary_pick_support μ pick exactLaw i k ik s] with u h₁ h₂
    change (pick (BanInvariance.restrictLaw p {i,j}) u=i ∧ pick (BanInvariance.restrictLaw p {i,k}) u=i) ↔
      (pick (BanInvariance.binary i j r) u≠j ∧ pick (BanInvariance.binary i k s) u≠k)
    rw [rows.1,rows.2.1]
    exact and_congr ⟨fun e h => ij (e.symm.trans h),fun e => h₁.resolve_right e⟩
      ⟨fun e h => ik (e.symm.trans h),fun e => h₂.resolve_right e⟩
  have e : PairedEvaluation.disagreement {u | pick p u=i} (winEvent pick p i) =ᵐ[μ]
      PairedEvaluation.disagreement {u | pick p u=i} raw := by
    filter_upwards [equiv] with w h
    simp only [PairedEvaluation.disagreement,mem_union,mem_sdiff,h]
  rw [← measureReal_congr e]
  exact anchor_disagreement μ pick exactLaw p cv i j k ij ik sup η (ban p cv card)

include exactLaw ij ik jk ban in
private theorem right_disagree (r c : ℝ) :
    μ.real (PairedEvaluation.disagreement {u | pick (BanInvariance.triple i j k r (r+c)) u=j}
      (rightCut (BanInvariance.edge pick i j) (BanInvariance.edge pick j k) r c)) ≤ 2*η := by
  let p := BanInvariance.triple i j k r (r+c)
  let raw := rightCut (BanInvariance.edge pick i j) (BanInvariance.edge pick j k) r c
  have sup := BanInvariance.triple_positiveSupport i j k ij ik jk r (r+c)
  have cv := BanInvariance.triple_valid i j k r (r+c)
  have card : (BanInvariance.positiveSupport p).card = 3 := by
    rw [sup,Finset.card_insert_of_notMem (by simp [ij,ik]),Finset.card_pair jk]
  have sup' : BanInvariance.positiveSupport p = {j,i,k} := by
    rw [sup,Finset.insert_comm]
  have rows := BanInvariance.triple_rows i j k ij ik jk r (r+c)
  rw [show r+c-r=c by ring] at rows
  have equiv : winEvent pick p j =ᵐ[μ] raw := by
    rw [win_pair pick p j i k ij.symm jk sup']
    filter_upwards [binary_pick_support μ pick exactLaw j k jk c] with u h
    change (pick (BanInvariance.restrictLaw p {j,i}) u=j ∧ pick (BanInvariance.restrictLaw p {j,k}) u=j) ↔
      (pick (BanInvariance.binary i j r) u=j ∧ pick (BanInvariance.binary j k c) u≠k)
    rw [Finset.pair_comm j i,rows.1,rows.2.2]
    exact and_congr_right' ⟨fun e f => jk (e.symm.trans f),fun e => h.resolve_right e⟩
  have e : PairedEvaluation.disagreement {u | pick p u=j} (winEvent pick p j) =ᵐ[μ]
      PairedEvaluation.disagreement {u | pick p u=j} raw := by
    filter_upwards [equiv] with w h
    simp only [PairedEvaluation.disagreement,mem_union,mem_sdiff,h]
  rw [← measureReal_congr e]
  exact anchor_disagreement μ pick exactLaw p cv j i k ij.symm jk sup' η (ban p cv card)

include exactLaw ij ik jk ban in
private theorem calibrated_cycles (r s : ℝ) :
    μ.real (cycles (BanInvariance.edge pick i j) (BanInvariance.edge pick i k) (BanInvariance.edge pick j k) r s) ≤ 3*η := by
  let p := BanInvariance.triple i j k r s
  have vp := BanInvariance.triple_valid i j k r s
  have sup := BanInvariance.triple_positiveSupport i j k ij ik jk r s
  have card : (BanInvariance.positiveSupport p).card = 3 := by
    rw [sup,Finset.card_insert_of_notMem (by simp [ij,ik]),Finset.card_pair jk]
  have rows := BanInvariance.triple_rows i j k ij ik jk r s
  have support := BanInvariance.calibrated_support μ p (pick p) (exactLaw p vp)
  have incl : cycles (BanInvariance.edge pick i j) (BanInvariance.edge pick i k) (BanInvariance.edge pick j k) r s ≤ᵐ[μ]
    {w |
      (pick (BanInvariance.restrictLaw p {i,j}) w=j ∧ pick (BanInvariance.restrictLaw p {j,k}) w=k ∧
        pick (BanInvariance.restrictLaw p {i,k}) w=i) ∨
      (pick (BanInvariance.restrictLaw p {i,j}) w=i ∧ pick (BanInvariance.restrictLaw p {j,k}) w=j ∧
        pick (BanInvariance.restrictLaw p {i,k}) w=k)} := by
    filter_upwards [binary_pick_support μ pick exactLaw i j ij r,
      binary_pick_support μ pick exactLaw i k ik s,
      binary_pick_support μ pick exactLaw j k jk (s-r)] with w e f h
    intro cyc
    unfold p
    rw [rows.1,rows.2.1,rows.2.2]
    rcases cyc with ⟨⟨er,hr⟩,fr⟩|⟨⟨er,hr⟩,fr⟩
    · exact Or.inl ⟨er,hr,f.resolve_right fr⟩
    · exact Or.inr ⟨e.resolve_right er,h.resolve_right hr,fr⟩
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae incl)).trans
    (BanInvariance.triangle_cycle_le μ pick p η vp support (ban p vp card) i j k ij ik jk sup)

omit [MeasurableSpace Ω] in
private theorem xor_inter_subset (A B C D : Set Ω) :
    PairedEvaluation.disagreement (A ∩ B) (C ∩ D) ⊆
      PairedEvaluation.disagreement A C ∪ PairedEvaluation.disagreement B D := by
  classical
  intro w
  simp only [PairedEvaluation.disagreement,mem_union,mem_sdiff,mem_inter_iff]
  tauto

section GumbelComparison

variable {n : ℕ}
local notation "Tok" => Fin (n+1)

def pairAtom (μ : Measure Ω) (pick : (Tok → ℝ) → Ω → Tok)
    (p q : Tok → ℝ) (a b : Tok) : ℝ :=
  μ.real {u | pick p u=a ∧ pick q u=b}

/-- The interior stability bound obtained from anchored errors is
(18\eta+2\epsilon_1) per off-diagonal entry. -/
theorem interior_cell_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (pick : (Tok → ℝ) → Ω → Tok) (meas : ∀ p, ∀ a, MeasurableSet {u | pick p u=a})
    (exactLaw : BanInvariance.Exact μ pick) (η : ℝ) (η0 : 0 < η) (η1 : η < 1) (ban : BanInvariance.TripleBan μ pick η)
    (i j k : Tok) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (A B A' C : ℝ) :
    (let p := BanInvariance.triple i j k A B
     let q := BanInvariance.triple i j k A' (A'+C)
     |pairAtom μ pick p q i j - Sampling.raceTable p q i j| ≤
       18*η + 2*(16*η+2*sqrt (6*η*log (1/η)))) := by
  dsimp only
  let p := BanInvariance.triple i j k A B
  let q := BanInvariance.triple i j k A' (A'+C)
  let ε := 16*η+2*sqrt (6*η*log (1/η))
  have ε0 : 0 ≤ ε := by unfold ε; positivity
  let E := BanInvariance.edge pick i j
  let F := BanInvariance.edge pick i k
  let H := BanInvariance.edge pick j k
  let P := fun r s => BanInvariance.triple i j k r s i
  let Q := fun r c => BanInvariance.triple i j k r (r+c) j
  have em (r : ℝ) : MeasurableSet (E r) := meas _ _
  have fm (r : ℝ) : MeasurableSet (F r) := meas _ _
  have hm (r : ℝ) : MeasurableSet (H r) := meas _ _
  have binaryLaw : BanInvariance.BinaryCalibrated μ pick := fun r vr _ => exactLaw r vr
  have supp : BanInvariance.TripleSupported μ pick := fun r vr _ =>
    BanInvariance.calibrated_support μ r (pick r) (exactLaw r vr)
  have inv (a b c : Tok) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
      Inversions μ (BanInvariance.edge pick a b) ε := by
    intro x y le
    rcases le.lt_or_eq with lt|rfl
    · exact BanInvariance.inversion_uniform_bound μ pick meas binaryLaw supp η ban a b c ab ac bc η0 η1 x y lt
    · rw [sdiff_self,measureReal_empty]
      exact ε0
  have approxL (a b : ℝ) : |μ.real (leftCut E F a b)-P a b| ≤ 2*η := by
    let W := {u | pick (BanInvariance.triple i j k a b) u=i}
    have law := exactLaw _ (BanInvariance.triple_valid i j k a b) i
    change |μ.real (leftCut E F a b)-BanInvariance.triple i j k a b i| ≤ _
    rw [← law]
    exact (PairedEvaluation.difference_abs_le_discordance ((em a).compl.inter (fm b).compl)
      (meas _ _)).trans (by
        change μ.real (PairedEvaluation.disagreement (leftCut E F a b) W) ≤ _
        rw [show PairedEvaluation.disagreement (leftCut E F a b) W = PairedEvaluation.disagreement W (leftCut E F a b) by
          unfold PairedEvaluation.disagreement; rw [union_comm]]
        exact left_disagree μ pick exactLaw i j k ij ik jk η ban a b)
  have approxR (a c : ℝ) : |μ.real (rightCut E H a c)-Q a c| ≤ 2*η := by
    let W := {u | pick (BanInvariance.triple i j k a (a+c)) u=j}
    have law := exactLaw _ (BanInvariance.triple_valid i j k a (a+c)) j
    change |μ.real (rightCut E H a c)-BanInvariance.triple i j k a (a+c) j| ≤ _
    rw [← law]
    exact (PairedEvaluation.difference_abs_le_discordance ((em a).inter (hm c).compl)
      (meas _ _)).trans (by
        change μ.real (PairedEvaluation.disagreement (rightCut E H a c) W) ≤ _
        rw [show PairedEvaluation.disagreement (rightCut E H a c) W = PairedEvaluation.disagreement W (rightCut E H a c) by
          unfold PairedEvaluation.disagreement; rw [union_comm]]
        exact right_disagree μ pick exactLaw i j k ij ik jk η ban a c)
  have error := cell_error μ E F H em fm hm P Q (2*η) ε (3*η)
    (inv i j k ij ik jk) (inv i k j ik ij jk.symm) (inv j k i jk ij.symm ik.symm)
    (calibrated_cycles μ pick exactLaw i j k ij ik jk η ban) approxL approxR
    A B A' C (by positivity) ε0 (by positivity)
  have G := ternary_gumbel_cell i j k ij ik jk A B A' C
  dsimp only at G
  change Sampling.raceTable p q i j = _ at G
  simp only [P,Q,show B-C+C=B by ring,← G] at error
  have traceError : |pairAtom μ pick p q i j - μ.real (comparisonCell E F H A B A' C)| ≤ 4*η := by
    let W := {u | pick p u=i}
    let Z := {u | pick q u=j}
    let L := leftCut E F A B
    let R := rightCut E H A' C
    have inc := measureReal_mono (μ := μ) (xor_inter_subset W Z L R)
    have x := measureReal_union_le (μ := μ) (PairedEvaluation.disagreement W L) (PairedEvaluation.disagreement Z R)
    have y := left_disagree μ pick exactLaw i j k ij ik jk η ban A B
    have z := right_disagree μ pick exactLaw i j k ij ik jk η ban A' C
    have est := PairedEvaluation.difference_abs_le_discordance (μ := μ)
      ((meas p i).inter (meas q j)) (((em A).compl.inter (fm B).compl).inter ((em A').inter (hm C).compl))
    change |pairAtom μ pick p q i j - μ.real (comparisonCell E F H A B A' C)| ≤
      μ.real (PairedEvaluation.disagreement (W ∩ Z) (L ∩ R)) at est
    change μ.real (PairedEvaluation.disagreement W L) ≤ 2*η at y
    change μ.real (PairedEvaluation.disagreement Z R) ≤ 2*η at z
    linarith
  have sum := abs_add_le
    (pairAtom μ pick p q i j - μ.real (comparisonCell E F H A B A' C))
    (μ.real (comparisonCell E F H A B A' C) - Sampling.raceTable p q i j)
  rw [show pairAtom μ pick p q i j - μ.real (comparisonCell E F H A B A' C) +
      (μ.real (comparisonCell E F H A B A' C) - Sampling.raceTable p q i j) =
      pairAtom μ pick p q i j - Sampling.raceTable p q i j by ring] at sum
  change |pairAtom μ pick p q i j - Sampling.raceTable p q i j| ≤ 18*η+2*ε
  linarith

end GumbelComparison

end

end WhichStep.Basic.Stability.Ternary

end

section

/-! ## Exact counterfactual cells on the perturbed binary face -/

namespace WhichStep.Basic.Stability.Jitter

open Probability (IsProbVec)
open MeasureTheory Set
open Probability (totalVariation)

noncomputable section

def balancedRow (s : ℝ) : Row := ![1/2-s,1/2+s,0]

theorem balanced_valid {s : ℝ} (s0 : 0 ≤ s) (s8 : s ≤ 1/8) : IsProbVec (balancedRow s) := by
  constructor
  · intro i
    fin_cases i <;> simp [balancedRow] <;> linarith
  · norm_num [balancedRow,Fin.sum_univ_three]

theorem share_balanced (s : ℝ) : share (balancedRow s) = 1/2+s := by
  unfold share
  simp only [balancedRow, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show 1/2-s+(1/2+s)=1 by ring,div_one]

private theorem binary_right_iff (w c v : ℝ) (w0 : 0 ≤ w)
    (c0 : 1/4 ≤ c) (c1 : c ≤ 3/4) (hv : v ∈ Ico 0 1) :
    binaryPick w c v=1 ↔ v ∈ Ico 0 (c-w) ∪ Ico c (c+w) := by
  classical
  unfold binaryPick
  by_cases h : flipped w c v
  · rw [ite_eq_left h]
    have band := h.2.2
    by_cases old : v<c
    · rw [ite_eq_left old]
      exact iff_of_false (by decide) fun h' => h'.elim (fun e => not_lt_of_ge band.1 e.2)
        (fun e => not_le_of_gt old e.1)
    · rw [ite_eq_right old]
      exact iff_of_true rfl (Or.inr ⟨le_of_not_gt old,band.2⟩)
  · have h' : v ∉ Ico (c-w) (c+w) := fun b => h ⟨c0,c1,b⟩
    rw [ite_eq_right h]
    by_cases old : v<c
    · have low : v<c-w := by
        by_contra hn
        exact h' ⟨le_of_not_gt hn,by linarith⟩
      rw [ite_eq_left old]
      exact iff_of_true rfl (Or.inl ⟨hv.1,low⟩)
    · rw [ite_eq_right old]
      exact iff_of_false (by decide) fun e => e.elim (fun f => old (by linarith [f.2]))
        (fun f => h' ⟨by linarith [f.1],f.2⟩)

private theorem binary_ne_third (w c v : ℝ) : binaryPick w c v ≠ 2 := by
  classical
  unfold binaryPick
  split <;> split <;> decide

private theorem binary_zero_iff (w c v : ℝ) :
    binaryPick w c v=0 ↔ binaryPick w c v≠1 := by
  classical
  unfold binaryPick
  split <;> split <;> decide

theorem balanced_raw_exact {w s : ℝ} (w0 : 0 ≤ w) (w8 : w ≤ 1/8)
    (s0 : 0 ≤ s) (s8 : s ≤ 1/8) : original pairTapeLaw (raw w) (balancedRow s) = balancedRow s := by
  let p := balancedRow s
  let c := 1/2+s
  have vp : IsProbVec p := balanced_valid s0 s8
  have c0 : 1/4 ≤ c := by dsimp [c]; linarith
  have c1 : c ≤ 3/4 := by dsimp [c]; linarith
  have n (z : RankPair) (hz : z.1 ∈ Ico 0 1 ∧ z.2 ∈ Ico 0 1) :
      raw w p z = binaryPick w c z.1 := by
    rw [raw_binary_face w p vp (by simp [p,balancedRow]) z hz.1 hz.2,share_balanced]
  let U := Ico (0:ℝ) (c-w) ∪ Ico c (c+w)
  have mU : MeasurableSet U := measurableSet_Ico.union measurableSet_Ico
  have e1 : {z | raw w p z=1} =ᵐ[pairTapeLaw] Prod.fst ⁻¹' U := by
    filter_upwards [rank_support] with z hz
    change raw w p z=1 ↔ z.1 ∈ U
    rw [n z hz]
    exact binary_right_iff w c z.1 w0 c0 c1 hz.1
  have m1 : pairTapeLaw.real {z | raw w p z=1}=c := by
    rw [measureReal_congr e1]
    have r := (measurePreserving_fst (μ := Sampling.uniformRank) (ν := Sampling.uniformRank)).measureReal_preimage
      mU.nullMeasurableSet
    change pairTapeLaw.real (Prod.fst ⁻¹' U) = Sampling.uniformRank.real U at r
    rw [r]
    have dis : Disjoint (Ico (0:ℝ) (c-w)) (Ico c (c+w)) :=
      disjoint_left.mpr fun v a b => (not_lt_of_ge b.1) (by linarith [a.2])
    unfold U
    rw [measureReal_union dis measurableSet_Ico,rank_length le_rfl (by linarith) (by linarith),
      rank_length (by linarith) (by dsimp [c]; linarith) (by linarith)]
    ring
  funext i
  fin_cases i
  · change pairTapeLaw.real {z | raw w p z=0}=p 0
    have e : {z | raw w p z=0} =ᵐ[pairTapeLaw] ({z | raw w p z=1} : Set RankPair)ᶜ := by
      filter_upwards [rank_support] with z hz
      change raw w p z=0 ↔ raw w p z≠1
      rw [n z hz]
      exact binary_zero_iff _ _ _
    have hm : MeasurableSet {z | raw w p z=1} :=
      measurable_raw w p (measurableSet_singleton (1:Choice.ThreeToken))
    rw [measureReal_congr e,measureReal_compl hm,
      probReal_univ,m1]
    simp [c,p,balancedRow]
    ring
  · exact m1
  · change pairTapeLaw.real {z | raw w p z=2}=p 2
    have e : {z | raw w p z=2} =ᵐ[pairTapeLaw] (∅ : Set RankPair) := by
      filter_upwards [rank_support] with z hz
      rw [n z hz]
      exact iff_of_false (binary_ne_third _ _ _) (notMem_empty z)
    rw [measureReal_congr e,measureReal_empty]
    rfl

theorem calibrated_measurable (w : ℝ) (p : Row) : Measurable (calibrated w p) := by
  classical
  by_cases vp : IsProbVec p
  · have e : calibrated w p = repair pairTapeLaw (raw w) (measurable_raw w) p vp :=
      funext fun _ => dite_eq_left vp
    rw [e]
    exact repair_measurable _ _ _ _ _
  · have e : calibrated w p = fun _ => 0 := funext fun _ => dite_eq_right vp
    rw [e]
    exact measurable_const

theorem balanced_repair_agrees {w s : ℝ} (w0 : 0 ≤ w) (w8 : w ≤ 1/8)
    (s0 : 0 ≤ s) (s8 : s ≤ 1/8) :
    ∀ᵐ z ∂pairTapeLaw.prod Sampling.uniformRank, calibrated w (balancedRow s) z = raw w (balancedRow s) z.1 := by
  have vp := balanced_valid s0 s8
  have eq := repair_change pairTapeLaw (raw w) (measurable_raw w) (balancedRow s) vp
  rw [balanced_raw_exact w0 w8 s0 s8] at eq
  have zero : totalVariation (balancedRow s) (balancedRow s)=0 := by simp [totalVariation]
  rw [zero] at eq
  have null := (measureReal_eq_zero_iff (μ := pairTapeLaw.prod Sampling.uniformRank)).mp eq
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp null] with z hz
  rw [calibrated,dite_eq_left vp]
  exact not_not.mp hz

theorem reverse_cell {w s : ℝ} (s0 : 0 ≤ s) (sw : s ≤ w) (w8 : w ≤ 1/8) :
    Ternary.pairAtom (pairTapeLaw.prod Sampling.uniformRank) (calibrated w) (balancedRow 0) (balancedRow s) 1 0 = s := by
  have w0 := s0.trans sw
  have s8 := sw.trans w8
  have h0 := balanced_repair_agrees w0 w8 (show 0 ≤ (0:ℝ) by rfl) (by norm_num)
  have hs := balanced_repair_agrees w0 w8 s0 s8
  let U := Ico (1/2:ℝ) (1/2+s)
  have e : {z : RankPair × ℝ | calibrated w (balancedRow 0) z=1 ∧ calibrated w (balancedRow s) z=0}
      =ᵐ[pairTapeLaw.prod Sampling.uniformRank] Prod.fst ⁻¹' (Prod.fst ⁻¹' U) := by
    have r := (measurePreserving_fst (μ := pairTapeLaw) (ν := Sampling.uniformRank)).quasiMeasurePreserving.ae rank_support
    filter_upwards [h0,hs,r] with z p q h
    change (calibrated w (balancedRow 0) z = 1 ∧ calibrated w (balancedRow s) z=0) ↔ z.1.1 ∈ U
    rw [p,q,raw_binary_face w _ (balanced_valid (by norm_num) (by norm_num))
      (by simp [balancedRow]) z.1 h.1 h.2,
      raw_binary_face w _ (balanced_valid s0 s8) (by simp [balancedRow]) z.1 h.1 h.2,
      share_balanced,share_balanced,add_zero,binary_zero_iff]
    simp only [ne_eq,binary_right_iff w (1/2) _ w0 (by norm_num) (by norm_num) h.1,
      binary_right_iff w (1/2+s) _ w0 (by linarith) (by linarith) h.1]
    have v0 := h.1.1
    simp only [mem_union,mem_Ico,U]
    constructor <;> grind
  unfold Ternary.pairAtom
  rw [measureReal_congr e]
  have mU : MeasurableSet U := measurableSet_Ico
  rw [(measurePreserving_fst (μ := pairTapeLaw) (ν := Sampling.uniformRank)).measureReal_preimage
      (measurable_fst mU).nullMeasurableSet]
  change (Sampling.uniformRank.prod Sampling.uniformRank).real (Prod.fst ⁻¹' U) = _
  rw [(measurePreserving_fst (μ := Sampling.uniformRank) (ν := Sampling.uniformRank)).measureReal_preimage
    mU.nullMeasurableSet,rank_length (by norm_num) (by linarith) (by linarith)]
  ring

end

end WhichStep.Basic.Stability.Jitter

end

section

/-! ## Total variation from approximate single-token removal on three tokens -/

namespace WhichStep.Basic.Stability.Ternary

open MeasureTheory
open Probability (IsProbVec totalVariation)
open Sampling (MeasurableFibres raceTable sharedNoiseTable)
open BanInvariance (Exact restrictLaw)

universe u

/-- An exact three-token sampler that changes its retained answer with probability
at most η upon deleting one token gives a two-call law close to shared Gumbel-max.
The bound includes laws on the boundary of the simplex. -/
def NearRemoval : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (pick : (Fin 3 → ℝ) → Ω → Fin 3), (∀ r, MeasurableFibres (pick r)) → Exact μ pick →
    ∀ η : ℝ, 0 < η → η ≤ 1 →
    (∀ r, IsProbVec r → ∀ M : Finset (Fin 3), M.card = 2 → 0 < ∑ a ∈ M, r a →
      μ.real {u | pick r u ∈ M ∧ pick (restrictLaw r M) u ≠ pick r u} ≤ η) →
    ∀ p q, IsProbVec p → IsProbVec q →
      totalVariation (fun z : Fin 3 × Fin 3 => sharedNoiseTable μ (pick p) (pick q) z.1 z.2)
        (fun z => raceTable p q z.1 z.2) ≤ 154 * η + 16 * Real.sqrt (6 * η * Real.log (1 / η))

end WhichStep.Basic.Stability.Ternary

end

section

/-! ## From full support to zero-mass alternatives in three-token stability

Add a total mass t only on missing alternatives. Conditioning the new
row on the old support returns the original row exactly. A two-token
mask therefore controls the change without a continuity assumption on
the sampler as a function of its input distribution.
-/

namespace WhichStep.Basic.Stability.Ternary

open Probability (IsProbVec)
open MeasureTheory ProbabilityTheory Set Real

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem zero_outside_support (p : V → ℝ) (vp : IsProbVec p) (a : V)
    (out : a ∉ BanInvariance.positiveSupport p) : p a = 0 :=
  le_antisymm (le_of_not_gt (fun h => out ((BanInvariance.mem_positiveSupport p a).2 h))) (vp.1 a)

omit [DecidableEq V] in
theorem sum_support (p : V → ℝ) (vp : IsProbVec p) : ∑ a ∈ BanInvariance.positiveSupport p, p a = 1 := by
  classical
  rw [← vp.2, BanInvariance.positiveSupport,
    Probability.positiveSupport, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : 0 < p a
  · simp [h]
  · rw [ite_eq_right h, le_antisymm (le_of_not_gt h) (vp.1 a)]

/-- Every row supported on S has a full-S extension. For a row
already supported throughout S, the extension can be the row itself. -/
theorem exists_lift (p : V → ℝ) (vp : IsProbVec p) (S : Finset V)
    (sub : BanInvariance.positiveSupport p ⊆ S) (t : ℝ) (t0 : 0 < t) (t1 : t < 1) :
    ∃ r, IsProbVec r ∧ BanInvariance.positiveSupport r = S ∧
      (r = p ∨ (BanInvariance.restrictLaw r (BanInvariance.positiveSupport p) = p ∧ ∑ a ∈ BanInvariance.positiveSupport p, r a = 1-t)) := by
  let A := BanInvariance.positiveSupport p
  let M := S \ A
  by_cases full : A = S
  · exact ⟨p,vp,full,Or.inl rfl⟩
  have Mpos : 0 < (M.card : ℝ) := by
    have m : M.Nonempty := Finset.sdiff_nonempty.mpr (fun sup => full (Finset.Subset.antisymm sub sup))
    exact_mod_cast m.card_pos
  let r (a : V) : ℝ := (1-t)*p a+(if a ∈ M then t/(M.card : ℝ) else 0)
  have nonneg (a : V) : 0 ≤ r a := by
    unfold r
    apply add_nonneg (mul_nonneg (sub_nonneg.mpr t1.le) (vp.1 a))
    split <;> positivity
  have sum : ∑ a, r a = 1 := by
    simp only [r,Finset.sum_add_distrib,← Finset.mul_sum,vp.2,mul_one,
      Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
    field_simp [Mpos.ne']
    ring
  have sup : BanInvariance.positiveSupport r = S := by
    ext a
    rw [BanInvariance.mem_positiveSupport]
    constructor
    · intro pos
      by_contra out
      have aA : a ∉ A := fun h => out (sub h)
      have aM : a ∉ M := fun h => out (Finset.mem_sdiff.mp h).1
      have zero := zero_outside_support p vp a aA
      simp [r,zero,aM] at pos
    · intro ha
      by_cases aA : a ∈ A
      · have pos := (BanInvariance.mem_positiveSupport p a).1 aA
        have aM : a ∉ M := fun h => (Finset.mem_sdiff.mp h).2 aA
        simp only [r,aM,ite_false,add_zero]
        positivity
      · have aM : a ∈ M := Finset.mem_sdiff.mpr ⟨ha,aA⟩
        have zero := zero_outside_support p vp a aA
        simp only [r,zero,mul_zero,aM,ite_true,zero_add]
        exact div_pos t0 Mpos
  have r_on (a : V) (ha : a ∈ A) : r a = (1-t)*p a := by
    have aM : a ∉ M := fun h => (Finset.mem_sdiff.mp h).2 ha
    simp [r,aM]
  have mass : ∑ a ∈ A, r a = 1-t := by
    rw [Finset.sum_congr rfl r_on,← Finset.mul_sum,sum_support p vp,mul_one]
  refine ⟨r,⟨nonneg,sum⟩,sup,Or.inr ⟨?_,mass⟩⟩
  funext a
  by_cases ha : a ∈ A
  · change BanInvariance.restrictLaw r A a = p a
    rw [BanInvariance.restrictLaw, Probability.restrictLaw,ite_eq_left ha,mass,r_on a ha]
    exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr (ne_of_gt t1))
  · rw [BanInvariance.restrictLaw, Probability.restrictLaw,ite_eq_right ha,zero_outside_support p vp a ha]

variable {Ω : Type*} [MeasurableSpace Ω]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (pick : (V → ℝ) → Ω → V) (meas : ∀ p, ∀ a, MeasurableSet {w | pick p w=a})
variable (law : BanInvariance.Exact μ pick)

omit [DecidableEq V] in
include meas law in
theorem outside_mass (p : V → ℝ) (vp : IsProbVec p) (A : Finset V) :
    μ.real {w | pick p w ∉ A} = 1 - ∑ a ∈ A, p a := by
  let E (a : A) : Set Ω := {w | pick p w=a}
  have e : {w | pick p w ∈ A} = ⋃ a, E a := by
    ext w
    simp only [mem_ofPred_eq,mem_iUnion,E]
    exact ⟨fun h => ⟨⟨pick p w,h⟩,rfl⟩,fun ⟨a,h⟩ => h.symm ▸ a.2⟩
  have m : MeasurableSet {w | pick p w ∈ A} := e ▸ MeasurableSet.iUnion (fun a => meas p a)
  have dis : Pairwise (fun a b : A => Disjoint (E a) (E b)) := fun a b ne =>
    Set.disjoint_left.mpr fun _ ha hb => ne (Subtype.ext (ha.symm.trans hb))
  change μ.real {w | pick p w ∈ A}ᶜ = _
  rw [measureReal_compl m,probReal_univ,e,measureReal_iUnion_fintype dis (fun a => meas p a)]
  simp only [E,Sampling.IsCalibrated.apply (law p vp),Finset.sum_coe_sort A p]

include meas law in
/-- The extension changes a calibrated sample with probability at most
the mass of the added support plus a single permitted ban violation. -/
theorem lift_change_bound (p r : V → ℝ) (vp : IsProbVec p) (vr : IsProbVec r) (S : Finset V)
    (card : S.card = 3) (sub : BanInvariance.positiveSupport p ⊆ S) (sr : BanInvariance.positiveSupport r = S)
    (t η : ℝ) (t0 : 0 < t) (η0 : 0 ≤ η)
    (lift : r = p ∨ (BanInvariance.restrictLaw r (BanInvariance.positiveSupport p) = p ∧ ∑ a ∈ BanInvariance.positiveSupport p, r a = 1-t))
    (ban : BanInvariance.ApproxBanAt μ pick r η) :
    μ.real {w | pick r w ≠ pick p w} ≤ η+t := by
  rcases lift with same|⟨restriction,mass⟩
  · subst r
    simp
    linarith
  let A := BanInvariance.positiveSupport p
  have small : A.card ≤ 3 := (Finset.card_le_card sub).trans_eq card
  by_cases ac : A.card = 2
  · have pos : 0 < ∑ a ∈ A, r a := by
      have ex : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a,ha⟩ := ex
      have ar := (BanInvariance.mem_positiveSupport r a).1 (sr.symm ▸ sub ha)
      exact ar.trans_le (Finset.single_le_sum (fun j _ => vr.1 j) ha)
    have incl :
        {w | pick r w ≠ pick p w} ⊆ BanInvariance.pairViolation pick r A ∪ {w | pick r w ∉ A} := by
      intro w mismatch
      by_cases keep : pick r w ∈ A
      · exact Or.inl ⟨keep,by rwa [restriction,ne_comm]⟩
      · exact Or.inr keep
    calc
      _ ≤ μ.real (BanInvariance.pairViolation pick r A ∪ {w | pick r w ∉ A}) := measureReal_mono incl
      _ ≤ μ.real (BanInvariance.pairViolation pick r A)+μ.real {w | pick r w ∉ A} := measureReal_union_le _ _
      _ ≤ _ := by
        rw [outside_mass μ pick meas law r vr A,mass]
        linarith [ban A ac pos]
  · have strict : A.card ≠ 3 := by
      intro same
      have e : A = S := Finset.eq_of_subset_of_card_le sub (by omega)
      have sum : ∑ a ∈ A, r a = 1 := by rw [e,← sr,sum_support r vr]
      linarith
    have one : A.card ≤ 1 := by omega
    have inc : {w | pick r w ≠ pick p w} ≤ᵐ[μ] {w | pick r w ∉ A} := by
      filter_upwards [BanInvariance.calibrated_support μ p (pick p) (law p vp)] with w h
      intro diff hold
      exact diff (Finset.card_le_one.mp one _ hold _ ((BanInvariance.mem_positiveSupport p _).2 h))
    have le := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae inc)
    change μ.real {w | pick r w ≠ pick p w} ≤ μ.real {w | pick r w ∉ A} at le
    rw [outside_mass μ pick meas law r vr A,mass] at le
    linarith

section Gumbel

variable {n : ℕ}
local notation "Tok" => Fin (n+1)

private theorem exact_mask (p : Tok → ℝ) (vp : IsProbVec p) (S : Finset Tok)
    (qv : IsProbVec (BanInvariance.restrictLaw p S)) (pos : 0 < ∑ a ∈ S, p a) :
    ∀ᵐ w ∂Sampling.clocks (Tok), Sampling.draw p w ∈ S → Sampling.draw (BanInvariance.restrictLaw p S) w = Sampling.draw p w := by
  let q := BanInvariance.restrictLaw p S
  filter_upwards [BanInvariance.gumbel_weak p vp,BanInvariance.gumbel_weak q qv] with w old new
  intro keep
  let a := Sampling.draw p w
  have ha := (old a).1 rfl
  apply (new a).2
  have ea : q a = p a / ∑ b ∈ S, p b := by
    change BanInvariance.restrictLaw p S a = _
    rw [BanInvariance.restrictLaw, Probability.restrictLaw,ite_eq_left keep]
  refine ⟨show 0 < q a from ea ▸ div_pos ha.1 pos, fun j hj => ?_⟩
  change 0 < q j at hj
  have jS : j ∈ S := by
    by_contra out
    change 0 < BanInvariance.restrictLaw p S j at hj
    rw [BanInvariance.restrictLaw, Probability.restrictLaw,ite_eq_right out] at hj
    exact hj.false
  have ej : q j = p j / ∑ b ∈ S, p b := by
    change BanInvariance.restrictLaw p S j = _
    rw [BanInvariance.restrictLaw, Probability.restrictLaw,ite_eq_left jS]
  have jp : 0 < p j := by rwa [ej,div_pos_iff_of_pos_right pos] at hj
  show log (q j) + BanInvariance.utility w j ≤ log (q a) + BanInvariance.utility w a
  rw [ea,ej,log_div ha.1.ne' pos.ne',log_div jp.ne' pos.ne']
  linarith [ha.2 j jp]

theorem gumbel_lift_change_bound (p r : Tok → ℝ) (vp : IsProbVec p) (vr : IsProbVec r)
    (t : ℝ) (t0 : 0 ≤ t) (t1 : t < 1)
    (lift : r = p ∨ (BanInvariance.restrictLaw r (BanInvariance.positiveSupport p) = p ∧ ∑ a ∈ BanInvariance.positiveSupport p, r a = 1-t)) :
    (Sampling.clocks (Tok)).real {w | Sampling.draw r w ≠ Sampling.draw p w} ≤ t := by
  rcases lift with same|⟨restriction,mass⟩
  · subst r
    simp [t0]
  let A := BanInvariance.positiveSupport p
  have pos : 0 < ∑ a ∈ A, r a := mass ▸ sub_pos.mpr t1
  have vq : IsProbVec (BanInvariance.restrictLaw r A) := restriction.symm ▸ vp
  have no := exact_mask r vr A vq pos
  rw [restriction] at no
  have inc : {w | Sampling.draw r w ≠ Sampling.draw p w} ≤ᵐ[Sampling.clocks (Tok)] {w | Sampling.draw r w ∉ A} := by
    filter_upwards [no] with w h
    exact fun diff keep => diff ((h keep).symm)
  have estimate := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae inc)
  change (Sampling.clocks (Tok)).real {w | Sampling.draw r w ≠ Sampling.draw p w} ≤ (Sampling.clocks (Tok)).real {w | Sampling.draw r w ∉ A} at estimate
  have law : BanInvariance.Exact (Sampling.clocks (Tok)) Sampling.draw := fun q v a => Sampling.draw_law q ⟨v.1, v.2⟩ a
  rw [outside_mass (Sampling.clocks (Tok)) Sampling.draw (fun q a => Sampling.draw_measurable q (measurableSet_singleton a))
    law r vr A,mass] at estimate
  linarith

end Gumbel

end

end WhichStep.Basic.Stability.Ternary

end

section

/-! ## Three-token stability at the simplex boundary

Regularizing the endpoint rows uses only the pair-mask bound. It does
not require the sampler to be continuous in its probability argument.
-/

namespace WhichStep.Basic.Stability.Ternary

open Probability (IsProbVec)
open MeasureTheory ProbabilityTheory Set Real
open Probability (IsCoupling)

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
local notation "Tok" => Fin (n+1)

theorem pairAtom_coupling (μ : Measure Ω) [IsProbabilityMeasure μ]
    (pick : (Tok → ℝ) → Ω → Tok) (meas : ∀ p, ∀ a, MeasurableSet {w | pick p w=a})
    (law : BanInvariance.Exact μ pick) (p q : Tok → ℝ) (vp : IsProbVec p) (vq : IsProbVec q) :
    IsCoupling p q (pairAtom μ pick p q) :=
  Sampling.IsCalibrated.isCoupling (law p vp) (law q vq) (meas p) (meas q)

theorem pairAtom_change (μ : Measure Ω) [IsProbabilityMeasure μ]
    (pick : (Tok → ℝ) → Ω → Tok) (meas : ∀ p, ∀ a, MeasurableSet {w | pick p w=a})
    (p q p' q' : Tok → ℝ) (a b : Tok) :
    |pairAtom μ pick p q a b - pairAtom μ pick p' q' a b| ≤
      μ.real {w | pick p' w ≠ pick p w} + μ.real {w | pick q' w ≠ pick q w} := by
  let A := {w | pick p w=a ∧ pick q w=b}
  let B := {w | pick p' w=a ∧ pick q' w=b}
  let dp := {w | pick p' w ≠ pick p w}
  let dq := {w | pick q' w ≠ pick q w}
  have inc : PairedEvaluation.disagreement A B ⊆ dp ∪ dq := by
    intro w diff
    by_contra outside
    have hp : pick p' w = pick p w := by by_contra h; exact outside (Or.inl h)
    have hq : pick q' w = pick q w := by by_contra h; exact outside (Or.inr h)
    have eq : w ∈ A ↔ w ∈ B := by simp only [A,B,mem_ofPred_eq,hp,hq]
    rcases diff with ⟨h,h'⟩|⟨h,h'⟩
    · exact h' (eq.mp h)
    · exact h' (eq.mpr h)
  exact (PairedEvaluation.difference_abs_le_discordance ((meas p a).inter (meas q b))
    ((meas p' a).inter (meas q' b))).trans
    ((measureReal_mono inc).trans (measureReal_union_le _ _))

theorem raceTable_eq_pairAtom (p q : Tok → ℝ) (vp : IsProbVec p) (vq : IsProbVec q) :
    Sampling.raceTable p q = pairAtom (Sampling.clocks (Tok)) Sampling.draw p q :=
  (Gumbel.draw_table p q vp vq).symm

theorem entries_zero {p q : Tok → ℝ} {J : Tok → Tok → ℝ} (couple : IsCoupling p q J)
    (a b : Tok) (z : p a = 0 ∨ q b = 0) : J a b = 0 :=
  boundary_cell couple a b z

private theorem remaining (S : Finset Tok) (card : S.card = 3)
    (i j : Tok) (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) :
    ∃ k, i ≠ k ∧ j ≠ k ∧ S = {i,j,k} := by
  have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨ne.symm,hj⟩
  have size : ((S.erase i).erase j).card = 1 := by
    rw [Finset.card_erase_of_mem hj',Finset.card_erase_of_mem hi,card]
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (by rw [size]; decide : 0 < ((S.erase i).erase j).card)
  have jk := (Finset.mem_erase.mp hk).1.symm
  have ik := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm
  refine ⟨k,ik,jk,?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact hi
    · exact hj
    · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)
  · rw [card,Finset.card_insert_of_notMem (by simp [ne,ik]),Finset.card_pair jk]

private theorem positive_representation (p : Tok → ℝ) (vp : IsProbVec p)
    (i j k : Tok) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (support : BanInvariance.positiveSupport p = {i,j,k}) :
    p = BanInvariance.triple i j k (log (p j)-log (p i)) (log (p k)-log (p i)) := by
  have eq : Choice.maskedSoftmax {i,j,k} (fun a => log (p a)) = p := by
    have calc_exp : ∀ a ∈ ({i,j,k} : Finset Tok), exp (log (p a)) = p a :=
      fun a ha => exp_log ((BanInvariance.mem_positiveSupport p a).mp (support.symm ▸ ha))
    have denom : ∑ a ∈ ({i,j,k} : Finset Tok), exp (log (p a)) = 1 := by
      rw [Finset.sum_congr rfl calc_exp,← support,sum_support p vp]
    funext a
    by_cases ha : a ∈ ({i,j,k} : Finset Tok)
    · rw [Choice.maskedSoftmax,ite_eq_left ha,denom,div_one,calc_exp a ha]
    · have out : a ∉ BanInvariance.positiveSupport p := by rwa [support]
      rw [Choice.maskedSoftmax,ite_eq_right ha,zero_outside_support p vp a out]
  exact eq.symm.trans (maskedSoftmax_three_eq_triple i j k ij ik jk (fun a => log (p a)))

/-- Positive-η stability for every off-diagonal entry, including
boundary rows, with the 20η anchored-error constant. -/
theorem boundary_cell_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (pick : (Tok → ℝ) → Ω → Tok) (meas : ∀ p, ∀ a, MeasurableSet {w | pick p w=a})
    (law : BanInvariance.Exact μ pick) (η : ℝ) (η0 : 0 < η) (η1 : η < 1) (ban : BanInvariance.TripleBan μ pick η)
    (S : Finset Tok) (card : S.card = 3) (p q : Tok → ℝ) (vp : IsProbVec p) (vq : IsProbVec q)
    (sP : BanInvariance.positiveSupport p ⊆ S) (sQ : BanInvariance.positiveSupport q ⊆ S) (i j : Tok) (ij : i ≠ j) :
    |pairAtom μ pick p q i j - Sampling.raceTable p q i j| ≤
      20*η+2*(16*η+2*sqrt (6*η*log (1/η))) := by
  let ε := 16*η+2*sqrt (6*η*log (1/η))
  have pos : 0 ≤ 20*η+2*ε := by unfold ε; positivity
  by_cases si : i ∈ S
  · by_cases sj : j ∈ S
    · obtain ⟨k,ik,jk,setEq⟩ := remaining S card i j si sj ij
      have result (t : ℝ) (t0 : 0 < t) (t1 : t < 1) :
          |pairAtom μ pick p q i j - Sampling.raceTable p q i j| ≤ 20*η+2*ε+4*t := by
        obtain ⟨p',vp',sp,liftP⟩ := exists_lift p vp S sP t t0 t1
        obtain ⟨q',vq',sq,liftQ⟩ := exists_lift q vq S sQ t t0 t1
        have bp : BanInvariance.ApproxBanAt μ pick p' η := ban p' vp' ((congrArg Finset.card sp).trans card)
        have bq : BanInvariance.ApproxBanAt μ pick q' η := ban q' vq' ((congrArg Finset.card sq).trans card)
        have cp := lift_change_bound μ pick meas law p p' vp vp' S card sP sp t η t0 η0.le liftP bp
        have cq := lift_change_bound μ pick meas law q q' vq vq' S card sQ sq t η t0 η0.le liftQ bq
        have c1 := pairAtom_change μ pick meas p q p' q' i j
        have oldMove : |pairAtom μ pick p q i j - pairAtom μ pick p' q' i j| ≤ 2*η+2*t := by
          linarith
        have gp := gumbel_lift_change_bound p p' vp vp' t t0.le t1 liftP
        have gq := gumbel_lift_change_bound q q' vq vq' t t0.le t1 liftQ
        have g1 := pairAtom_change (Sampling.clocks (Tok)) Sampling.draw
          (fun r a => Sampling.draw_measurable r (measurableSet_singleton a)) p q p' q' i j
        have newMove : |Sampling.raceTable p' q' i j - Sampling.raceTable p q i j| ≤ 2*t := by
          rw [abs_sub_comm,raceTable_eq_pairAtom p q vp vq,raceTable_eq_pairAtom p' q' vp' vq']
          linarith
        let A := log (p' j)-log (p' i)
        let B := log (p' k)-log (p' i)
        let A' := log (q' j)-log (q' i)
        let C := log (q' k)-log (q' j)
        have pExact : p' = BanInvariance.triple i j k A B :=
          positive_representation p' vp' i j k ij ik jk (sp.trans setEq)
        have qExact : q' = BanInvariance.triple i j k A' (A'+C) := by
          have e := positive_representation q' vq' i j k ij ik jk (sq.trans setEq)
          convert e using 2
          unfold A' C
          ring
        have inner : |pairAtom μ pick p' q' i j - Sampling.raceTable p' q' i j| ≤ 18*η+2*ε := by
          rw [pExact,qExact]
          exact interior_cell_bound μ pick meas law η η0 η1 ban i j k ij ik jk A B A' C
        let a := pairAtom μ pick p q i j - pairAtom μ pick p' q' i j
        let b := pairAtom μ pick p' q' i j - Sampling.raceTable p' q' i j
        let c := Sampling.raceTable p' q' i j - Sampling.raceTable p q i j
        have eq : pairAtom μ pick p q i j - Sampling.raceTable p q i j = a+b+c := by unfold a b c; ring
        rw [eq]
        have outer := abs_add_le (a+b) c
        have mid := abs_add_le a b
        change |a| ≤ _ at oldMove
        change |b| ≤ _ at inner
        change |c| ≤ _ at newMove
        linarith
      change |pairAtom μ pick p q i j - Sampling.raceTable p q i j| ≤ 20*η+2*ε
      by_contra! bad
      let t := min (1/2 : ℝ) ((|pairAtom μ pick p q i j-Sampling.raceTable p q i j|-(20*η+2*ε))/8)
      have t0 : 0 < t := lt_min (by norm_num) (by linarith)
      have t1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have small : t ≤ (|pairAtom μ pick p q i j-Sampling.raceTable p q i j|-(20*η+2*ε))/8 := min_le_right _ _
      linarith [result t t0 t1]
    · have z := zero_outside_support q vq j (fun h => sj (sQ h))
      rw [entries_zero (pairAtom_coupling μ pick meas law p q vp vq) i j (Or.inr z),
        entries_zero (Sampling.raceTable_coupling p q ⟨vp.1, vp.2⟩ ⟨vq.1, vq.2⟩) i j (Or.inr z),sub_self,abs_zero]
      exact pos
  · have z := zero_outside_support p vp i (fun h => si (sP h))
    rw [entries_zero (pairAtom_coupling μ pick meas law p q vp vq) i j (Or.inl z),
      entries_zero (Sampling.raceTable_coupling p q ⟨vp.1, vp.2⟩ ⟨vq.1, vq.2⟩) i j (Or.inl z),sub_self,abs_zero]
    exact pos

end

end WhichStep.Basic.Stability.Ternary

end

section

/-! ## Approximate removal on three tokens

Order the tokens by q / (p + q). A switch down this order costs two
removal errors and one binary inversion. This improves the entrywise
estimate on three cells. The fixed marginals then bound the variation
in each row, using a different bound for each row.
-/

namespace WhichStep.Basic.Stability.Ternary

open MeasureTheory Real Set
open Probability (IsCoupling IsProbVec totalVariation totalVariation_le_one)
open Sampling (MeasurableFibres raceTable raceTable_coupling)
open BanInvariance

private theorem sorted_tokens (r : Fin 3 → ℝ) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ r i ≤ r j ∧ r j ≤ r k := by
  have insert (a b : Fin 3) (ab : a ≠ b) (a2 : a ≠ 2) (b2 : b ≠ 2) (h : r a ≤ r b) :
      ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ r i ≤ r j ∧ r j ≤ r k := by
    rcases le_total (r b) (r 2) with lt | gt
    · exact ⟨a,b,2,ab,a2,b2,h,lt⟩
    rcases le_total (r a) (r 2) with lt | gt'
    · exact ⟨a,2,b,a2,ab,b2.symm,lt,gt⟩
    exact ⟨2,a,b,a2.symm,b2.symm,ab,gt',h⟩
  rcases le_total (r 0) (r 1) with h | h
  · exact insert 0 1 (by decide) (by decide) (by decide) h
  · exact insert 1 0 (by decide) (by decide) (by decide) h

private theorem row_variation {x y z c : ℝ} (zero : x + (y + z) = 0)
    (hx : |x| ≤ c) (hy : |y| ≤ c) (hz : |z| ≤ c) :
    |x| + (|y| + |z|) ≤ 2 * c := by
  rw [abs_le] at hx hy hz
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

/-- For ternary couplings with matching marginals, an error of at most B below the
diagonal and C above it, where 2B ≤ C, costs at most 2C + 3B in total variation. -/
theorem ordered_ternary_variation {p q : Fin 3 → ℝ} {J K : Fin 3 → Fin 3 → ℝ}
    (cj : IsCoupling p q J) (ck : IsCoupling p q K)
    {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {B C : ℝ} (bc : 2 * B ≤ C)
    (hji : |J j i - K j i| ≤ B) (hki : |J k i - K k i| ≤ B) (hkj : |J k j - K k j| ≤ B)
    (hij : |J i j - K i j| ≤ C) (hik : |J i k - K i k| ≤ C) (hjk : |J j k - K j k| ≤ C) :
    totalVariation (fun z : Fin 3 × Fin 3 => J z.1 z.2) (fun z => K z.1 z.2) ≤
      2 * C + 3 * B := by
  have all : (Finset.univ : Finset (Fin 3)) = {i,j,k} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [ij,ik,jk]
  have expand (f : Fin 3 → ℝ) : ∑ a, f a = f i + (f j + f k) := by
    rw [all, Finset.sum_insert (by simp [ij,ik]), Finset.sum_insert (by simp [jk]),
      Finset.sum_singleton]
  let D a b := J a b - K a b
  have row (a : Fin 3) : D a i + (D a j + D a k) = 0 := by
    rw [← expand (D a)]
    simp only [D, Finset.sum_sub_distrib, cj.row, ck.row, sub_self]
  have col : D i i + (D j i + D k i) = 0 := by
    rw [← expand (fun a => D a i)]
    simp only [D, Finset.sum_sub_distrib, cj.col, ck.col, sub_self]
  have bii : |D i i| ≤ C := by
    rw [show D i i = -(D j i + D k i) by linarith only [col], abs_neg]
    exact (abs_add_le _ _).trans ((add_le_add hji hki).trans (by linarith only [bc]))
  have bjj : |D j j| ≤ B + C := by
    rw [show D j j = -(D j i + D j k) by linarith only [row j], abs_neg]
    exact (abs_add_le _ _).trans (add_le_add hji hjk)
  have bkk : |D k k| ≤ 2 * B := by
    rw [show D k k = -(D k i + D k j) by linarith only [row k], abs_neg, two_mul]
    exact (abs_add_le _ _).trans (add_le_add hki hkj)
  have hb := (abs_nonneg _).trans hji
  have first := row_variation (row i) bii hij hik
  have second := row_variation (row j) (hji.trans (by linarith only [bc,hb] : B ≤ B+C))
    bjj (hjk.trans (by linarith only [hb]))
  have third := row_variation (row k) (hki.trans (by linarith only [hb] : B ≤ 2*B))
    (hkj.trans (by linarith only [hb])) bkk
  unfold totalVariation
  rw [Fintype.sum_prod_type]
  change (∑ a, ∑ b, |D a b|) / 2 ≤ _
  simp only [expand]
  linarith only [first,second,third]

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem descending_switch (μ : Measure Ω) [IsProbabilityMeasure μ]
    (pick : (Fin 3 → ℝ) → Ω → Fin 3) (meas : ∀ r, MeasurableFibres (pick r))
    (law : Exact μ pick) (η : ℝ) (η0 : 0 < η) (η1 : η < 1)
    (bans : ∀ r, IsProbVec r → ApproxBanAt μ pick r η)
    (p q : Fin 3 → ℝ) (vp : IsProbVec p) (vq : IsProbVec q)
    (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (order : q j / (p j + q j) ≤ q i / (p i + q i)) :
    |pairAtom (n := 2) μ pick p q i j - raceTable p q i j| ≤
      18 * η + 2 * sqrt (6 * η * log (1 / η)) := by
  have cj := pairAtom_coupling (n := 2) μ pick meas law p q vp vq
  have ck := raceTable_coupling p q vp vq
  by_cases pos : 0 < q j * p i
  · have qj := pos_of_mul_pos_left pos (vp.1 i)
    have pi := pos_of_mul_pos_right pos (vq.1 j)
    have odds : q j * p i ≤ q i * p j := by
      have cmp := (div_le_div_iff₀ (add_pos_of_nonneg_of_pos (vp.1 j) qj)
        (add_pos_of_pos_of_nonneg pi (vq.1 i))).mp order
      nlinarith only [cmp]
    have qi := pos_of_mul_pos_left (pos.trans_le odds) (vp.1 j)
    have pj := pos_of_mul_pos_right (pos.trans_le odds) (vq.1 i)
    have zero : raceTable p q i j = 0 := by
      apply le_antisymm _ (ck.nonneg i j)
      apply le_of_not_gt
      intro hp
      have eq := (Gumbel.cell_pos_iff p q vp vq i j).mp hp
      exact (not_lt_of_ge odds) (eq.2.2.resolve_left ij)
    rw [zero, sub_zero, abs_of_nonneg (cj.nonneg i j)]
    let α := log (q j / q i)
    let β := log (p j / p i)
    have cmp : α ≤ β := log_le_log (by positivity)
      ((div_le_div_iff₀ qi pi).mpr (by nlinarith only [odds]))
    have ep : restrictLaw p {i,j} = binary i j β :=
      binary_restriction ij pi (by unfold β; rw [exp_log (by positivity),div_mul_cancel₀ _ pi.ne'])
    have eq : restrictLaw q {i,j} = binary i j α :=
      binary_restriction ij qi (by unfold α; rw [exp_log (by positivity),div_mul_cancel₀ _ qi.ne'])
    have inc : {u | pick p u = i ∧ pick q u = j} ⊆
        (pairViolation pick p {i,j} ∪ pairViolation pick q {i,j}) ∪
        (edge pick i j α \ edge pick i j β) := by
      rintro u ⟨a,b⟩
      by_cases x : pick (restrictLaw p {i,j}) u = pick p u
      · by_cases y : pick (restrictLaw q {i,j}) u = pick q u
        · rw [ep, a] at x
          rw [eq, b] at y
          exact Or.inr ⟨y,fun h => ij (x.symm.trans h)⟩
        · exact Or.inl (Or.inr ⟨by simp [b],y⟩)
      · exact Or.inl (Or.inl ⟨by simp [a],x⟩)
    have bp := bans p vp {i,j} (Finset.card_pair ij)
      (by rw [Finset.sum_insert (by simp [ij]),Finset.sum_singleton]; positivity)
    have bq := bans q vq {i,j} (Finset.card_pair ij)
      (by rw [Finset.sum_insert (by simp [ij]),Finset.sum_singleton]; positivity)
    have inv : μ.real (edge pick i j α \ edge pick i j β) ≤
        16 * η + 2 * sqrt (6 * η * log (1 / η)) := by
      rcases cmp.lt_or_eq with lt | same
      · exact inversion_uniform_bound μ pick meas (fun r vr _ => law r vr)
          (fun r vr _ => calibrated_support μ r (pick r) (law r vr)) η
          (fun r vr _ => bans r vr) i j k ij ik jk η0 η1 α β lt
      · rw [same,sdiff_self,measureReal_empty]
        positivity
    apply (measureReal_mono inc).trans
    apply (measureReal_union_le _ _).trans
    apply (add_le_add ((measureReal_union_le _ _).trans (add_le_add bp bq)) inv).trans
    linarith
  · have z : p i = 0 ∨ q j = 0 := (mul_eq_zero.mp
      (le_antisymm (not_lt.mp pos) (mul_nonneg (vq.1 j) (vp.1 i)))).symm
    rw [entries_zero (n := 2) cj i j z, entries_zero (n := 2) ck i j z, sub_zero, abs_zero]
    positivity

/-- The three-token total variation estimate for exact sampling with approximate removal. -/
theorem nearRemoval : NearRemoval := by
  intro Ω _ μ _ pick meas law η η0 _ bans p q vp vq
  by_cases small : η < 1 / 2
  · have η1 : η < 1 := by linarith
    obtain ⟨i,j,k,ij,ik,jk,l,h⟩ := sorted_tokens (fun a => q a / (p a + q a))
    have back := descending_switch μ pick meas law η η0 η1 bans p q vp vq
    have off := boundary_cell_bound (n := 2) μ pick meas law η η0 η1
      (fun r vr _ => bans r vr) Finset.univ (by decide) p q vp vq
      (Finset.subset_univ _) (Finset.subset_univ _)
    have total := ordered_ternary_variation
      (pairAtom_coupling (n := 2) μ pick meas law p q vp vq) (raceTable_coupling p q vp vq)
      ij ik jk (by linarith only [η0])
      (back j i k ij.symm jk ik l) (back k i j ik.symm jk.symm ij (l.trans h))
      (back k j i jk.symm ik.symm ij.symm h) (off i j ij) (off i k ik) (off j k jk)
    have hl : η ≤ log (1 / η) := by
      rw [one_div,log_inv]
      linarith only [small,log_le_sub_one_of_pos η0]
    have hs : 2 * η ≤ sqrt (6 * η * log (1 / η)) := by
      have := η0.trans_le hl
      apply (Real.le_sqrt (by positivity) (by positivity)).mpr
      nlinarith only [sq_nonneg η,mul_le_mul_of_nonneg_left hl η0.le]
    exact total.trans (by linarith only [hs])
  · have cj := pairAtom_coupling (n := 2) μ pick meas law p q vp vq
    have ck := raceTable_coupling p q vp vq
    apply (totalVariation_le_one (cj.isProbVec_uncurry vp.2) (ck.isProbVec_uncurry vp.2)).trans
    linarith only [small,sqrt_nonneg (6 * η * log (1 / η))]

end WhichStep.Basic.Stability.Ternary

end
