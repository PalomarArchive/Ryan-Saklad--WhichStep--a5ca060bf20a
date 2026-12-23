module

public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import WhichStep.Basic.Architecture
public import WhichStep.Basic.Gumbel
public import WhichStep.Basic.PairedEvaluation

/-! # Samplers that keep their answer when other tokens are removed -/

@[expose] public section

section

/-! Sharp anchored Condorcet comparison. Calibration puts the
selected token in support almost surely, even with zero-mass tokens.
-/

open WhichStep.Basic.Sampling (IsCalibrated)
namespace WhichStep.Basic.BanInvariance

open MeasureTheory Set Filter
variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]

def winner (s : Finset V) (beat : V → V → Set Ω) (a : V) : Set Ω :=
  {u | a∈s ∧ ∀ b∈s, b≠a → u∈beat a b}

/-- The violation upon banning all but a,b, restricted to runs whose
original choice survives the ban. Membership in beat a b means a won
the two-token choice. -/
def violation (pick : Ω → V) (beat : V → V → Set Ω) (a b : V) : Set Ω :=
  {u | (pick u=a ∧ u∉beat a b) ∨ (pick u=b ∧ u∈beat a b)}

omit [MeasurableSpace Ω] [Fintype V] in
theorem anchored_inclusion (s : Finset V) (pick : Ω → V) (beat : V → V → Set Ω)
    (a : V) {u : Ω} (supported : pick u∈s)
    (mixed : u∈PairedEvaluation.disagreement {z | pick z=a} (winner s beat a)) :
    ∃ b∈s.erase a, u∈violation pick beat a b := by
  classical
  rcases mixed with ⟨chosen,notWin⟩|⟨win,other⟩
  · change pick u=a at chosen
    have ha : a∈s := chosen ▸ supported
    have bad : ∃ b∈s,b≠a ∧ u∉beat a b := by
      by_contra! all
      exact notWin ⟨ha,fun b hb ne => all b hb ne⟩
    obtain ⟨b,hb,ne,loses⟩ := bad
    exact ⟨b,Finset.mem_erase.mpr ⟨ne,hb⟩,Or.inl ⟨chosen,loses⟩⟩
  · have ne : pick u≠a := other
    exact ⟨pick u,Finset.mem_erase.mpr ⟨ne,supported⟩,Or.inr ⟨rfl,win.2 _ supported ne⟩⟩

omit [DecidableEq V] in
theorem calibrated_support (P : Measure Ω) [IsProbabilityMeasure P] (p : V → ℝ)
    (pick : Ω → V) (cal : IsCalibrated P pick p) :
    ∀ᵐ u ∂P, p (pick u)>0 := by
  have h (a : V) : ∀ᵐ u ∂P,pick u=a → 0<p a := by
    by_cases pos : 0<p a
    · exact Eventually.of_forall fun _ _ => pos
    · have null : P {u | pick u=a}=0 := by
        have eq : P.real {u | pick u=a}=0 := le_antisymm ((cal a).trans_le (le_of_not_gt pos)) measureReal_nonneg
        exact (ENNReal.toReal_eq_zero_iff _).mp eq |>.resolve_right (measure_ne_top _ _)
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp null] with u hu
      exact fun eq => False.elim (hu eq)
  filter_upwards [ae_all_iff.mpr h] with u hu
  exact hu _ rfl

end WhichStep.Basic.BanInvariance

end

section

/-! ## A canonical atomless threshold for nested binary-logit events -/

noncomputable section

namespace WhichStep.Basic.BanInvariance

open MeasureTheory Set Real Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The infimum probes only rational odds. Endpoints are allowed initially;
the exact logistic law later proves that both infinities are null. -/
def rationalCut (A : ℝ → Set Ω) (u : Ω) : EReal := by
  classical exact ⨅ r : ℚ, if u ∈ A r then ((r:ℝ):EReal) else ⊤

theorem measurable_cut (A : ℝ → Set Ω) (meas : ∀ r, MeasurableSet (A r)) : Measurable (rationalCut A) := by
  classical
  exact Measurable.iInf fun r : ℚ ↦ Measurable.ite (meas r) measurable_const measurable_const

omit [IsProbabilityMeasure μ] in
theorem cut_bounds (A : ℝ → Set Ω)
    (nested : ∀ x y : ℝ, x < y → ∀ᵐ u ∂μ, u ∈ A x → u ∈ A y) (x : ℝ) :
    ∀ᵐ u ∂μ, (rationalCut A u < (x:EReal) → u ∈ A x) ∧ (u ∈ A x → rationalCut A u ≤ (x:EReal)) := by
  classical
  have left (r : ℚ) : ∀ᵐ u ∂μ, (r:ℝ)<x → u ∈ A r → u ∈ A x := by
    by_cases h : (r:ℝ)<x
    · simpa [h] using nested _ _ h
    · simp [h]
  have right (r : ℚ) : ∀ᵐ u ∂μ, x<(r:ℝ) → u ∈ A x → u ∈ A r := by
    by_cases h : x<(r:ℝ)
    · simpa [h] using nested _ _ h
    · simp [h]
  filter_upwards [ae_all_iff.mpr left,ae_all_iff.mpr right] with u lo hi
  constructor
  · intro small
    obtain ⟨r,hr⟩ := iInf_lt_iff.mp small
    by_cases hit : u ∈ A r
    · simp only [hit,↓reduceIte,EReal.coe_lt_coe_iff] at hr
      exact lo r hr hit
    · simp [hit] at hr
  · intro hit
    by_contra! high
    obtain ⟨r,hxr,hru⟩ := EReal.exists_rat_btwn_of_lt high
    have rmem := hi r (EReal.coe_lt_coe_iff.mp hxr) hit
    have le : rationalCut A u ≤ ((r:ℝ):EReal) := by
      unfold rationalCut
      exact (iInf_le _ r).trans (by simp [rmem])
    exact (not_lt_of_ge le) hru

private theorem mono_real {S T : Set Ω} (h : S ≤ᵐ[μ] T) : μ.real S ≤ μ.real T :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

/-- The open and closed CDFs agree at each fixed real cut. The argument uses
continuity of the exact marginal and only the separately a.e. inclusions. -/
theorem cut_cdf (A : ℝ → Set Ω)
    (nested : ∀ x y : ℝ, x < y → ∀ᵐ u ∂μ, u ∈ A x → u ∈ A y)
    (mass : ∀ x, μ.real (A x)=sigmoid x) (x : ℝ) :
    μ.real {u | rationalCut A u < (x:EReal)} = sigmoid x ∧
    μ.real {u | rationalCut A u ≤ (x:EReal)} = sigmoid x := by
  have small (z : ℝ) (hz : z<x) : sigmoid z ≤ μ.real {u | rationalCut A u < (x:EReal)} := by
    rw [← mass]
    apply mono_real
    filter_upwards [cut_bounds A nested z] with u hu h
    exact (hu.2 h).trans_lt (EReal.coe_lt_coe hz)
  have big (z : ℝ) (hz : x<z) : μ.real {u | rationalCut A u ≤ (x:EReal)} ≤ sigmoid z := by
    rw [← mass]
    apply mono_real
    filter_upwards [cut_bounds A nested z] with u hu h
    exact hu.1 ((show rationalCut A u ≤ (x:EReal) from h).trans_lt (EReal.coe_lt_coe hz))
  have lo : sigmoid x ≤ μ.real {u | rationalCut A u < (x:EReal)} := by
    exact le_of_tendsto_of_tendsto (continuous_sigmoid.continuousWithinAt (s := Iio x)) tendsto_const_nhds
      (Filter.mem_of_superset self_mem_nhdsWithin fun z h ↦ small z h)
  have hi : μ.real {u | rationalCut A u ≤ (x:EReal)} ≤ sigmoid x := by
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (continuous_sigmoid.continuousWithinAt (s := Ioi x))
      (Filter.mem_of_superset self_mem_nhdsWithin fun z h ↦ big z h)
  have le : μ.real {u | rationalCut A u < (x:EReal)} ≤ μ.real {u | rationalCut A u ≤ (x:EReal)} :=
    measureReal_mono fun u (h : rationalCut A u < (x:EReal)) ↦ show rationalCut A u ≤ (x:EReal) from h.le
  exact ⟨le_antisymm (le.trans hi) lo,le_antisymm hi (lo.trans le)⟩

def threshold (A : ℝ → Set Ω) (u : Ω) := (rationalCut A u).toReal

theorem measurable_threshold (A : ℝ → Set Ω) (meas : ∀ r, MeasurableSet (A r)) :
    Measurable (threshold A) := measurable_ereal_toReal.comp (measurable_cut A meas)

/-- Both extended endpoints have zero mass. In particular the real-valued
threshold is a genuine version of the countable infimum. -/
theorem finite_threshold (A : ℝ → Set Ω) (meas : ∀ r, MeasurableSet (A r))
    (nested : ∀ x y : ℝ, x < y → ∀ᵐ u ∂μ, u ∈ A x → u ∈ A y)
    (mass : ∀ x, μ.real (A x)=sigmoid x) :
    ∀ᵐ u ∂μ, (threshold A u : EReal) = rationalCut A u := by
  have bot (x : ℝ) : μ.real {u | rationalCut A u=⊥} ≤ sigmoid x := by
    rw [← (cut_cdf A nested mass x).1]
    exact measureReal_mono fun u (h : rationalCut A u=⊥) ↦ show rationalCut A u<(x:EReal) from h ▸ EReal.bot_lt_coe x
  have top (x : ℝ) : μ.real {u | rationalCut A u=⊤} ≤ 1-sigmoid x := by
    rw [← (cut_cdf A nested mass x).2,← probReal_compl_eq_one_sub (measurableSet_le (measurable_cut A meas) measurable_const)]
    exact measureReal_mono fun u (h : rationalCut A u=⊤) ↦ show ¬ rationalCut A u ≤ (x:EReal) from h ▸ not_le.mpr (EReal.coe_lt_top x)
  have lob := le_of_tendsto_of_tendsto' tendsto_const_nhds tendsto_sigmoid_atBot bot
  have hit : Tendsto (fun x : ℝ ↦ 1-sigmoid x) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_sigmoid_atTop
  have hit' := le_of_tendsto_of_tendsto' tendsto_const_nhds hit top
  have zB := (measureReal_eq_zero_iff (μ := μ) (s := {u | rationalCut A u=⊥})).mp (le_antisymm lob measureReal_nonneg)
  have zT := (measureReal_eq_zero_iff (μ := μ) (s := {u | rationalCut A u=⊤})).mp (le_antisymm hit' measureReal_nonneg)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp zB,measure_eq_zero_iff_ae_notMem.mp zT] with u b t
  exact EReal.coe_toReal t b

/-- No fixed log-odds is a tie, and its strict threshold event is exactly the
original binary choice up to a null set. -/
theorem threshold_spec (A : ℝ → Set Ω) (meas : ∀ r, MeasurableSet (A r))
    (nested : ∀ x y : ℝ, x < y → ∀ᵐ u ∂μ, u ∈ A x → u ∈ A y)
    (mass : ∀ x, μ.real (A x)=sigmoid x) (x : ℝ) :
    (∀ᵐ u ∂μ, threshold A u ≠ x ∧ (u ∈ A x ↔ threshold A u < x)) ∧
      μ.real {u | threshold A u < x} = sigmoid x := by
  obtain ⟨lt,le⟩ := cut_cdf A nested mass x
  let L := {u | rationalCut A u < (x:EReal)}
  let H := {u | rationalCut A u ≤ (x:EReal)}
  have hsub : L ⊆ H := fun u (h : rationalCut A u < (x:EReal)) ↦ h.le
  have z : μ.real (H \ L) = 0 := by
    rw [measureReal_sdiff (μ := μ) hsub (measurableSet_lt (measurable_cut A meas) measurable_const)]
    change μ.real {u | rationalCut A u ≤ (x:EReal)}-μ.real {u | rationalCut A u < (x:EReal)} = 0
    rw [le,lt,sub_self]
  have no := measure_eq_zero_iff_ae_notMem.mp ((measureReal_eq_zero_iff (μ := μ) (s := H \ L)).mp z)
  have cert := finite_threshold A meas nested mass
  refine ⟨?_,?_⟩
  · filter_upwards [no,cert,cut_bounds A nested x] with u hn hc hb
    have ne : rationalCut A u ≠ (x:EReal) := fun e ↦ hn ⟨e.le,e.not_lt⟩
    have neR : threshold A u ≠ x := fun e ↦ ne (hc.symm.trans (congrArg _ e))
    refine ⟨neR,fun h ↦ ?_,fun h ↦ hb.1 (hc ▸ EReal.coe_lt_coe h)⟩
    exact EReal.coe_lt_coe_iff.mp (hc ▸ (hb.2 h).lt_of_ne ne)
  · rw [← lt]
    apply measureReal_congr
    filter_upwards [cert] with u hc
    rw [← hc,EReal.coe_lt_coe_iff]

end WhichStep.Basic.BanInvariance

end

end

section

/-! ## Finitely many approximate conditions: the statement

With at least three tokens, a sampler that serves every next-token law, is exact,
and keeps its answer when other tokens are
removed has the joint law of Gumbel-max. `NearlyGumbel` says that this does not hang on infinitely
many exact equalities. For two laws and a tolerance `η` there are finitely many laws and an error
`ε` such that errors up to `ε` at these laws leave the joint law of the two answers within `η` of
the one of Gumbel-max. The theorem gives no size of `ε` or of the list.
-/

namespace WhichStep.Basic.BanInvariance

open MeasureTheory
open Probability (IsProbVec restrictLaw totalVariation)
open Sampling (MeasurableFibres raceTable sharedNoiseTable)

universe u

section Conditions

variable {V : Type*} [Fintype V] {Ω : Type*} [MeasurableSpace Ω]

/-- For every law of the list, the law of the answer has at most the total variation distance `ε`
from it. -/
def ExactUpTo (ε : ℝ) (L : Finset (V → ℝ)) (μ : Measure Ω) (S : (V → ℝ) → Ω → V) : Prop :=
  ∀ r ∈ L, totalVariation (fun a => μ.real {ω | S r ω = a}) r ≤ ε

/-- For every law in the list and every set `M` of positive total mass, the probability that
the answer lies in `M` and changes on restricting the law to `M` is at most `ε`. -/
def RemovalUpTo [DecidableEq V] (ε : ℝ) (L : Finset (V → ℝ)) (μ : Measure Ω)
    (S : (V → ℝ) → Ω → V) : Prop :=
  ∀ r ∈ L, ∀ M : Finset V, 0 < ∑ a ∈ M, r a →
    μ.real {ω | S r ω ∈ M ∧ S (Probability.restrictLaw r M) ω ≠ S r ω} ≤ ε

end Conditions

/-- For two laws on at least three tokens and every `η > 0` there are an `ε > 0` and a finite list
of laws with this property. If a sampler is exact up to `ε` for the laws of the list, and removal
fails with probability at most `ε` for these laws and all sets of tokens, then its joint law of the
two answers has at most the total variation distance `η` from the one of Gumbel-max. -/
def NearlyGumbel : Prop :=
  ∀ {n : ℕ} (p q : Fin (n + 3) → ℝ), IsProbVec p → IsProbVec q → ∀ η : ℝ, 0 < η →
    ∃ ε : ℝ, 0 < ε ∧ ∃ L : Finset (Fin (n + 3) → ℝ), (∀ r ∈ L, IsProbVec r) ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)}, (∀ r, MeasurableFibres (S r)) →
        ExactUpTo ε L μ S → RemovalUpTo ε L μ S →
        totalVariation (fun x : Fin (n + 3) × Fin (n + 3) => sharedNoiseTable μ (S p) (S q) x.1 x.2)
          (fun x => raceTable p q x.1 x.2) ≤ η

end WhichStep.Basic.BanInvariance

end

section

/-! ## Thresholds from odds on an additive grid -/

namespace WhichStep.Basic.BanInvariance

open MeasureTheory Set Filter Real
open scoped Topology

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Transitive binary choices on an additive grid must be nested when all
grid odds retain their exact logistic marginals. The translates used in the
proof stay in the grid and do not require division in the subgroup. -/
theorem no_reversal_grid (D : AddSubgroup ℝ) {A B C : ℝ → Set Ω}
    (measB : ∀ r, MeasurableSet (B r)) (massB : ∀ r ∈ D, μ.real (B r) = sigmoid r)
    (tri : ∀ r ∈ D, ∀ t ∈ D, ∀ᵐ u ∂μ,
      (u ∈ A r → u ∈ B t → u ∈ C (r+t)) ∧ (u ∉ A r → u ∉ B t → u ∉ C (r+t)))
    {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D) (lt : x < y) :
    ∀ᵐ u ∂μ, u ∈ A x → u ∈ A y := by
  let shift := y-x
  have pos : 0 < shift := sub_pos.mpr lt
  have sh : shift ∈ D := D.sub_mem hy hx
  let defect := A x \ A y
  have step (r : ℝ) (hr : r ∈ D) : ∀ᵐ u ∂μ, u ∈ defect → u ∈ B r → u ∈ B (r-shift) := by
    filter_upwards [tri x hx r hr, tri y hy (r-shift) (D.sub_mem hr sh)] with u hx' hy' hd hb
    by_contra fail
    have eq : y+(r-shift)=x+r := by dsimp [shift]; ring
    exact hy'.2 hd.2 fail (eq ▸ hx'.1 hd.1 hb)
  have mult (k : ℕ) : (k:ℝ)*shift ∈ D := by simpa only [nsmul_eq_mul] using D.nsmul_mem sh k
  have iterate (r : ℝ) (hr : r ∈ D) (k : ℕ) :
      ∀ᵐ u ∂μ, u ∈ defect → u ∈ B r → u ∈ B (r-k*shift) := by
    induction k with
    | zero => simp
    | succ k ih =>
      filter_upwards [ih, step (r-k*shift) (D.sub_mem hr (mult k))] with u hh hs hd hb
      have eq : r-(k+1:ℕ)*shift = r-k*shift-shift := by push_cast; ring
      rw [eq]
      exact hs hd (hh hd hb)
  let r (k : ℕ) := k*shift
  have bound (k : ℕ) : μ.real defect ≤ 2*(1-sigmoid (r k)) := by
    have cmp : defect ≤ᵐ[μ] (B (r k))ᶜ ∪ B (-(r k)) := by
      filter_upwards [iterate (r k) (mult k) (2*k)] with u hh hu
      by_cases hb : u ∈ B (r k)
      · right
        have eq : r k-(2*k:ℕ)*shift = -(r k) := by dsimp [r]; push_cast; ring
        exact eq ▸ hh hu hb
      · exact Or.inl hb
    have b := (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae cmp)).trans
      (measureReal_union_le _ _)
    rw [probReal_compl_eq_one_sub (measB _), massB _ (mult k), massB _ (D.neg_mem (mult k)), sigmoid_neg] at b
    change μ.real defect ≤ 1 - sigmoid (r k) + (1 - sigmoid (r k)) at b
    linarith only [b]
  have tend : Tendsto r atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const pos
  have lim : Tendsto (fun k ↦ 2*(1-sigmoid (r k))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_sigmoid_atTop.comp tend)).const_mul 2
  have ub := le_of_tendsto_of_tendsto' tendsto_const_nhds lim bound
  have zero := (measureReal_eq_zero_iff (μ := μ) (s := defect)).mp (le_antisymm ub measureReal_nonneg)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp zero] with u hu ha
  by_contra hy
  exact hu ⟨ha,hy⟩

/-- Extend rational binary-menu events by joining all strict rational cuts. -/
def strictEnvelope (A : ℝ → Set Ω) (x : ℝ) : Set Ω :=
  ⋃ r : ℚ, if (r:ℝ) < x then A r else ∅

omit [MeasurableSpace Ω] in
private theorem envelope_mem (A : ℝ → Set Ω) (x : ℝ) (u : Ω) :
    u ∈ strictEnvelope A x ↔ ∃ r : ℚ, (r:ℝ) < x ∧ u ∈ A r := by
  simp only [strictEnvelope, mem_iUnion]
  constructor
  · rintro ⟨r, h⟩
    by_cases hr : (r:ℝ) < x <;> simp [hr] at h
    exact ⟨r,hr,h⟩
  · rintro ⟨r,hr,h⟩
    exact ⟨r,by simp [hr,h]⟩

theorem measurable_envelope (A : ℝ → Set Ω) (meas : ∀ r : ℚ, MeasurableSet (A r)) (x : ℝ) :
    MeasurableSet (strictEnvelope A x) := by
  apply MeasurableSet.iUnion
  intro r
  split
  · exact meas r
  · exact MeasurableSet.empty

omit [IsProbabilityMeasure μ] in
private theorem envelope_subset (D : AddSubgroup ℝ) (rat : ∀ r : ℚ, (r:ℝ) ∈ D) (A : ℝ → Set Ω)
    (nested : ∀ x ∈ D, ∀ y ∈ D, x < y → ∀ᵐ u ∂μ, u ∈ A x → u ∈ A y)
    {x y : ℝ} (hy : y ∈ D) (le : x ≤ y) : strictEnvelope A x ≤ᵐ[μ] A y := by
  have each (r : ℚ) : ∀ᵐ u ∂μ, (r:ℝ) < x → u ∈ A r → u ∈ A y := by
    by_cases hr : (r:ℝ) < x
    · simpa only [hr, true_implies] using nested r (rat r) y hy (hr.trans_le le)
    · simp [hr]
  filter_upwards [ae_all_iff.mpr each] with u hu hu'
  obtain ⟨r,hr,ha⟩ := (envelope_mem A x u).mp hu'
  exact hu r hr ha

private theorem envelope_mass (D : AddSubgroup ℝ) (rat : ∀ r : ℚ, (r:ℝ) ∈ D) (A : ℝ → Set Ω)
    (nested : ∀ x ∈ D, ∀ y ∈ D, x < y → ∀ᵐ u ∂μ, u ∈ A x → u ∈ A y)
    (mass : ∀ x ∈ D, μ.real (A x) = sigmoid x) (x : ℝ) :
    μ.real (strictEnvelope A x) = sigmoid x := by
  have lo (y : ℝ) (hy : y < x) : sigmoid y ≤ μ.real (strictEnvelope A x) := by
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hy
    calc
      sigmoid y ≤ sigmoid r := sigmoid_monotone hr.le
      _ = μ.real (A r) := (mass r (rat r)).symm
      _ ≤ _ := measureReal_mono (fun u hu => (envelope_mem A x u).mpr ⟨r,hr',hu⟩)
  have hi (y : ℝ) (hy : x < y) : μ.real (strictEnvelope A x) ≤ sigmoid y := by
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hy
    have le := envelope_subset D rat A nested (rat r) hr.le
    have ub := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae le)
    change μ.real (strictEnvelope A x) ≤ μ.real (A r) at ub
    rw [mass r (rat r)] at ub
    exact ub.trans (sigmoid_monotone hr'.le)
  apply le_antisymm
  · exact le_of_tendsto_of_tendsto tendsto_const_nhds (continuous_sigmoid.continuousWithinAt (s := Ioi x))
      (mem_of_superset self_mem_nhdsWithin fun y hy => hi y hy)
  · exact le_of_tendsto_of_tendsto (continuous_sigmoid.continuousWithinAt (s := Iio x)) tendsto_const_nhds
      (mem_of_superset self_mem_nhdsWithin fun y hy => lo y hy)

/-- Nested binary choices with exact marginals on a grid containing the
rationals have atomless thresholds, even when off-grid choices are arbitrary. -/
theorem grid_threshold_spec (D : AddSubgroup ℝ) (rat : ∀ r : ℚ, (r:ℝ) ∈ D) (A : ℝ → Set Ω)
    (meas : ∀ x, MeasurableSet (A x))
    (nested : ∀ x ∈ D, ∀ y ∈ D, x < y → ∀ᵐ u ∂μ, u ∈ A x → u ∈ A y)
    (mass : ∀ x ∈ D, μ.real (A x) = sigmoid x) (x : ℝ) (hx : x ∈ D) :
    ∀ᵐ u ∂μ, threshold (strictEnvelope A) u ≠ x ∧ (u ∈ A x ↔ threshold (strictEnvelope A) u < x) := by
  have env := threshold_spec (strictEnvelope A) (measurable_envelope A (fun r => meas r))
    (fun x y h => Eventually.of_forall fun u hu => by
      obtain ⟨r,hr,ha⟩ := (envelope_mem A x u).mp hu
      exact (envelope_mem A y u).mpr ⟨r,hr.trans h,ha⟩)
    (envelope_mass D rat A nested mass) x
  have le := envelope_subset D rat A nested hx le_rfl
  have equal : strictEnvelope A x =ᵐ[μ] A x := by
    apply ae_eq_of_ae_subset_of_measure_ge le _
    · exact (measurable_envelope A (fun r => meas r) x).nullMeasurableSet
    · exact measure_ne_top μ _
    · have eq := (envelope_mass D rat A nested mass x).trans (mass x hx).symm
      exact le_of_eq ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top μ _)).mp eq).symm
  filter_upwards [env.1,equal] with u h hu
  exact ⟨h.1, hu.symm.trans h.2⟩

/-- The threshold distribution is atomless also at values outside the grid. -/
theorem grid_threshold_no_tie (D : AddSubgroup ℝ) (rat : ∀ r : ℚ, (r:ℝ) ∈ D) (A : ℝ → Set Ω)
    (meas : ∀ x, MeasurableSet (A x))
    (nested : ∀ x ∈ D, ∀ y ∈ D, x < y → ∀ᵐ u ∂μ, u ∈ A x → u ∈ A y)
    (mass : ∀ x ∈ D, μ.real (A x) = sigmoid x) (x : ℝ) :
    ∀ᵐ u ∂μ, threshold (strictEnvelope A) u ≠ x := by
  have env := threshold_spec (strictEnvelope A) (measurable_envelope A (fun r => meas r))
    (fun x y h => Eventually.of_forall fun u hu => by
      obtain ⟨r,hr,ha⟩ := (envelope_mem A x u).mp hu
      exact (envelope_mem A y u).mpr ⟨r,hr.trans h,ha⟩)
    (envelope_mass D rat A nested mass) x
  exact env.1.mono fun _ h => h.1

end

end WhichStep.Basic.BanInvariance

end

section

/-! ## Properties of a sampler that serves every next-token law

A sampler here is one function `choose p u` of a law `p` on the tokens and a noise `u`. The
definitions name exactness, invariance under banning tokens that were not chosen, stability of the
chosen token when the odds against it have not risen, and the joint law of Gumbel-max for every
finite list of laws.
-/

noncomputable section

namespace WhichStep.Basic.BanInvariance

open MeasureTheory
open Probability (IsProbVec)

variable {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]

/-- The law `p` conditioned on the kept set `S`; this is the shared
`WhichStep.Basic.Probability.restrictLaw`. -/
abbrev restrictLaw (p : V → ℝ) (S : Finset V) (i : V) : ℝ :=
  Probability.restrictLaw p S i

/-- Banning tokens that were not chosen changes nothing: if the token chosen from `p` lies in `S`,
the token chosen from `p` conditioned on `S` is almost surely the same. -/
def BanInvariant (μ : Measure Ω) (choose : (V → ℝ) → Ω → V) : Prop :=
  ∀ (p : V → ℝ), IsProbVec p → ∀ S : Finset V, 0 < ∑ j ∈ S, p j →
    ∀ᵐ u ∂μ, choose p u ∈ S → choose (restrictLaw p S) u = choose p u

/-- The family of samplers is calibrated at every probability vector. -/
def Exact (μ : Measure Ω) (choose : (V → ℝ) → Ω → V) : Prop :=
  Sampling.IsCalibratedOn {p | IsProbVec p} μ choose

section Tokens

variable {n : ℕ}

local notation "Tok" => Fin (n+3)

/-- A positive-probability switch between distinct tokens requires a
strict improvement of their relative probability. The cross product
form includes masked weights. -/
def Stable (μ : Measure Ω) (choose : (Tok → ℝ) → Ω → Tok) : Prop :=
  ∀ p q, IsProbVec p → IsProbVec q → ∀ i j, i ≠ j → q j * p i ≤ q i * p j →
    μ {u | choose p u = i ∧ choose q u = j} = 0

/-- Finite simultaneous responses have the canonical shared-clock law.
Testing repeated rows is allowed and does not change the criterion. -/
def GumbelResponseLaw (μ : Measure Ω) (choose : (Tok → ℝ) → Ω → Tok) : Prop :=
  ∀ (r : ℕ) (p : Fin r → Tok → ℝ), (∀ k, IsProbVec (p k)) → ∀ target : Fin r → Tok,
    μ {u | ∀ k, choose (p k) u = target k} =
      (Sampling.clocks Tok) {z | ∀ k, Sampling.draw (p k) z = target k}

end Tokens

end WhichStep.Basic.BanInvariance

end

end

section

/-! ## Support contraction and transitivity of binary log-odds choices -/

noncomputable section

namespace WhichStep.Basic.BanInvariance

open Probability (IsProbVec)
open MeasureTheory Set Real

variable {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]

def binary (i j : V) (d : ℝ) (k : V) : ℝ :=
  (if k=i then 1/(1+exp d) else 0) + (if k=j then exp d/(1+exp d) else 0)

def edge (choose : (V → ℝ) → Ω → V) (i j : V) (d : ℝ) : Set Ω :=
  {u | choose (binary i j d) u=j}

theorem binary_valid (i j : V) (d : ℝ) : IsProbVec (binary i j d) := by
  constructor
  · intro k; unfold binary; split_ifs <;> positivity
  · simp only [binary,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
    field_simp

omit [DecidableEq V] in
theorem supported {μ : Measure Ω} [IsProbabilityMeasure μ] {choose : (V → ℝ) → Ω → V}
    (exactLaw : Exact μ choose) {p : V → ℝ} (valid : IsProbVec p) : ∀ᵐ u ∂μ, 0 < p (choose p u) := by
  have each (i : V) : ∀ᵐ u ∂μ, choose p u=i → 0 < p i := by
    by_cases h : 0 < p i
    · exact ae_of_all _ fun _ _ ↦ h
    · have mass := (exactLaw p valid i).trans (le_antisymm (le_of_not_gt h) (valid.1 i))
      have zero := (measureReal_eq_zero_iff (μ := μ) (s := {u | choose p u=i})).mp mass
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp zero] with u hu; exact fun e ↦ (hu e).elim
  filter_upwards [ae_all_iff.mpr each] with u hu using hu (choose p u) rfl

omit [Fintype V] in
theorem binary_restriction {p : V → ℝ} {i j : V} (ne : i ≠ j) (pi : 0 < p i)
    {d : ℝ} (odds : p j = exp d*p i) : restrictLaw p {i,j} = binary i j d := by
  funext k
  simp only [restrictLaw,Probability.restrictLaw,Finset.sum_insert (Finset.notMem_singleton.mpr ne),Finset.sum_singleton,
    Finset.mem_insert,Finset.mem_singleton,binary]
  by_cases ki : k=i <;> by_cases kj : k=j
  · exact (ne (ki.symm.trans kj)).elim
  · rw [ite_eq_left (Or.inl ki),ite_eq_left ki,ite_eq_right kj,add_zero,ki,odds]
    field_simp
  · rw [ite_eq_left (Or.inr kj),ite_eq_right ki,ite_eq_left kj,zero_add,kj,odds]
    field_simp
  · simp [ki,kj]

end WhichStep.Basic.BanInvariance

end

end

section

/-! ## Pair-ban violations and Condorcet error

The finite union runs over unordered pairs, so the counting factor
is the number of two-element subsets of the positive support.
-/

open WhichStep.Basic.Probability (IsProbVec)

namespace WhichStep.Basic.BanInvariance

open Probability (IsProbVec)
open MeasureTheory Set

noncomputable section

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]

/-- The outcomes of positive mass; this is the shared
`WhichStep.Basic.Probability.positiveSupport`. -/
abbrev positiveSupport (p : V → ℝ) : Finset V :=
  Probability.positiveSupport p

omit [DecidableEq V] in
@[simp] theorem mem_positiveSupport (p : V → ℝ) (a : V) :
    a ∈ positiveSupport p ↔ 0 < p a :=
  Probability.mem_positiveSupport p a

def pairViolation (choose : (V → ℝ) → Ω → V) (p : V → ℝ) (s : Finset V) : Set Ω :=
  {u | choose p u ∈ s ∧ choose (restrictLaw p s) u ≠ choose p u}

/-- Approximate pair-ban invariance at `p`: for every two-token set with
positive mass, the probability that the original choice lies in the set and
changes when the input is restricted to it is at most `η`. -/
def ApproxBanAt (μ : Measure Ω) (choose : (V → ℝ) → Ω → V) (p : V → ℝ) (η : ℝ) : Prop :=
  ∀ s : Finset V, s.card = 2 → 0 < ∑ a ∈ s, p a → μ.real (pairViolation choose p s) ≤ η

def Condorcet (choose : (V → ℝ) → Ω → V) (p : V → ℝ) (u : Ω) (a : V) : Prop :=
  0 < p a ∧ ∀ b, 0 < p b → b ≠ a → choose (restrictLaw p {a,b}) u = a

/-- This form needs only support-respecting behavior at the main row.
In particular, calibration there is sufficient but can be weakened. -/
theorem condorcet_failure_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (choose : (V → ℝ) → Ω → V) (p : V → ℝ) (η : ℝ)
    (v : IsProbVec p) (support : ∀ᵐ u ∂μ, 0 < p (choose p u))
    (ban : ApproxBanAt μ choose p η) :
    μ.real {u | ¬Condorcet choose p u (choose p u)} ≤
      ((positiveSupport p).card.choose 2 : ℝ)*η := by
  let pairs := (positiveSupport p).powersetCard 2
  have incl :
      {u | ¬Condorcet choose p u (choose p u)} ≤ᵐ[μ]
        ⋃ s ∈ pairs, pairViolation choose p s := by
    filter_upwards [support] with u hu
    intro h
    have bad : ∃ b, 0 < p b ∧ b ≠ choose p u ∧
        choose (restrictLaw p {choose p u,b}) u ≠ choose p u := by
      by_contra! none
      exact h ⟨hu, none⟩
    obtain ⟨b,hb,ne,change⟩ := bad
    have pair : ({choose p u,b} : Finset V) ∈ pairs := by
      apply Finset.mem_powersetCard.mpr
      constructor
      · intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact (mem_positiveSupport p _).mpr hu
        · exact (mem_positiveSupport p _).mpr hb
      · exact Finset.card_pair (Ne.symm ne)
    exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨pair,by simp [pairViolation,change]⟩⟩
  calc
    _ ≤ μ.real (⋃ s ∈ pairs, pairViolation choose p s) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae incl)
    _ ≤ ∑ s ∈ pairs, μ.real (pairViolation choose p s) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _s ∈ pairs, η := by
      apply Finset.sum_le_sum
      intro s hs
      obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp hs
      have pos : 0 < s.card := by rw [card]; decide
      obtain ⟨a,ha⟩ := Finset.card_pos.mp pos
      have pa := (mem_positiveSupport p a).mp (sub ha)
      exact ban s card (pa.trans_le (Finset.single_le_sum (fun b _ => v.1 b) ha))
    _ = _ := by simp [pairs,Finset.card_powersetCard,nsmul_eq_mul]

/-- On a support of size three an oriented cycle forces Condorcet
failure, so the general bound specializes to three times the ban budget. -/
theorem triangle_cycle_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (choose : (V → ℝ) → Ω → V) (p : V → ℝ) (η : ℝ)
    (v : IsProbVec p) (support : ∀ᵐ u ∂μ, 0 < p (choose p u))
    (ban : ApproxBanAt μ choose p η) (a b c : V)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (tri : positiveSupport p = {a,b,c}) :
    μ.real {u |
      (choose (restrictLaw p {a,b}) u = b ∧ choose (restrictLaw p {b,c}) u = c ∧
        choose (restrictLaw p {a,c}) u = a) ∨
      (choose (restrictLaw p {a,b}) u = a ∧ choose (restrictLaw p {b,c}) u = b ∧
        choose (restrictLaw p {a,c}) u = c)} ≤ 3*η := by
  have pa : 0 < p a := (mem_positiveSupport p a).mp (by simp [tri])
  have pb : 0 < p b := (mem_positiveSupport p b).mp (by simp [tri])
  have pc : 0 < p c := (mem_positiveSupport p c).mp (by simp [tri])
  have incl :
      {u |
        (choose (restrictLaw p {a,b}) u = b ∧ choose (restrictLaw p {b,c}) u = c ∧
          choose (restrictLaw p {a,c}) u = a) ∨
        (choose (restrictLaw p {a,b}) u = a ∧ choose (restrictLaw p {b,c}) u = b ∧
          choose (restrictLaw p {a,c}) u = c)}
      ⊆ {u | ¬Condorcet choose p u (choose p u)} := by
    intro u cyc win
    have supported := (mem_positiveSupport p (choose p u)).mpr win.1
    rw [tri] at supported
    simp only [Finset.mem_insert, Finset.mem_singleton] at supported
    rcases supported with ha|hb|hc
    · rw [ha] at win
      rcases cyc with h|h
      · exact ab ((win.2 b pb (Ne.symm ab)).symm.trans h.1)
      · exact ac ((win.2 c pc (Ne.symm ac)).symm.trans h.2.2)
    · rw [hb] at win
      rcases cyc with h|h
      · exact bc ((win.2 c pc (Ne.symm bc)).symm.trans h.2.1)
      · have e := win.2 a pa ab
        rw [Finset.pair_comm] at e
        exact ab (h.1.symm.trans e)
    · rw [hc] at win
      rcases cyc with h|h
      · have e := win.2 a pa ac
        rw [Finset.pair_comm] at e
        exact ac (h.2.2.symm.trans e)
      · have e := win.2 b pb bc
        rw [Finset.pair_comm] at e
        exact bc (h.2.1.symm.trans e)
  have h := condorcet_failure_le μ choose p η v support ban
  rw [tri, Finset.card_insert_of_notMem (by simp [ab,ac]), Finset.card_pair bc] at h
  exact (measureReal_mono incl).trans (by norm_num at h ⊢; exact h)

end

end WhichStep.Basic.BanInvariance

end

section

/-! ## Quantitative monotonicity of binary choices

The three-token rows must return a supported token almost surely.
Calibration at the two-token rows gives the logistic endpoints.
-/

namespace WhichStep.Basic.BanInvariance

open Probability (IsProbVec)
open MeasureTheory Set Real

noncomputable section

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]

/-- The family of samplers is calibrated at every law supported on exactly two tokens. -/
def BinaryCalibrated (μ : Measure Ω) (choose : (V → ℝ) → Ω → V) : Prop :=
  ∀ p, IsProbVec p → (positiveSupport p).card = 2 → Sampling.IsCalibrated μ (choose p) p

def TripleSupported (μ : Measure Ω) (choose : (V → ℝ) → Ω → V) : Prop :=
  ∀ p, IsProbVec p → (positiveSupport p).card = 3 → ∀ᵐ u ∂μ, 0 < p (choose p u)

def TripleBan (μ : Measure Ω) (choose : (V → ℝ) → Ω → V) (η : ℝ) : Prop :=
  ∀ p, IsProbVec p → (positiveSupport p).card = 3 → ApproxBanAt μ choose p η

theorem binary_positiveSupport (a b : V) (ab : a ≠ b) (r : ℝ) :
    positiveSupport (binary a b r) = {a,b} := by
  ext i
  simp only [mem_positiveSupport, Finset.mem_insert, Finset.mem_singleton]
  by_cases x : i = a <;> by_cases y : i = b <;>
    simp [binary, x, y, ab, Ne.symm ab] <;> positivity

theorem calibrated_edge_mass (μ : Measure Ω) (choose : (V → ℝ) → Ω → V)
    (law : BinaryCalibrated μ choose) (a b : V) (ab : a ≠ b) (r : ℝ) :
    μ.real (edge choose a b r) = sigmoid r := by
  have h := law (binary a b r) (binary_valid a b r)
    (by rw [binary_positiveSupport a b ab r, Finset.card_pair ab]) b
  change μ.real (edge choose a b r) = binary a b r b at h
  rw [h]
  simp only [binary, Ne.symm ab, ite_false, ite_true, zero_add, sigmoid_def, exp_neg]
  field_simp
  ring

def triple (a b c : V) (r s : ℝ) (i : V) : ℝ :=
  ((if i = a then 1 else 0) + (if i = b then exp r else 0) + (if i = c then exp s else 0)) /
    (1 + exp r + exp s)

theorem triple_valid (a b c : V) (r s : ℝ) : IsProbVec (triple a b c r s) := by
  constructor
  · intro i
    unfold triple
    split_ifs <;> positivity
  · simp only [triple, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    exact div_self (by positivity)

theorem triple_positiveSupport (a b c : V) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (r s : ℝ) :
    positiveSupport (triple a b c r s) = {a,b,c} := by
  ext i
  simp only [mem_positiveSupport, Finset.mem_insert, Finset.mem_singleton, triple]
  by_cases x : i = a <;> by_cases y : i = b <;> by_cases z : i = c <;>
    simp [x,y,z,ab,ac,bc,Ne.symm ab,Ne.symm ac,Ne.symm bc] <;> positivity

omit [Fintype V] in
theorem triple_rows (a b c : V) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (r s : ℝ) :
    restrictLaw (triple a b c r s) {a,b} = binary a b r ∧
      restrictLaw (triple a b c r s) {a,c} = binary a c s ∧
      restrictLaw (triple a b c r s) {b,c} = binary b c (s-r) := by
  have ea : triple a b c r s a = 1/(1+exp r+exp s) := by simp [triple,ab,ac]
  have eb : triple a b c r s b = exp r/(1+exp r+exp s) := by simp [triple,Ne.symm ab,bc]
  have ec : triple a b c r s c = exp s/(1+exp r+exp s) := by simp [triple,Ne.symm ac,Ne.symm bc]
  have pa : 0 < triple a b c r s a := by rw [ea]; positivity
  have pb : 0 < triple a b c r s b := by rw [eb]; positivity
  refine ⟨binary_restriction ab pa ?_, binary_restriction ac pa ?_,
    binary_restriction bc pb ?_⟩
  · rw [ea,eb]; ring
  · rw [ea,ec]; ring
  · rw [eb,ec,exp_sub]
    field_simp [exp_ne_zero]

private theorem triple_failure (μ : Measure Ω) [IsProbabilityMeasure μ]
    (choose : (V → ℝ) → Ω → V) (η : ℝ)
    (supp : TripleSupported μ choose) (ban : TripleBan μ choose η)
    (a b c : V) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (r s : ℝ) :
    μ.real {u | ¬Condorcet choose (triple a b c r s) u (choose (triple a b c r s) u)} ≤ 3*η := by
  let p := triple a b c r s
  have card : (positiveSupport p).card = 3 := by
    rw [triple_positiveSupport a b c ab ac bc, Finset.card_insert_of_notMem (by simp [ab,ac]),
      Finset.card_pair bc]
  have v := triple_valid a b c r s
  have h := condorcet_failure_le μ choose p η v (supp p v card) (ban p v card)
  rw [card] at h
  norm_num at h
  exact h

omit [MeasurableSpace Ω] in
private theorem triple_wins (choose : (V → ℝ) → Ω → V)
    (a b c : V) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (r s : ℝ) (u : Ω)
    (win : Condorcet choose (triple a b c r s) u (choose (triple a b c r s) u)) :
    let pick := choose (triple a b c r s) u
    (pick = a ∧ choose (binary a b r) u = a ∧ choose (binary a c s) u = a) ∨
    (pick = b ∧ choose (binary a b r) u = b ∧ choose (binary b c (s-r)) u = b) ∨
    (pick = c ∧ choose (binary a c s) u = c ∧ choose (binary b c (s-r)) u = c) := by
  let p := triple a b c r s
  have rows := triple_rows a b c ab ac bc r s
  have sup := triple_positiveSupport a b c ab ac bc r s
  have pa : 0 < p a := (mem_positiveSupport p a).mp (by simp [p,sup])
  have pb : 0 < p b := (mem_positiveSupport p b).mp (by simp [p,sup])
  have pc : 0 < p c := (mem_positiveSupport p c).mp (by simp [p,sup])
  have member := (mem_positiveSupport p (choose p u)).mpr win.1
  unfold p at member
  rw [sup] at member
  simp only [Finset.mem_insert,Finset.mem_singleton] at member
  change Condorcet choose p u (choose p u) at win
  change (choose p u = a ∧ _) ∨ (choose p u = b ∧ _) ∨ (choose p u = c ∧ _)
  rcases member with ha|hb|hc
  · rw [ha] at win
    have x := win.2 b pb (Ne.symm ab)
    have y := win.2 c pc (Ne.symm ac)
    rw [rows.1] at x
    rw [rows.2.1] at y
    exact Or.inl ⟨ha,x,y⟩
  · rw [hb] at win
    have x := win.2 a pa ab
    have y := win.2 c pc (Ne.symm bc)
    rw [Finset.pair_comm b a,rows.1] at x
    rw [rows.2.2] at y
    exact Or.inr (Or.inl ⟨hb,x,y⟩)
  · rw [hc] at win
    have x := win.2 a pa ac
    have y := win.2 b pb bc
    rw [Finset.pair_comm c a,rows.2.1] at x
    rw [Finset.pair_comm c b,rows.2.2] at y
    exact Or.inr (Or.inr ⟨hc,x,y⟩)

omit [MeasurableSpace Ω] in
/-- If neither of the two tested triples has failed Condorcet, an
inversion at the first pair propagates the third token to the next
negatively shifted binary log-odds. -/
private theorem ladder_step (choose : (V → ℝ) → Ω → V)
    (a b c : V) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (α β δ : ℝ) (u : Ω)
    (abOld : u ∈ edge choose a b α) (abNew : u ∉ edge choose a b (α+δ))
    (bcOld : u ∈ edge choose b c β)
    (x : Condorcet choose (triple a b c α (α+β)) u
      (choose (triple a b c α (α+β)) u))
    (y : Condorcet choose (triple a b c (α+δ) (α+β)) u
      (choose (triple a b c (α+δ) (α+β)) u)) :
    u ∈ edge choose b c (β-δ) := by
  change choose (binary a b α) u = b at abOld
  change choose (binary a b (α+δ)) u ≠ b at abNew
  change choose (binary b c β) u = c at bcOld
  have acOld : choose (binary a c (α+β)) u = c := by
    have hx := triple_wins choose a b c ab ac bc α (α+β) u x
    dsimp only at hx
    rw [show α+β-α = β by ring] at hx
    rcases hx with ⟨_,h,_⟩|⟨_,_,h⟩|⟨_,h,_⟩
    · exact False.elim (ab (h.symm.trans abOld))
    · exact False.elim (bc (h.symm.trans bcOld))
    · exact h
  have hy := triple_wins choose a b c ab ac bc (α+δ) (α+β) u y
  dsimp only at hy
  rw [show α+β-(α+δ) = β-δ by ring] at hy
  rcases hy with ⟨_,_,h⟩|⟨_,h,_⟩|⟨_,_,h⟩
  · exact False.elim (ac (h.symm.trans acOld))
  · exact False.elim (abNew h)
  · exact h

/-- The raw finite-ladder bound needs calibration only on binary rows
and support on the tested triples. No independence between tests is assumed. -/
theorem inversion_ladder_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (choose : (V → ℝ) → Ω → V) (meas : ∀ p, ∀ a, MeasurableSet {u | choose p u=a})
    (calibrated : BinaryCalibrated μ choose) (supp : TripleSupported μ choose)
    (η : ℝ) (ban : TripleBan μ choose η)
    (a b c : V) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (α δ : ℝ) (m : ℕ) :
    μ.real (edge choose a b α \ edge choose a b (α+δ)) ≤
      6*(m:ℝ)*η + 2*sigmoid (-(m:ℝ)*δ/2) := by
  let level (l : ℕ) := (m:ℝ)*δ/2 - (l:ℝ)*δ
  let fail (r s : ℝ) := {u | ¬Condorcet choose (triple a b c r s) u (choose (triple a b c r s) u)}
  let broken (l : ℕ) := fail α (α+level l) ∪ fail (α+δ) (α+level l)
  let middle := ⋃ l ∈ Finset.range m, broken l
  let start := edge choose b c (level 0)
  let endPt := edge choose b c (level m)
  have incl : edge choose a b α \ edge choose a b (α+δ) ⊆ startᶜ ∪ endPt ∪ middle := by
    intro u hu
    by_contra! outside
    have hmid : u ∉ middle := fun hm => outside (Or.inr hm)
    have hs : u ∈ start := by
      by_contra no
      exact outside (Or.inl (Or.inl no))
    have he : u ∉ endPt := fun hm => outside (Or.inl (Or.inr hm))
    have loop : ∀ l ≤ m, u ∈ edge choose b c (level l) := by
      intro l
      induction l with
      | zero => intro _; exact hs
      | succ l ih =>
        intro hl
        have lt : l < m := by omega
        have good : u ∉ broken l := fun hm =>
          hmid (mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨Finset.mem_range.mpr lt,hm⟩⟩)
        have x : Condorcet choose (triple a b c α (α+level l)) u
            (choose (triple a b c α (α+level l)) u) := by
          by_contra h
          exact good (Or.inl h)
        have y : Condorcet choose (triple a b c (α+δ) (α+level l)) u
            (choose (triple a b c (α+δ) (α+level l)) u) := by
          by_contra h
          exact good (Or.inr h)
        have shift : level (l+1) = level l-δ := by simp [level,Nat.cast_add]; ring
        rw [shift]
        exact ladder_step choose a b c ab ac bc α (level l) δ u hu.1 hu.2 (ih lt.le) x y
    exact he (loop m le_rfl)
  have hmid : μ.real middle ≤ 6*(m:ℝ)*η := by
    calc
      _ ≤ ∑ l ∈ Finset.range m, μ.real (broken l) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _l ∈ Finset.range m, 6*η := by
        apply Finset.sum_le_sum
        intro l _
        apply (measureReal_union_le _ _).trans
        linarith [triple_failure μ choose η supp ban a b c ab ac bc α (α+level l),
          triple_failure μ choose η supp ban a b c ab ac bc (α+δ) (α+level l)]
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring
  have hs : μ.real startᶜ = sigmoid (-(m:ℝ)*δ/2) := by
    have ms : MeasurableSet start := meas _ _
    rw [measureReal_compl ms, probReal_univ, show μ.real start = sigmoid (level 0) from
      calibrated_edge_mass μ choose calibrated b c bc _, ← sigmoid_neg]
    congr 1
    simp [level]
    ring
  have he : μ.real endPt = sigmoid (-(m:ℝ)*δ/2) := by
    rw [show μ.real endPt = sigmoid (level m) from calibrated_edge_mass μ choose calibrated b c bc _]
    congr 1
    simp [level]
    ring
  calc
    _ ≤ μ.real (startᶜ ∪ endPt ∪ middle) := measureReal_mono incl
    _ ≤ μ.real (startᶜ ∪ endPt) + μ.real middle := measureReal_union_le _ _
    _ ≤ (μ.real startᶜ + μ.real endPt) + μ.real middle :=
      add_le_add_left (measureReal_union_le _ _) _
    _ ≤ _ := by linarith

end

end WhichStep.Basic.BanInvariance

end

section

/-! ## Optimizing quantitative binary monotonicity

The finite ladder gives the gap-sensitive bound. Calibration and the
quarter-Lipschitz logistic law then remove the dependence on the gap.
-/

namespace WhichStep.Basic.BanInvariance

open MeasureTheory Set Real

noncomputable section

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (choose : (V → ℝ) → Ω → V)
variable (meas : ∀ p, ∀ a, MeasurableSet {u | choose p u = a})
variable (cal : BinaryCalibrated μ choose) (supp : TripleSupported μ choose)
variable (η : ℝ) (ban : TripleBan μ choose η)
variable (a b c : V) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)

include meas cal supp ban ab ac bc in
theorem inversion_gap_bound (η0 : 0 < η) (η1 : η < 1) (α δ : ℝ) (δ0 : 0 < δ) :
    μ.real (edge choose a b α \ edge choose a b (α+δ)) ≤
      8*η + 12*η*log (1/η)/δ := by
  let L := log (1/η)
  have L0 : 0 < L := log_pos ((one_lt_div η0).mpr (by simpa using η1))
  let r := 2*L/δ
  have r0 : 0 ≤ r := div_nonneg (by positivity) δ0.le
  let m := ⌈r⌉₊
  have above : r ≤ (m:ℝ) := Nat.le_ceil r
  have below : (m:ℝ) ≤ r+1 := (Nat.ceil_lt_add_one r0).le
  have mul : 2*L ≤ (m:ℝ)*δ := (div_le_iff₀ δ0).mp above
  have expo : -(m:ℝ)*δ/2 ≤ -L := by linarith
  have logeq : exp (-L) = η := by
    rw [exp_neg, show L = log (1/η) from rfl, exp_log (by positivity)]
    simp
  have last : sigmoid (-(m:ℝ)*δ/2) ≤ η :=
    (Choice.sigmoid_le_exp _).trans (logeq ▸ exp_monotone expo)
  have first : 6*(m:ℝ)*η ≤ 6*(r+1)*η :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left below (by norm_num)) η0.le
  calc
    _ ≤ 6*(m:ℝ)*η + 2*sigmoid (-(m:ℝ)*δ/2) :=
      inversion_ladder_bound μ choose meas cal supp η ban a b c ab ac bc α δ m
    _ ≤ 6*(r+1)*η + 2*η := by linarith
    _ = _ := by dsimp [r,L]; ring

include meas cal supp ban ab ac bc in
/-- Uniform inversion bound with supported triple choices: the mass of
`edge a b α \ edge a b β` for `α < β` is at most `16η + 2√(6η log(1/η))`.
The proof uses the event differences themselves and allows them to overlap
arbitrarily. -/
theorem inversion_uniform_bound (η0 : 0 < η) (η1 : η < 1) (α β : ℝ) (increasing : α < β) :
    μ.real (edge choose a b α \ edge choose a b β) ≤
      16*η + 2*sqrt (6*η*log (1/η)) := by
  let L := log (1/η)
  let r := sqrt (6*η*L)
  have L0 : 0 < L := log_pos ((one_lt_div η0).mpr (by simpa using η1))
  have r0 : 0 < r := sqrt_pos.2 (by positivity)
  let δ := 4*r
  have δ0 : 0 < δ := by unfold δ; positivity
  let M := 8*η+12*η*L/δ
  have M0 : 0 ≤ M := by unfold M; positivity
  have bound : μ.real (edge choose a b α \ edge choose a b β) ≤ 2*M+δ/4 := by
    by_cases wide : δ ≤ β-α
    · have e := inversion_gap_bound μ choose meas cal supp η ban a b c ab ac bc
        η0 η1 α (β-α) (sub_pos.mpr increasing)
      rw [show α+(β-α)=β by ring] at e
      have decreasing : 12*η*L/(β-α) ≤ 12*η*L/δ :=
        div_le_div_of_nonneg_left (by positivity) δ0 wide
      have first : μ.real (edge choose a b α \ edge choose a b β) ≤ M := by
        unfold M
        linarith
      linarith
    · let A := edge choose a b α
      let B := edge choose a b β
      let C := edge choose a b (β+δ)
      have mB : MeasurableSet B := meas _ _
      have mC : MeasurableSet C := meas _ _
      have incl : A \ B ⊆ (A \ C) ∪ (C \ B) := by
        intro u h
        by_cases hc : u ∈ C
        · exact Or.inr ⟨hc,h.2⟩
        · exact Or.inl ⟨h.1,hc⟩
      have gap : δ ≤ (β+δ)-α := by linarith
      have e := inversion_gap_bound μ choose meas cal supp η ban a b c ab ac bc
        η0 η1 α ((β+δ)-α) (lt_of_lt_of_le δ0 gap)
      rw [show α+(β+δ-α)=β+δ by ring] at e
      have decreasing : 12*η*L/(β+δ-α) ≤ 12*η*L/δ :=
        div_le_div_of_nonneg_left (by positivity) δ0 gap
      have first : μ.real (A \ C) ≤ M := by
        change μ.real (A \ C) ≤ _ at e
        unfold M
        linarith
      have second : μ.real (B \ C) ≤ M :=
        inversion_gap_bound μ choose meas cal supp η ban a b c ab ac bc η0 η1 β δ δ0
      have splitC := measureReal_inter_add_sdiff (μ := μ) (s := C) mB
      have splitB := measureReal_inter_add_sdiff (μ := μ) (s := B) mC
      rw [inter_comm C B] at splitC
      have massC : μ.real C = sigmoid (β+δ) := calibrated_edge_mass μ choose cal a b ab _
      have massB : μ.real B = sigmoid β := calibrated_edge_mass μ choose cal a b ab _
      have lip := Architecture.sigmoid_sub_le_of_le (x := β) (y := β+δ) (by linarith)
      have third : μ.real (C \ B) ≤ M+δ/4 := by
        rw [massC] at splitC
        rw [massB] at splitB
        linarith
      calc
        _ ≤ μ.real ((A \ C) ∪ (C \ B)) := measureReal_mono incl
        _ ≤ μ.real (A \ C) + μ.real (C \ B) := measureReal_union_le _ _
        _ ≤ _ := by linarith
  have square : r^2 = 6*η*L := sq_sqrt (by positivity)
  have balance : 24*η*L/δ = r := by
    unfold δ
    apply (div_eq_iff (by positivity)).mpr
    nlinarith
  have arithmetic : 2*M+δ/4 = 16*η+2*r := by
    unfold M
    calc
      _ = 16*η + 24*η*L/δ + r := by unfold δ; ring
      _ = _ := by rw [balance]; ring
  exact bound.trans_eq arithmetic

end

end WhichStep.Basic.BanInvariance

end

section

/-! ## Binary thresholds are differences of a single measurable utility vector -/

noncomputable section

namespace WhichStep.Basic.BanInvariance

open MeasureTheory Set Real

theorem add_of_rational_cuts {a b c : ℝ}
    (edges : ∀ r s : ℚ, (a < r → b < s → c < (r:ℝ)+s) ∧
      (¬a < r → ¬b < s → ¬c < (r:ℝ)+s)) : c = a+b := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨r,r₁,r₂⟩ := exists_rat_btwn (show a<a+(c-a-b)/2 by linarith)
    obtain ⟨s,s₁,s₂⟩ := exists_rat_btwn (show b<b+(c-a-b)/2 by linarith)
    linarith [(edges r s).1 r₁ s₁]
  · by_contra! h
    obtain ⟨r,r₁,r₂⟩ := exists_rat_btwn (show a-(a+b-c)/2<a by linarith)
    obtain ⟨s,s₁,s₂⟩ := exists_rat_btwn (show b-(a+b-c)/2<b by linarith)
    linarith [le_of_not_gt ((edges r s).2 (not_lt_of_gt r₂) (not_lt_of_gt s₂))]

theorem neg_of_rational_cuts {a b : ℝ}
    (h : ∀ r : ℚ, b < -(r:ℝ) ↔ ¬ a < r) : b = -a := by
  apply le_antisymm
  · by_contra! high
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show -b<a by linarith)
    linarith [(h r).2 (not_lt_of_gt hr')]
  · by_contra! low
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show a < -b by linarith)
    exact ((h r).1 (by linarith)) hr

end WhichStep.Basic.BanInvariance

end

end

section

/-! Recover the entire joint law of utility differences from the choice
probabilities of a countable set of multinomial-logit probes.
Only rational lower orthants are used. The fixed anchor's coordinate is
omitted, so it cannot impose a spurious restriction at zero.
-/

noncomputable section

namespace WhichStep.Basic.BanInvariance

open MeasureTheory MeasurableSpace Set Real
open scoped ENNReal
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

abbrev Other (a : V) := {j : V // j≠a}
def diff (a : V) (v : V → ℝ) (j : Other a) := v j.val-v a

def probeLogit (a : V) (t : Other a → ℚ) (j : V) : ℝ :=
  if h : j=a then 0 else -(t ⟨j,h⟩ : ℝ)

def probe (a : V) (t : Other a → ℚ) := Choice.softmax (probeLogit a t)

/-- `i` is a weak winner of `log p + g` on the support of `p`. -/
def Weak (p g : V → ℝ) (i : V) : Prop :=
  Choice.WeakWinnerOn {j | 0 < p j} (fun j => log (p j) + g j) i

theorem weak_probe (a : V) (t : Other a → ℚ) (v : V → ℝ) :
    Weak (probe a t) v a ↔ ∀ j : Other a,diff a v j ≤ (t j:ℝ) := by
  have atBase : probeLogit a t a=0 := by simp [probeLogit]
  constructor
  · intro h j
    have z := h.2 j.val (Choice.softmax_pos _ _)
    simp only [probe,Choice.log_softmax] at z
    rw [atBase,show probeLogit a t j.val= -(t j:ℝ) from dite_eq_right j.property] at z
    unfold diff; linarith
  · intro h; refine ⟨Choice.softmax_pos _ _,fun j _ => ?_⟩
    by_cases b : j=a
    · rw [b]
    · have z := h ⟨j,b⟩
      simp only [diff] at z
      simp only [probe,Choice.log_softmax]
      rw [atBase,show probeLogit a t j= -(t ⟨j,b⟩:ℝ) from dite_eq_right b]
      linarith

private theorem rational_rectangles {I : Type*} [Fintype I] (μ ν : Measure (I → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (eq : ∀ t : I → ℚ, μ (univ.pi fun j => Iic (t j:ℝ))=ν (univ.pi fun j => Iic (t j:ℝ))) :
    μ=ν := by
  let sides : Set (Set ℝ) := ⋃ q : ℚ,{Iic (q:ℝ)}
  have gen : generateFrom sides = (inferInstance : MeasurableSpace ℝ) :=
    Real.borel_eq_generateFrom_Iic_rat.symm
  have span : IsCountablySpanning sides := by
    refine ⟨fun n => Iic (n:ℝ),?_,?_⟩
    · intro n; exact mem_iUnion.mpr ⟨(n:ℚ),by simp⟩
    · ext z; simp only [mem_iUnion,mem_Iic,mem_univ,iff_true]; exact exists_nat_ge z
  apply ext_of_generate_finite (univ.pi '' (univ.pi fun _ : I => sides))
    (generateFrom_eq_pi (fun _ => gen) (fun _ => span)).symm
    (IsPiSystem.pi (fun _ => Real.isPiSystem_Iic_rat)) _ (by simp)
  rintro _ ⟨s,hs,rfl⟩
  have each j : ∃ q : ℚ,s j=Iic (q:ℝ) := by
    obtain ⟨q,hq⟩ := mem_iUnion.mp (hs j trivial)
    exact ⟨q,hq⟩
  choose q hq using each
  simpa only [funext hq] using eq q

/-- If two measurable utility vectors give the same anchor choice masses at
every rational probe, their anchored difference vectors have the same joint
distribution on the full Borel σ-algebra. -/
theorem difference_law (a : V) (μ : Measure Ω) (ν : Measure Ω')
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (g : Ω → V → ℝ) (h : Ω' → V → ℝ)
    (gm : ∀ j,Measurable (fun w => g w j)) (hm : ∀ j,Measurable (fun w => h w j))
    (same : ∀ t, μ {w | Weak (probe a t) (g w) a}=ν {w | Weak (probe a t) (h w) a}) :
    μ.map (fun w => diff a (g w))=ν.map (fun w => diff a (h w)) := by
  have mg : Measurable (fun w => diff a (g w)) := measurable_pi_iff.mpr (fun j => (gm j.val).sub (gm a))
  have mh : Measurable (fun w => diff a (h w)) := measurable_pi_iff.mpr (fun j => (hm j.val).sub (hm a))
  let := (Measure.isProbabilityMeasure_map_iff mg.aemeasurable).mpr (inferInstance : IsProbabilityMeasure μ)
  let := (Measure.isProbabilityMeasure_map_iff mh.aemeasurable).mpr (inferInstance : IsProbabilityMeasure ν)
  apply rational_rectangles
  intro t
  have box : MeasurableSet (univ.pi fun j : Other a => Iic (t j:ℝ)) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Iic)
  rw [Measure.map_apply mg box,Measure.map_apply mh box]
  convert! same t using 2
  · ext w; simpa only [mem_preimage,mem_univ_pi,mem_Iic,mem_ofPred_eq] using (weak_probe a t (g w)).symm
  · ext w; simpa only [mem_preimage,mem_univ_pi,mem_Iic,mem_ofPred_eq] using (weak_probe a t (h w)).symm

omit [Nonempty V] in
/-- At a fixed normalized input, pairwise atomless utility differences make
a weak maximum unique almost surely, including when the input masks tokens. -/
theorem winner_iff_weak (μ : Measure Ω) (g : Ω → V → ℝ) (p : V → ℝ) (choice : Ω → V)
    (rep : ∀ᵐ w ∂μ,Weak p (g w) (choice w))
    (atomless : ∀ i j,i≠j → ∀ d : ℝ,μ {w | g w i-g w j=d}=0) :
    ∀ᵐ w ∂μ,∀ i,choice w=i ↔ Weak p (g w) i := by
  have distinct : ∀ i j,∀ᵐ w ∂μ,i≠j →
      g w i-g w j≠log (p j)-log (p i) := by
    intro i j
    by_cases ne : i=j
    · exact .of_forall fun _ h => False.elim (h ne)
    · have safe : ∀ᵐ w ∂μ,g w i-g w j≠log (p j)-log (p i) := by
        rw [ae_iff]; simpa using atomless i j ne (log (p j)-log (p i))
      exact safe.mono fun _ h _ => h
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (distinct i)),rep] with w tie good
  intro i
  constructor
  · rintro rfl; exact good
  · intro h; by_contra ne
    apply tie _ _ ne
    linarith [h.2 _ good.1,good.2 _ h.1]

def restore (a : V) (z : Other a → ℝ) (j : V) : ℝ := if h : j=a then 0 else z ⟨j,h⟩

omit [Fintype V] [Nonempty V] in
private theorem restore_diff (a : V) (v : V → ℝ) (j : V) :
    restore a (diff a v) j = v j-v a := by
  by_cases h : j=a <;> simp [restore,diff,h]

omit [Fintype V] [Nonempty V] in
private theorem weak_diff (a : V) (p g : V → ℝ) (i : V) :
    Weak p (restore a (diff a g)) i ↔ Weak p g i := by
  simp only [Weak,restore_diff]
  constructor <;> intro h <;> refine ⟨h.1,fun j hj => ?_⟩ <;> linarith [h.2 j hj]

omit [Nonempty V] in
private theorem weak_measurable (a : V) (p : V → ℝ) (i : V) :
    MeasurableSet {z : Other a → ℝ | Weak p (restore a z) i} := by
  have coord j : Measurable (fun z => restore a z j) := by
    by_cases h : j=a <;> simp only [restore,h,dite_true,dite_false] <;> fun_prop
  by_cases hi : 0<p i
  · simp only [Weak,Choice.WeakWinnerOn,mem_ofPred_eq,hi,true_and,ofPred_forall]; apply MeasurableSet.iInter; intro j
    apply MeasurableSet.iInter; intro _
    exact measurableSet_le (measurable_const.add (coord j)) (measurable_const.add (coord i))
  · simp [Weak,Choice.WeakWinnerOn,hi]

/-- Finite-dimensional equivalence of arbitrary masked choices from equality
of the rational probe masses. No probability independence between calls is
assumed; every call on one side uses the very same utility vector. -/
theorem same_cylinders {I : Type*} [Fintype I] (a : V) (μ : Measure Ω) (ν : Measure Ω')
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (g : Ω → V → ℝ) (h : Ω' → V → ℝ)
    (gm : ∀ j,Measurable (fun w => g w j)) (hm : ∀ j,Measurable (fun w => h w j))
    (probes : ∀ t, μ {w | Weak (probe a t) (g w) a}=ν {w | Weak (probe a t) (h w) a})
    (p : I → V → ℝ) (target : I → V) (s : I → Ω → V) (r : I → Ω' → V)
    (repS : ∀ k,∀ᵐ w ∂μ,s k w=target k ↔ Weak (p k) (g w) (target k))
    (repR : ∀ k,∀ᵐ w ∂ν,r k w=target k ↔ Weak (p k) (h w) (target k)) :
    μ {w | ∀ k,s k w=target k}=ν {w | ∀ k,r k w=target k} := by
  let E : Set (Other a → ℝ) := {z | ∀ k,Weak (p k) (restore a z) (target k)}
  have em : MeasurableSet E := by
    simp only [E,ofPred_forall]; exact MeasurableSet.iInter fun k => weak_measurable a _ _
  have mg : Measurable (fun w => diff a (g w)) := measurable_pi_iff.mpr (fun j => (gm j.val).sub (gm a))
  have mh : Measurable (fun w => diff a (h w)) := measurable_pi_iff.mpr (fun j => (hm j.val).sub (hm a))
  have eq := congrArg (fun P : Measure (Other a → ℝ) => P E) (difference_law a μ ν g h gm hm probes)
  simp only [Measure.map_apply mg em,Measure.map_apply mh em] at eq
  apply Eq.trans _ (eq.trans _)
  · apply measure_congr; filter_upwards [ae_all_iff.mpr repS] with w hw
    exact forall_congr' (fun k => (hw k).trans (weak_diff a _ _ _).symm)
  · apply measure_congr; filter_upwards [ae_all_iff.mpr repR] with w hw
    exact forall_congr' (fun k => (weak_diff a _ _ _).trans (hw k).symm)

end WhichStep.Basic.BanInvariance

end

end

section

/-! The rational-orthant identification theorem specialized to Gumbel-max
sampling: logit probe probabilities determine the joint law of utility
differences.
-/

noncomputable section

open WhichStep.Basic.Probability (IsProbVec IsRowStochastic)
namespace WhichStep.Basic.BanInvariance

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Independent exponential clocks give the reference standard Gumbels. -/
def utility (x : Fin (n+1) → ℝ) (i : Fin (n+1)) := -log (x i)

theorem gumbel_weak (p : Fin (n+1) → ℝ) (hp : IsProbVec p) :
    ∀ᵐ x ∂Sampling.clocks (Fin (n+1)),∀ i,Sampling.draw p x=i ↔ Weak p (utility x) i := by
  filter_upwards [Sampling.clocks_positive (V:=Fin (n+1)),Sampling.ae_unique_winner p hp] with x hx hw
  obtain ⟨k,hk,_⟩ := hw
  have H := (Sampling.winner_iff_gumbel p hp.1 k x hx).mp hk
  rw [Sampling.draw_respects p x k H]
  intro i; constructor
  · rintro rfl; refine ⟨H.1,fun j hj => ?_⟩
    by_cases ne : j=k
    · rw [ne]
    · simpa only [utility,←sub_eq_add_neg] using (H.2 j ne hj).le
  · intro hi; by_contra ne
    have := hi.2 k H.1
    simp only [utility,←sub_eq_add_neg] at this
    exact (H.2 i (Ne.symm ne) hi.1).not_ge this

theorem gumbel_probe (a : Fin (n+1)) (t : Other a → ℚ) :
    (Sampling.clocks (Fin (n+1))).real {x | Weak (probe a t) (utility x) a} = probe a t a := by
  have valid : IsProbVec (probe a t) :=
    Choice.isProbVec_softmax _
  apply Eq.trans _ (Sampling.draw_law (probe a t) valid a)
  apply measureReal_congr
  filter_upwards [gumbel_weak (probe a t) valid] with x h using (h a).symm

private theorem probes_equal (a : Fin (n+1)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : Ω → Fin (n+1) → ℝ)
    (probes : ∀ t,μ.real {w | Weak (probe a t) (g w) a}=probe a t a) (t : Other a → ℚ) :
    μ {w | Weak (probe a t) (g w) a} =
      (Sampling.clocks (Fin (n+1))) {x | Weak (probe a t) (utility x) a} :=
  (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    ((probes t).trans (gumbel_probe a t).symm)

/-- Joint agreement on any prescribed finite family of inputs, allowing
zero coordinates. Replicating a request uses the same underlying utility
draw as all its other appearances. -/
theorem gumbel_cylinders {I : Type*} [Fintype I] (a : Fin (n+1)) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (g : Ω → Fin (n+1) → ℝ)
    (gm : ∀ j,Measurable (fun w => g w j))
    (probes : ∀ t,μ.real {w | Weak (probe a t) (g w) a}=probe a t a)
    (p : I → Fin (n+1) → ℝ) (nonneg : IsRowStochastic p)
    (target : I → Fin (n+1)) (choice : I → Ω → Fin (n+1))
    (rep : ∀ k,∀ᵐ w ∂μ,choice k w=target k ↔ Weak (p k) (g w) (target k)) :
    μ {w | ∀ k,choice k w=target k} =
      (Sampling.clocks (Fin (n+1))) {x | ∀ k,Sampling.draw (p k) x=target k} := by
  have mass : ∀ k,∑ i,p k i=1 := nonneg.sum_eq_one
  replace nonneg : ∀ k i,0≤p k i := nonneg.nonneg
  exact same_cylinders a μ _ g utility gm (fun _ => by unfold utility; fun_prop) (probes_equal a μ g probes)
    p target choice (fun k => Sampling.draw (p k)) rep
    (fun k => (gumbel_weak (p k) ⟨(nonneg k), (mass k)⟩).mono fun _ h => h (target k))

end WhichStep.Basic.BanInvariance

end

end

section

/-! ## Ban invariance on a countable log-odds grid -/

namespace WhichStep.Basic.BanInvariance

open Probability (IsProbVec)
open Choice (maskedSoftmax maskedSoftmax_denom_pos)
open MeasureTheory Set Real
open scoped BigOperators

noncomputable section

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- A row has grid odds when normalized positive coordinates have all
pairwise log-ratios in the additive subgroup. -/
def GridOdds (D : AddSubgroup ℝ) (p : V → ℝ) : Prop :=
  ∀ i j, 0 < p i → 0 < p j → log (p j) - log (p i) ∈ D

/-- Only bans down to pairs of positive grid coordinates are used. -/
def PairBans (D : AddSubgroup ℝ) (μ : Measure Ω) (choose : (V → ℝ) → Ω → V) : Prop :=
  ∀ p, IsProbVec p → GridOdds D p → ∀ i j, i ≠ j → 0 < p i → 0 < p j →
    ∀ᵐ u ∂μ, choose p u ∈ ({i,j} : Finset V) → choose (restrictLaw p {i,j}) u = choose p u

/-- A sampler keeps to the positive support of each admissible grid row. -/
def GridSupport (D : AddSubgroup ℝ) (μ : Measure Ω) (choose : (V → ℝ) → Ω → V) : Prop :=
  ∀ p, IsProbVec p → GridOdds D p → ∀ᵐ u ∂μ, 0 < p (choose p u)

/-- The only calibration needed for pairwise transitivity and thresholds. -/
def BinaryCalibration (D : AddSubgroup ℝ) (μ : Measure Ω) (choose : (V → ℝ) → Ω → V) : Prop :=
  ∀ i j, i ≠ j → ∀ d ∈ D, μ.real (edge choose i j d) = sigmoid d

omit [MeasurableSpace V] [MeasurableSingletonClass V] [Fintype V] in
private theorem maskedSoftmax_grid (D : AddSubgroup ℝ) (x : V → ℝ) {S : Finset V}
    (ne : S.Nonempty) (hx : ∀ i ∈ S, x i ∈ D) : GridOdds D (maskedSoftmax S x) := by
  intro i j hi hj
  have hiS : i ∈ S := by by_contra hn; simp [maskedSoftmax,hn] at hi
  have hjS : j ∈ S := by by_contra hn; simp [maskedSoftmax,hn] at hj
  have den := maskedSoftmax_denom_pos x ne
  simp only [maskedSoftmax, hiS, hjS, ite_true, log_div (exp_pos _).ne' den.ne', log_exp, sub_sub_sub_cancel_right]
  exact D.sub_mem (hx j hjS) (hx i hiS)

omit [MeasurableSpace V] [MeasurableSingletonClass V] [Fintype V] in
private theorem binary_grid (D : AddSubgroup ℝ) {i j : V} (ne : i ≠ j)
    {d : ℝ} (hd : d ∈ D) : GridOdds D (binary i j d) := by
  let x (a : V) : ℝ := if a = j then d else 0
  have eq : binary i j d = maskedSoftmax {i,j} x := by
    funext a
    by_cases hi : a = i <;> by_cases hj : a = j
    · exact (ne (hi.symm.trans hj)).elim
    · subst a
      simp [binary,maskedSoftmax,x,ne]
    · subst a
      simp [binary,maskedSoftmax,x,ne,ne.symm]
    · simp [binary,maskedSoftmax,hi,hj]
  rw [eq]
  exact maskedSoftmax_grid D x (by simp) (fun a _ => by by_cases h : a=j <;> simp [x,h,hd])

omit [MeasurableSpace V] [MeasurableSingletonClass V] [IsProbabilityMeasure μ] in
private theorem two_way_consistent (D : AddSubgroup ℝ) {choose : (V → ℝ) → Ω → V}
    (ban : PairBans D μ choose) {p : V → ℝ} (valid : IsProbVec p) (grid : GridOdds D p)
    {i j : V} (ne : i ≠ j) (pi : 0 < p i) (pj : 0 < p j) {d : ℝ} (odds : p j = exp d*p i) :
    ∀ᵐ u ∂μ, (choose p u=i → u ∉ edge choose i j d) ∧ (choose p u=j → u ∈ edge choose i j d) := by
  have hb := ban p valid grid i j ne pi pj
  rw [binary_restriction ne pi odds] at hb
  filter_upwards [hb] with u hu
  constructor
  · intro eq hj
    exact ne (eq.symm.trans ((hu (by simp [eq])).symm.trans hj))
  · intro eq
    exact (hu (by simp [eq])).trans eq

omit [MeasurableSpace V] [MeasurableSingletonClass V] [IsProbabilityMeasure μ] in
private theorem reverse_grid (D : AddSubgroup ℝ) {choose : (V → ℝ) → Ω → V}
    (supp : GridSupport D μ choose) {i j : V} (ne : i ≠ j) (d : ℝ) (hd : d ∈ D) :
    ∀ᵐ u ∂μ, u ∈ edge choose j i (-d) ↔ u ∉ edge choose i j d := by
  have flip : binary j i (-d) = binary i j d := by
    funext k
    simp only [binary, exp_neg]
    by_cases ki : k=i <;> by_cases kj : k=j <;> simp [ki,kj] <;> field_simp <;> ring_nf
  filter_upwards [supp _ (binary_valid i j d) (binary_grid D ne hd)] with u hu
  simp only [edge, flip, mem_ofPred_eq]
  let k := choose (binary i j d) u
  change k=i ↔ k≠j
  by_cases ki : k=i
  · simp [ki,ne]
  by_cases kj : k=j
  · simp [kj,ne.symm]
  change 0 < binary i j d k at hu
  simp [binary,ki,kj] at hu

omit [MeasurableSpace V] [MeasurableSingletonClass V] [IsProbabilityMeasure μ] in
private theorem grid_triangle (D : AddSubgroup ℝ) {choose : (V → ℝ) → Ω → V}
    (supp : GridSupport D μ choose) (ban : PairBans D μ choose) {i j k : V}
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) {a b : ℝ} (ha : a ∈ D) (hb : b ∈ D) :
    ∀ᵐ u ∂μ, (u ∈ edge choose i j a → u ∈ edge choose j k b → u ∈ edge choose i k (a+b)) ∧
      (u ∉ edge choose i j a → u ∉ edge choose j k b → u ∉ edge choose i k (a+b)) := by
  let x (t : V) : ℝ := if t = k then a+b else if t = j then a else 0
  let S := ({i,j,k} : Finset V)
  let p := maskedSoftmax S x
  have ne : S.Nonempty := by simp [S]
  have valid := Choice.isProbVec_maskedSoftmax x ne
  have grid := maskedSoftmax_grid D x ne (fun t _ => by
    by_cases tk : t=k <;> by_cases tj : t=j <;> simp [x,tk,tj,jk,ha,D.add_mem ha hb])
  let Z := ∑ t ∈ S, exp (x t)
  have pos : 0 < Z := maskedSoftmax_denom_pos x ne
  have pi : p i = 1 / Z := by simp [p,maskedSoftmax,S,x,ij,ik,Z]
  have pj : p j = exp a / Z := by simp [p,maskedSoftmax,S,x,jk,Z]
  have pk : p k = exp (a+b) / Z := by simp [p,maskedSoftmax,S,x,Z]
  have hi : 0 < p i := by rw [pi]; positivity
  have hj : 0 < p j := by rw [pj]; positivity
  have hk : 0 < p k := by rw [pk]; positivity
  have c1 := two_way_consistent D ban (p := p) valid grid ij hi hj (d := a) (by rw [pi,pj]; ring)
  have c2 := two_way_consistent D ban (p := p) valid grid jk hj hk (d := b) (by rw [pj,pk,exp_add]; ring)
  have c3 := two_way_consistent D ban (p := p) valid grid ik hi hk (d := a+b) (by rw [pi,pk]; ring)
  filter_upwards [supp p valid grid,c1,c2,c3] with u hs h1 h2 h3
  by_cases ci : choose p u = i
  · exact ⟨fun e => (h1.1 ci e).elim, fun _ _ => h3.1 ci⟩
  by_cases cj : choose p u = j
  · exact ⟨fun _ e => (h2.1 cj e).elim, fun e => (e (h1.2 cj)).elim⟩
  by_cases ck : choose p u = k
  · exact ⟨fun _ _ => h3.2 ck, fun _ e => (e (h2.2 ck)).elim⟩
  simp [p,maskedSoftmax,S,ci,cj,ck] at hs

/-- A calibrated grid and pair bans suffice to synchronize all tested
menus with one additive random utility. -/
structure GridData (D : AddSubgroup ℝ) (μ : Measure Ω) (choose : (V → ℝ) → Ω → V) : Prop where
  size : 3 ≤ Fintype.card V
  rat : ∀ r : ℚ, (r:ℝ) ∈ D
  meas : ∀ p, Measurable (choose p)
  supp : GridSupport D μ choose
  calib : BinaryCalibration D μ choose
  ban : PairBans D μ choose

def gridGap (choose : (V → ℝ) → Ω → V) (i j : V) :=
  threshold (strictEnvelope (edge choose i j))

private theorem grid_nested {D : AddSubgroup ℝ} {choose : (V → ℝ) → Ω → V}
    (data : GridData D μ choose) {i j : V} (ij : i ≠ j) :
    ∀ a ∈ D, ∀ b ∈ D, a < b → ∀ᵐ u ∂μ, u ∈ edge choose i j a → u ∈ edge choose i j b := by
  have small : ({i,j} : Finset V).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_pair ij,Finset.card_univ]
    have size := data.size
    omega
  obtain ⟨k,_,outside⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  have jk : j ≠ k := fun e => outside (by simp [e])
  have ik : i ≠ k := fun e => outside (by simp [e])
  intro a ha b hb lt
  exact no_reversal_grid D (fun _ => data.meas _ (measurableSet_singleton k)) (data.calib j k jk)
    (fun _ hr _ ht => grid_triangle D data.supp data.ban ij jk ik hr ht) ha hb lt

private theorem grid_gap_spec {D : AddSubgroup ℝ} {choose : (V → ℝ) → Ω → V}
    (data : GridData D μ choose) {i j : V} (ij : i ≠ j) (x : ℝ) (hx : x ∈ D) :
    ∀ᵐ u ∂μ, gridGap choose i j u ≠ x ∧ (u ∈ edge choose i j x ↔ gridGap choose i j u < x) :=
  grid_threshold_spec D data.rat _ (fun _ => data.meas _ (measurableSet_singleton j))
    (grid_nested data ij) (data.calib i j ij) x hx

private theorem grid_gap_add {D : AddSubgroup ℝ} {choose : (V → ℝ) → Ω → V}
    (data : GridData D μ choose) {i j k : V} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    ∀ᵐ u ∂μ, gridGap choose i k u = gridGap choose i j u + gridGap choose j k u := by
  have each (r s : ℚ) : ∀ᵐ u ∂μ,
      (gridGap choose i j u < r → gridGap choose j k u < s → gridGap choose i k u < (r:ℝ)+s) ∧
      (¬gridGap choose i j u < r → ¬gridGap choose j k u < s → ¬gridGap choose i k u < (r:ℝ)+s) := by
    filter_upwards [grid_gap_spec data ij r (data.rat r), grid_gap_spec data jk s (data.rat s),
      grid_gap_spec data ik ((r:ℝ)+s) (D.add_mem (data.rat r) (data.rat s)),
      grid_triangle D data.supp data.ban ij jk ik (data.rat r) (data.rat s)] with u h1 h2 h3 ht
    simpa only [← h1.2,← h2.2,← h3.2] using ht
  filter_upwards [ae_all_iff.mpr (fun r => ae_all_iff.mpr (each r))] with u h using add_of_rational_cuts h

private theorem gap_rev {D : AddSubgroup ℝ} {choose : (V → ℝ) → Ω → V}
    (data : GridData D μ choose) {i j : V} (ij : i ≠ j) :
    ∀ᵐ u ∂μ, gridGap choose j i u = -gridGap choose i j u := by
  have each (r : ℚ) : ∀ᵐ u ∂μ, gridGap choose j i u < -(r:ℝ) ↔ ¬gridGap choose i j u < r := by
    filter_upwards [grid_gap_spec data ij r (data.rat r),
      grid_gap_spec data ij.symm (-(r:ℝ)) (D.neg_mem (data.rat r)),
      reverse_grid D data.supp ij r (data.rat r)] with u h1 h2 h
    rw [← h1.2,← h2.2,h]
  filter_upwards [ae_all_iff.mpr each] with u h using neg_of_rational_cuts h

/-- A canonical utility vector assembled from the binary thresholds. -/
def gridUtility (choose : (V → ℝ) → Ω → V) (a : V) (u : Ω) (i : V) :=
  if i=a then 0 else -gridGap choose a i u

omit [IsProbabilityMeasure μ] in
private theorem utility_measurable {D : AddSubgroup ℝ} {choose : (V → ℝ) → Ω → V}
    (data : GridData D μ choose) (a i : V) : Measurable (fun u => gridUtility choose a u i) := by
  by_cases hi : i = a
  · simp [gridUtility,hi]
  · simp only [gridUtility,hi,ite_false]
    exact (measurable_threshold _ (measurable_envelope _ (fun r => data.meas _ (measurableSet_singleton i)))).neg

private theorem gap_is_difference {D : AddSubgroup ℝ} {choose : (V → ℝ) → Ω → V}
    (data : GridData D μ choose) (a : V) {i j : V} (ij : i ≠ j) :
    ∀ᵐ u ∂μ, gridGap choose i j u = gridUtility choose a u i - gridUtility choose a u j := by
  by_cases ai : a=i
  · subst i; simp [gridUtility,ij.symm]
  by_cases aj : a=j
  · subst j
    simpa [gridUtility,Ne.symm ai] using gap_rev data ai
  filter_upwards [grid_gap_add data ai ij aj] with u h
  simp only [gridUtility,Ne.symm ai,Ne.symm aj,ite_false]
  linarith

/-- The pair bans identify the unique winning utility at every specified
grid row, including boundary rows. -/
theorem grid_winner {D : AddSubgroup ℝ} {choose : (V → ℝ) → Ω → V}
    (data : GridData D μ choose) (a : V) {p : V → ℝ} (valid : IsProbVec p) (grid : GridOdds D p) :
    ∀ᵐ u ∂μ, ∀ i, choose p u=i ↔ Weak p (gridUtility choose a u) i := by
  have each (i j : V) : ∀ᵐ u ∂μ, choose p u=i → 0<p i → 0<p j →
      log (p j)+gridUtility choose a u j ≤ log (p i)+gridUtility choose a u i := by
    by_cases ij : i=j
    · subst j; simp
    by_cases hi : 0<p i
    · by_cases hj : 0<p j
      · let d := log (p j) - log (p i)
        have odds : p j = exp d*p i := by simp [d,exp_sub,exp_log hi,exp_log hj,hi.ne']
        filter_upwards [two_way_consistent D data.ban valid grid ij hi hj odds,
          grid_gap_spec data ij d (grid i j hi hj), gap_is_difference data a ij] with u con cut diff choice _ _
        have le := le_of_not_gt (fun h => con.1 choice (cut.2.mpr h))
        dsimp [d] at le
        linarith
      · simp [hj]
    · simp [hi]
  have hw : ∀ᵐ u ∂μ, Weak p (gridUtility choose a u) (choose p u) := by
    filter_upwards [data.supp p valid grid,ae_all_iff.mpr (fun i => ae_all_iff.mpr (each i))] with u hs h
    exact ⟨hs,fun j hj => h (choose p u) j rfl hs hj⟩
  apply winner_iff_weak μ _ p (choose p) hw
  intro i j ij d
  have h := grid_threshold_no_tie D data.rat _ (fun _ => data.meas _ (measurableSet_singleton j))
    (grid_nested data ij) (data.calib i j ij) d
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [h,gap_is_difference data a ij] with u hu he
  exact fun eq => hu (he.trans eq)

private theorem probe_gridOdds {n : ℕ} {D : AddSubgroup ℝ} (rat : ∀ r : ℚ, (r:ℝ) ∈ D)
    (a : Fin (n+3)) (t : Other a → ℚ) : GridOdds D (probe a t) := by
  intro i j _ _
  simp only [probe, Choice.log_softmax, sub_sub_sub_cancel_right]
  apply D.sub_mem
  all_goals
    unfold probeLogit
    split
    · exact D.zero_mem
    · exact D.neg_mem (rat _)

/-- The sparse grid already identifies the entire finite paired response
law on admissible rows, using only the rational interior probes for the
joint law of utility differences. -/
theorem ban_identifies_sampler_on_grid {n : ℕ} {I : Type*} [Fintype I] {D : AddSubgroup ℝ}
    {choose : (Fin (n+3) → ℝ) → Ω → Fin (n+3)} (data : GridData D μ choose)
    (a : Fin (n+3))
    (probes : ∀ t : Other a → ℚ, μ.real {u | choose (probe a t) u = a} = probe a t a)
    (p : I → Fin (n+3) → ℝ) (valid : ∀ k, IsProbVec (p k)) (grid : ∀ k, GridOdds D (p k))
    (target : I → Fin (n+3)) :
    μ {u | ∀ k, choose (p k) u = target k} =
      (Sampling.clocks (Fin (n+3))) {z | ∀ k, Sampling.draw (p k) z = target k} := by
  apply gumbel_cylinders a μ (gridUtility choose a) (utility_measurable data a) _
    p (.mk (fun k => (valid k).1) (fun k => (valid k).2)) target (fun k => choose (p k))
  · intro k
    exact (grid_winner data a (valid k) (grid k)).mono (fun _ h => h (target k))
  · intro t
    have vp : IsProbVec (probe a t) :=
      Choice.isProbVec_softmax _
    have gp := probe_gridOdds data.rat a t
    rw [← probes t]
    apply measureReal_congr
    filter_upwards [grid_winner data a vp gp] with u h using (h a).symm

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- Every valid grid-odds row is a softmax over a finite menu of grid logits. -/
theorem gridOdds_representation (D : AddSubgroup ℝ) (p : V → ℝ) (valid : IsProbVec p) (grid : GridOdds D p) :
    ∃ x : V → D, ∃ S : Finset V, S.Nonempty ∧ p = maskedSoftmax S (fun i => (x i : ℝ)) := by
  obtain ⟨a,pa⟩ : ∃ a, 0 < p a := by
    by_contra! hn
    have hz (i : V) : p i = 0 := le_antisymm (hn i) (valid.1 i)
    have mass := valid.2
    simp [hz] at mass
  let S := (Finset.univ : Finset V).filter (fun i => 0 < p i)
  have smem (i : V) : i ∈ S ↔ 0 < p i := by simp [S]
  let x (i : V) : D := if hp : 0 < p i then ⟨log (p i)-log (p a), grid a i pa hp⟩ else 0
  refine ⟨x,S,⟨a,(smem a).mpr pa⟩,?_⟩
  have exp_eq (i : V) (hi : i ∈ S) : exp (x i : ℝ) = p i / p a := by
    have hi' := (smem i).mp hi
    simp [x,hi',exp_sub,exp_log hi',exp_log pa]
  have mass : ∑ i ∈ S, p i = 1 := by
    rw [← valid.2, show S = (Finset.univ : Finset V).filter (fun j => 0 < p j) from rfl,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : 0 < p j
    · simp [h]
    · have hz := le_antisymm (le_of_not_gt h) (valid.1 j)
      simp [hz]
  have denom : (∑ i ∈ S, exp (x i : ℝ)) = 1/p a := by
    calc
      _ = ∑ i ∈ S, p i/p a := Finset.sum_congr rfl exp_eq
      _ = _ := by rw [← Finset.sum_div,mass]
  funext i
  rw [maskedSoftmax,denom]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi,exp_eq i hi]
    field_simp
  · rw [ite_eq_right hi]
    exact le_antisymm (le_of_not_gt (fun h => hi ((smem i).mpr h))) (valid.1 i)

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- If the additive log-odds subgroup is countable, so is the class of
valid input laws on which the ban assumption is made. -/
theorem gridOdds_countable (D : AddSubgroup ℝ) [Countable D] :
    {p : V → ℝ | IsProbVec p ∧ GridOdds D p}.Countable := by
  let rows (x : (V → D) × Finset V) := maskedSoftmax x.2 (fun i => (x.1 i : ℝ))
  apply (Set.countable_range rows).mono
  intro p hp
  obtain ⟨x,S,_,he⟩ := gridOdds_representation D p hp.1 hp.2
  exact ⟨(x,S),he.symm⟩

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- Exactness can itself be restricted to the countable input family. -/
def ExactOnGrid (D : AddSubgroup ℝ) (μ : Measure Ω) (choose : (V → ℝ) → Ω → V) : Prop :=
  ∀ p, IsProbVec p → GridOdds D p → ∀ i, μ.real {u | choose p u = i} = p i

omit [MeasurableSingletonClass V] in
theorem gridData_of_exactOnGrid {D : AddSubgroup ℝ} {choose : (V → ℝ) → Ω → V}
    (size : 3 ≤ Fintype.card V) (rat : ∀ r : ℚ, (r:ℝ) ∈ D)
    (meas : ∀ p, Measurable (choose p)) (exactLaw : ExactOnGrid D μ choose)
    (ban : PairBans D μ choose) : GridData D μ choose := by
  refine ⟨size,rat,meas,?_,?_,ban⟩
  · intro p vp gp
    have each (i : V) : ∀ᵐ u ∂μ, choose p u=i → 0 < p i := by
      by_cases ht : 0 < p i
      · exact ae_of_all _ fun _ _ => ht
      · have mass := (exactLaw p vp gp i).trans (le_antisymm (le_of_not_gt ht) (vp.1 i))
        have z := (measureReal_eq_zero_iff (μ := μ) (s := {u | choose p u=i})).mp mass
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp z] with u hu he
        exact (hu he).elim
    filter_upwards [ae_all_iff.mpr each] with u hu using hu (choose p u) rfl
  · intro i j ij d hd
    rw [edge,exactLaw _ (binary_valid ..) (binary_grid D ij hd)]
    simp only [binary,Ne.symm ij,ite_false,ite_true,zero_add,sigmoid_def,exp_neg]
    field_simp
    ring

/-- An exact sampler on the countable menu family is Gumbel-equivalent
on every admitted finite response family under the restricted pair bans. -/
theorem exact_grid_ban_identifies_sampler {n : ℕ} {I : Type*} [Fintype I] {D : AddSubgroup ℝ}
    {choose : (Fin (n+3) → ℝ) → Ω → Fin (n+3)}
    (rat : ∀ r : ℚ, (r:ℝ) ∈ D) (meas : ∀ p, Measurable (choose p))
    (exactLaw : ExactOnGrid D μ choose) (ban : PairBans D μ choose)
    (a : Fin (n+3)) (p : I → Fin (n+3) → ℝ) (valid : ∀ k, IsProbVec (p k))
    (grid : ∀ k, GridOdds D (p k)) (target : I → Fin (n+3)) :
    μ {u | ∀ k, choose (p k) u = target k} =
      (Sampling.clocks (Fin (n+3))) {z | ∀ k, Sampling.draw (p k) z = target k} := by
  have model := gridData_of_exactOnGrid (by simp : 3 ≤ Fintype.card (Fin (n+3))) rat meas exactLaw ban
  refine ban_identifies_sampler_on_grid model a (fun t => ?_) p valid grid target
  exact exactLaw _ (Choice.isProbVec_softmax _) (probe_gridOdds rat a t) a

omit [MeasurableSpace V] [MeasurableSingletonClass V] [IsProbabilityMeasure μ] in
/-- An exact sampler on the full simplex is exact on every log-odds grid. -/
theorem Exact.exactOnGrid {choose : (V → ℝ) → Ω → V} (exactLaw : Exact μ choose)
    (D : AddSubgroup ℝ) : ExactOnGrid D μ choose :=
  fun p valid _ i => exactLaw p valid i

omit [MeasurableSpace V] [MeasurableSingletonClass V] [IsProbabilityMeasure μ] in
/-- Full ban invariance contains the pair bans of every log-odds grid. -/
theorem BanInvariant.pairBans {choose : (V → ℝ) → Ω → V} (ban : BanInvariant μ choose)
    (D : AddSubgroup ℝ) : PairBans D μ choose := by
  intro p valid _ i j ij pi pj
  exact ban p valid {i, j} (by rw [Finset.sum_pair ij]; linarith)

omit [MeasurableSpace V] [MeasurableSingletonClass V] [Fintype V] [DecidableEq V] in
/-- Every vector has its log-odds on the full grid `⊤`. -/
theorem gridOdds_top (p : V → ℝ) : GridOdds ⊤ p := fun _ _ _ _ => AddSubgroup.mem_top _

/-- Equality of every joint output atom on a finite family of normalized
inputs, including masks and repeated requests, with the same Gumbel clocks. This is
the full-grid case `D = ⊤` of `exact_grid_ban_identifies_sampler`. -/
theorem ban_identifies_sampler {n : ℕ} {I : Type*} [Fintype I]
    {choose : (Fin (n+3) → ℝ) → Ω → Fin (n+3)} (meas : ∀ p, Measurable (choose p))
    (exactLaw : Exact μ choose) (ban : BanInvariant μ choose)
    (a : Fin (n+3)) (p : I → Fin (n+3) → ℝ) (valid : ∀ k, IsProbVec (p k)) (target : I → Fin (n+3)) :
    μ {u | ∀ k,choose (p k) u=target k} =
      (Sampling.clocks (Fin (n+3))) {x | ∀ k,Sampling.draw (p k) x=target k} :=
  exact_grid_ban_identifies_sampler (D := ⊤) (fun _ => AddSubgroup.mem_top _) meas
    (exactLaw.exactOnGrid ⊤) (ban.pairBans ⊤) a p valid (fun k => gridOdds_top (p k)) target

end

end WhichStep.Basic.BanInvariance

end

section

/-! ## Finitely many approximate conditions force the joint law nearly

This section proves `NearlyGumbel`: for two laws on at least three tokens and every tolerance there are
finitely many laws and an error such that a sampler with at most this error at these laws has nearly
the joint law of Gumbel-max for the two laws.

The proof is by compactness. Take a countable group of real numbers with the rational numbers and
the log-odds of the two laws (`exists_countable_grid`). There are countably many laws with log-odds
in it. The answers to all of them form a point of a compact space, so samplers with smaller and
smaller errors have a limit point (`exists_limit_law`). Every condition concerns at most two answers
and passes to the limit. The limit is exact and keeps its answers under removal on the whole grid,
so it has the joint law of Gumbel-max.
-/

namespace WhichStep.Basic.BanInvariance

open Filter MeasureTheory Set
open scoped Topology
open Probability (IsProbVec isProbVec_restrictLaw totalVariation)
open Sampling (draw_respects raceTable raceTable_eq_sharedNoiseTable sharedNoiseTable)

universe u

/-- Some countable additive group of real numbers contains the rational numbers and any finitely
many given numbers. -/
theorem exists_countable_grid {ι : Type*} [Finite ι] (v : ι → ℝ) :
    ∃ D : AddSubgroup ℝ, Countable D ∧ (∀ r : ℚ, (r : ℝ) ∈ D) ∧ ∀ i, v i ∈ D := by
  let w : Option ι → ℝ := fun o => o.elim 1 v
  let T := Submodule.span ℚ (range w)
  refine ⟨T.toAddSubgroup, ?_, fun r => ?_, fun i => ?_⟩
  · have count : (T : Set ℝ).Countable := by
      have h : T = LinearMap.range (Finsupp.linearCombination ℚ w) :=
        (Finsupp.range_linearCombination ℚ).symm
      rw [h, LinearMap.coe_range]
      exact countable_range _
    exact count.to_subtype
  · have h : (r : ℝ) = r • w none := by simp [w, Rat.smul_def]
    rw [h]
    exact T.smul_mem r (Submodule.subset_span (mem_range_self none))
  · exact Submodule.subset_span (mem_range_self (some i))

/-- Laws of countably many answers have a limit along every ultrafilter, and the probabilities of
clopen events converge to those of the limit. -/
theorem exists_limit_law {I κ : Type*} [Countable I] {m : ℕ} (F : Ultrafilter κ)
    (ν : κ → ProbabilityMeasure (I → Fin m)) :
    ∃ ν₀ : ProbabilityMeasure (I → Fin m), ∀ C : Set (I → Fin m), IsClopen C →
      Tendsto (fun k => (ν k : Measure (I → Fin m)).real C) F
        (𝓝 ((ν₀ : Measure (I → Fin m)).real C)) := by
  have := TopologicalSpace.metrizableSpace_of_t3_secondCountable (I → Fin m)
  obtain ⟨ν₀, -, h⟩ := isCompact_univ.ultrafilter_le_nhds (F.map ν) (by simp)
  refine ⟨ν₀, fun C hC => ?_⟩
  have lim : Tendsto ν F (𝓝 ν₀) := h
  exact NNReal.tendsto_coe.mpr (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto lim hC)

/-- An event about two coordinates of a sequence of tokens is clopen. -/
private theorem isClopen_two {I : Type*} {m : ℕ} (r s : I) (A : Set (Fin m × Fin m)) :
    IsClopen {x : I → Fin m | (x r, x s) ∈ A} :=
  (isClopen_discrete A).preimage ((continuous_apply r).prodMk (continuous_apply s))

theorem nearlyGumbel : NearlyGumbel.{u} := by
  intro n p q hp hq η hη
  by_contra! fail
  obtain ⟨D, countD, rat, logs⟩ :=
    exists_countable_grid (Sum.elim (fun i => Real.log (p i)) fun i => Real.log (q i))
  have gp : GridOdds D p := fun i j _ _ => D.sub_mem (logs (.inl j)) (logs (.inl i))
  have gq : GridOdds D q := fun i j _ _ => D.sub_mem (logs (.inr j)) (logs (.inr i))
  let I := {r : Fin (n + 3) → ℝ // IsProbVec r ∧ GridOdds D r}
  let P : I := ⟨p, hp, gp⟩
  let Q : I := ⟨q, hq, gq⟩
  have : Countable I := (gridOdds_countable (V := Fin (n + 3)) D).to_subtype
  -- the joint laws of all answers of a sampler with errors at most `1 / (k + 1)` on a finite set
  have family (k : Finset I × ℕ) : ∃ ν : ProbabilityMeasure (I → Fin (n + 3)),
      (∀ r ∈ k.1, ∀ a, |(ν : Measure (I → Fin (n + 3))).real {x | x r = a} - r.1 a| ≤
        2 * (1 / ((k.2 : ℝ) + 1))) ∧
      (∀ r ∈ k.1, ∀ (s : I) (M : Finset (Fin (n + 3))), 0 < ∑ a ∈ M, r.1 a →
        s.1 = Probability.restrictLaw r.1 M →
        (ν : Measure (I → Fin (n + 3))).real {x | x r ∈ M ∧ x s ≠ x r} ≤ 1 / ((k.2 : ℝ) + 1)) ∧
      2 * η ≤ ∑ x : Fin (n + 3) × Fin (n + 3),
        |(ν : Measure (I → Fin (n + 3))).real {y | y P = x.1 ∧ y Q = x.2} -
          raceTable p q x.1 x.2| := by
    obtain ⟨Ω, _, μ, _, S, fib, ex, rem, far⟩ := fail (1 / ((k.2 : ℝ) + 1)) (by positivity)
      (k.1.map ⟨Subtype.val, Subtype.val_injective⟩) (by
        intro r hr
        obtain ⟨s, -, rfl⟩ := Finset.mem_map.mp hr
        exact s.2.1)
    let X : Ω → I → Fin (n + 3) := fun ω r => S r.1 ω
    have mX : Measurable X := measurable_pi_iff.mpr fun r => (fib r.1).measurable
    have prob : IsProbabilityMeasure (μ.map X) :=
      (Measure.isProbabilityMeasure_map_iff mX.aemeasurable).mpr inferInstance
    refine ⟨⟨μ.map X, prob⟩, fun r hr a => ?_, fun r hr s M mass hs => ?_, ?_⟩
    · have h := ex r.1 (Finset.mem_map.mpr ⟨r, hr, rfl⟩)
      rw [totalVariation, div_le_iff₀ two_pos] at h
      have one := (Finset.single_le_sum (f := fun a => |μ.real {ω | S r.1 ω = a} - r.1 a|)
        (fun a _ => abs_nonneg _) (Finset.mem_univ a)).trans h
      have m : MeasurableSet {x : I → Fin (n + 3) | x r = a} :=
        (isClopen_two r r {x | x.1 = a}).isOpen.measurableSet
      rw [ProbabilityMeasure.coe_mk, map_measureReal_apply mX m]
      exact one.trans_eq (mul_comm _ _)
    · have h := rem r.1 (Finset.mem_map.mpr ⟨r, hr, rfl⟩) M mass
      rw [← hs] at h
      have m : MeasurableSet {x : I → Fin (n + 3) | x r ∈ M ∧ x s ≠ x r} :=
        (isClopen_two r s {x | x.1 ∈ M ∧ x.2 ≠ x.1}).isOpen.measurableSet
      rw [ProbabilityMeasure.coe_mk, map_measureReal_apply mX m]
      exact h
    · rw [totalVariation, lt_div_iff₀ two_pos] at far
      refine (mul_comm _ _).trans_le (far.le.trans_eq (Finset.sum_congr rfl fun x _ => ?_))
      have m : MeasurableSet {y : I → Fin (n + 3) | y P = x.1 ∧ y Q = x.2} :=
        (isClopen_two P Q {y | y.1 = x.1 ∧ y.2 = x.2}).isOpen.measurableSet
      rw [ProbabilityMeasure.coe_mk, map_measureReal_apply mX m]
      rfl
  choose ν ex rem far using family
  let F : Ultrafilter (Finset I × ℕ) := Ultrafilter.of atTop
  have hF : (F : Filter (Finset I × ℕ)) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨ν₀, lim⟩ := exists_limit_law F ν
  have small : Tendsto (fun k : Finset I × ℕ => 1 / ((k.2 : ℝ) + 1)) F (𝓝 0) := by
    refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp ?_).mono_left hF
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have late (r : I) : ∀ᶠ k : Finset I × ℕ in F, r ∈ k.1 :=
    hF ((eventually_ge_atTop (({r}, 0) : Finset I × ℕ)).mono fun k hk =>
      hk.1 (Finset.mem_singleton_self r))
  -- the limit is exact
  have exact₀ (r : I) (a : Fin (n + 3)) :
      (ν₀ : Measure (I → Fin (n + 3))).real {x | x r = a} = r.1 a := by
    have h := le_of_tendsto_of_tendsto
      (((lim _ (isClopen_two r r {x | x.1 = a})).sub_const (r.1 a)).abs) (small.const_mul 2)
      ((late r).mono fun k hk => ex k r hk a)
    rw [mul_zero] at h
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
  -- removal never fails in the limit
  have removal₀ (r s : I) (M : Finset (Fin (n + 3))) (mass : 0 < ∑ a ∈ M, r.1 a)
      (hs : s.1 = Probability.restrictLaw r.1 M) :
      (ν₀ : Measure (I → Fin (n + 3))).real {x | x r ∈ M ∧ x s ≠ x r} = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto (lim _ (isClopen_two r s {x | x.1 ∈ M ∧ x.2 ≠ x.1})) small
      ((late r).mono fun k hk => rem k r hk s M mass hs)) measureReal_nonneg
  -- the limit as a sampler for all laws
  classical
  let S : (Fin (n + 3) → ℝ) → (I → Fin (n + 3)) → Fin (n + 3) := fun r x =>
    if h : IsProbVec r ∧ GridOdds D r then x ⟨r, h⟩ else 0
  have hS (r : I) (x : I → Fin (n + 3)) : S r.1 x = x r := dite_eq_left r.2
  have meas (r : Fin (n + 3) → ℝ) : Measurable (S r) := by
    by_cases h : IsProbVec r ∧ GridOdds D r
    · have e : S r = fun x => x ⟨r, h⟩ := funext fun x => hS ⟨r, h⟩ x
      rw [e]
      exact measurable_pi_apply _
    · have e : S r = fun _ => 0 := funext fun x => dite_eq_right h
      rw [e]
      exact measurable_const
  have onGrid : ExactOnGrid D (ν₀ : Measure (I → Fin (n + 3))) S := by
    intro r hr gr a
    simpa only [hS ⟨r, hr, gr⟩] using exact₀ ⟨r, hr, gr⟩ a
  have bans : PairBans D (ν₀ : Measure (I → Fin (n + 3))) S := by
    intro r hr gr i j ij hi hj
    have mass : 0 < ∑ a ∈ ({i, j} : Finset (Fin (n + 3))), r a := by
      rw [Finset.sum_pair ij]
      exact add_pos hi hj
    have hs : IsProbVec (restrictLaw r {i, j}) := isProbVec_restrictLaw hr.1 mass
    have gs : GridOdds D (restrictLaw r {i, j}) := by
      intro a b ha hb
      have pos {c : Fin (n + 3)} (hc : 0 < restrictLaw r {i, j} c) :
          restrictLaw r {i, j} c = r c / ∑ a ∈ ({i, j} : Finset (Fin (n + 3))), r a ∧ 0 < r c := by
        by_cases h : c ∈ ({i, j} : Finset (Fin (n + 3)))
        · have e := Probability.restrictLaw_of_mem r h
          refine ⟨e, ?_⟩
          change 0 < Probability.restrictLaw r {i, j} c at hc
          rw [e] at hc
          exact (div_pos_iff_of_pos_right mass).mp hc
        · exact absurd (Probability.restrictLaw_of_not_mem r h) hc.ne'
      rw [(pos ha).1, (pos hb).1, Real.log_div (pos ha).2.ne' mass.ne',
        Real.log_div (pos hb).2.ne' mass.ne', sub_sub_sub_cancel_right]
      exact gr a b (pos ha).2 (pos hb).2
    have zero := (measureReal_eq_zero_iff).mp (removal₀ ⟨r, hr, gr⟩ ⟨_, hs, gs⟩ {i, j} mass rfl)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp zero] with x hx inside
    rw [hS ⟨r, hr, gr⟩] at inside ⊢
    refine (hS ⟨_, hs, gs⟩ x).trans ?_
    by_contra ne
    exact hx ⟨inside, ne⟩
  -- so the limit has the joint law of Gumbel-max, against the distance `η`
  have joint (i j : Fin (n + 3)) :
      (ν₀ : Measure (I → Fin (n + 3))).real {y | y P = i ∧ y Q = j} = raceTable p q i j := by
    have h := exact_grid_ban_identifies_sampler (I := Fin 2) rat meas onGrid bans 0 ![p, q]
      (by simp [Fin.forall_fin_two, hp, hq]) (by simp [Fin.forall_fin_two, gp, gq]) ![i, j]
    have hSp (x : I → Fin (n + 3)) : S p x = x P := hS P x
    have hSq (x : I → Fin (n + 3)) : S q x = x Q := hS Q x
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, hSp, hSq] at h
    rw [raceTable_eq_sharedNoiseTable p q hp hq _ _ (draw_respects p) (draw_respects q),
      sharedNoiseTable, measureReal_def, measureReal_def]
    exact congrArg ENNReal.toReal h
  have dist := ge_of_tendsto (tendsto_finsetSum Finset.univ fun x _ =>
    ((lim _ (isClopen_two P Q {y | y.1 = x.1 ∧ y.2 = x.2})).sub_const
      (raceTable p q x.1 x.2)).abs) (Eventually.of_forall far)
  have zero : ∑ x : Fin (n + 3) × Fin (n + 3), |(ν₀ : Measure (I → Fin (n + 3))).real
      {y | (y P, y Q) ∈ {y : Fin (n + 3) × Fin (n + 3) | y.1 = x.1 ∧ y.2 = x.2}} -
        raceTable p q x.1 x.2| = 0 :=
    Finset.sum_eq_zero fun x _ => abs_eq_zero.mpr (sub_eq_zero.mpr (joint x.1 x.2))
  rw [zero] at dist
  linarith

end WhichStep.Basic.BanInvariance

end

section

/-! ## Ban invariance, stability, and the Gumbel response law -/

namespace WhichStep.Basic.BanInvariance

open Probability (IsProbVec)
open MeasureTheory ProbabilityTheory
open Set

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
local notation "Tok" => Fin (n+3)

private theorem pair_cylinder {X : Type*} (p q : Tok → ℝ) (i j : Tok)
    (f : (Tok → ℝ) → X → Tok) :
    {u | ∀ k : Fin 2, f (![p,q] k) u = ![i,j] k} = {u | f p u=i ∧ f q u=j} := by
  ext u
  constructor
  · intro h
    exact ⟨h 0,h 1⟩
  · rintro ⟨h₁,h₂⟩ a
    fin_cases a <;> assumption

theorem stable_of_response_law {μ : Measure Ω} [IsProbabilityMeasure μ]
    {choose : (Tok → ℝ) → Ω → Tok} (law : GumbelResponseLaw μ choose) :
    Stable μ choose := by
  intro p q vp vq i j ij ratio
  let P : Fin 2 → Tok → ℝ := ![p,q]
  let target : Fin 2 → Tok := ![i,j]
  have hp (a : Fin 2) : IsProbVec (P a) := by fin_cases a <;> assumption
  have pair := law 2 P hp target
  dsimp only [P,target] at pair
  rw [pair_cylinder p q i j choose, pair_cylinder p q i j Sampling.draw] at pair
  have off : Sampling.raceTable p q i j = 0 := by
    apply le_antisymm
    · apply le_of_not_gt
      intro pos
      have eq := (Gumbel.cell_pos_iff p q vp vq i j).mp pos
      exact (not_lt_of_ge ratio) (eq.2.2.resolve_left ij)
    · exact (Sampling.raceTable_coupling p q ⟨vp.1, vp.2⟩ ⟨vq.1, vq.2⟩).nonneg i j
  have realized : (Sampling.clocks Tok).real {u | Sampling.draw p u=i ∧ Sampling.draw q u=j} = 0 := by
    have ht := congrFun (congrFun (Gumbel.draw_table p q vp vq) i) j
    exact ht.trans off
  apply (measureReal_eq_zero_iff (μ := μ)).mp
  unfold Measure.real at *
  rw [pair]
  exact realized

theorem ban_of_stable {μ : Measure Ω} {choose : (Tok → ℝ) → Ω → Tok}
    (stable : Stable μ choose) : BanInvariant μ choose := by
  intro p vp S pos
  let q := restrictLaw p S
  have vq : IsProbVec q := Probability.isProbVec_restrictLaw vp.1 pos
  have no (i j : Tok) :
      ∀ᵐ u ∂μ, choose p u=i → choose q u=j → i ∈ S → j=i := by
    by_cases hi : i ∈ S
    · by_cases ij : i=j
      · exact Filter.Eventually.of_forall fun _ _ _ _ => ij.symm
      · have inequality : q j * p i ≤ q i * p j := by
          by_cases hj : j ∈ S
          · simp only [q,restrictLaw, Probability.restrictLaw,hi,hj,ite_true,div_mul_eq_mul_div]
            rw [mul_comm (p j)]
          · simp only [q,restrictLaw, Probability.restrictLaw,hj,ite_false,zero_mul]
            exact mul_nonneg (vq.1 i) (vp.1 j)
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp (stable p q vp vq i j ij inequality)]
          with u hu he hf _
        exact False.elim (hu ⟨he,hf⟩)
    · exact Filter.Eventually.of_forall fun _ _ _ h => (hi h).elim
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (no i))] with u hu hs
  exact hu (choose p u) (choose q u) rfl rfl hs

theorem response_law_of_ban {μ : Measure Ω} [IsProbabilityMeasure μ]
    {choose : (Tok → ℝ) → Ω → Tok} (meas : ∀ p, Measurable (choose p))
    (exactLaw : Exact μ choose) (ban : BanInvariant μ choose) :
    GumbelResponseLaw μ choose := by
  intro r p valid target
  exact ban_identifies_sampler meas exactLaw ban 0 p valid target

/-- Ban invariance, stability and the Gumbel-max response law are
equivalent for any exactly calibrated measurable sampler on an alphabet of
at least three tokens. -/
theorem ban_stability_response_equivalence {μ : Measure Ω} [IsProbabilityMeasure μ]
    {choose : (Tok → ℝ) → Ω → Tok} (meas : ∀ p, Measurable (choose p))
    (exactLaw : Exact μ choose) :
    (BanInvariant μ choose ↔ Stable μ choose) ∧
      (Stable μ choose ↔ GumbelResponseLaw μ choose) := by
  have a := response_law_of_ban meas exactLaw
  refine ⟨⟨fun ban => stable_of_response_law (a ban), ban_of_stable⟩, ?_⟩
  exact ⟨fun stab => a (ban_of_stable stab), stable_of_response_law⟩

end

end WhichStep.Basic.BanInvariance

end
