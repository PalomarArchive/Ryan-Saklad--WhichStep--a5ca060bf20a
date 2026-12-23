module

public import WhichStep.Replay.InexactReplay
public import WhichStep.Replay.TwoWorldsRanking

/-! # The bounds for inexact replays are attained

The agent writes bits. Step `r` reads one uniform number and writes `true` if it is less than `α r`,
whatever came before. The run has only `true`. The engine turns the bit around if the number is less
than `ε r`. So both events lie at the same end of the unit interval, and the fault is as likely as
it can be given the run. The outcome is `1` if all bits after the change are `true`. The exact
replay always succeeds, and the replay on the engine fails as soon as there is a fault.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory ProbabilityTheory Set
open Basic.Probability (bernoulliVec bernoulliVec_apply_true isProbVec_bernoulliVec
  measureReal_cond_eq_div)
open Basic.Sampling (MeasurableFibres uniformRank uniformRank_real_Iio)
open Basic.Sequence (TokenKernel before measurableFibres_rollout rollout rollout_apply
  rollout_eq_iff tapeLaw)

universe u v

/-- A step that reads only its number and its noise gives the same token after all histories of one
length. -/
theorem rollout_apply_of_length {V : Type u} {U : Type v} {f : List V → U → V} {F : ℕ → U → V}
    (same : ∀ h z, f h z = F h.length z) (h : List V) (n : ℕ) (u : Fin n → U) (i : Fin n) :
    rollout f h n u i = F (h.length + i) (u i) := by
  have len : (before h (rollout f h n u) i).length = h.length + i := by simp [before]
  rw [rollout_apply, same, len]

/-- An engine that turns the bit of the sampler around if the noise is less than `ε r`. -/
noncomputable def turned (α ε : ℕ → ℝ) (h : List Bool) (z : ℝ) : Bool :=
  if z < ε h.length then !rankedBit (α h.length) false z else rankedBit (α h.length) false z

variable {α ε : ℕ → ℝ} {T : ℕ}

theorem turned_ne_iff (h : List Bool) (z : ℝ) :
    turned α ε h z ≠ rankedBit (α h.length) false z ↔ z < ε h.length := by
  unfold turned
  split <;> simp_all

theorem measurableFibres_turned (α ε : ℕ → ℝ) (h : List Bool) :
    MeasurableFibres (turned α ε h) := by
  have fibres := measurableFibres_rankedBit (α h.length) false
  intro b
  have eq : {z | turned α ε h z = b} = {z | z < ε h.length} ∩
      {z | rankedBit (α h.length) false z = !b} ∪ {z | z < ε h.length}ᶜ ∩
      {z | rankedBit (α h.length) false z = b} := by
    ext z
    by_cases hz : z < ε h.length <;> cases b <;> simp [turned, hz]
  rw [eq]
  exact (measurableSet_Iio.inter (fibres _)).union (measurableSet_Iio.compl.inter (fibres _))

/-- The replay on the engine is exact when no later noise lies in the range of the faults. -/
theorem lateRun_turned_eq_iff (s : Fin T → Bool) (t : Fin T) (a : Bool) (u : Fin T → ℝ) :
    lateRun (turned α ε) s t a u = lateRun (fun h => rankedBit (α h.length) false) s t a u ↔
      ∀ r : Fin T, t < r → ε r ≤ u r := by
  have len : (before [] s t ++ [a]).length = t + 1 := by
    rw [List.length_append, length_before_nil, List.length_singleton]
  rw [lateRun, lateRun, List.append_cancel_left_eq, List.ofFn_inj, funext_iff]
  simp only [rollout_apply_of_length (f := turned α ε)
      (F := fun r z => if z < ε r then !rankedBit (α r) false z else rankedBit (α r) false z)
      (fun _ _ => rfl),
    rollout_apply_of_length (f := fun h => rankedBit (α h.length) false)
      (F := fun r z => rankedBit (α r) false z) (fun _ _ => rfl), len]
  constructor
  · intro same r late
    have late' : t.val < r.val := late
    have key := same ⟨r - (t + 1), by omega⟩
    have back : t.val + 1 + (r.val - (t.val + 1)) = r := by omega
    simp only [back] at key
    by_contra fault
    rw [ite_eq_left (not_le.mp fault)] at key
    simp at key
  · intro none i
    have key := none ⟨t + 1 + i, by omega⟩ (Fin.lt_def.mpr (by simp only []; omega))
    rw [ite_eq_right (not_lt.mpr key)]

/-- On independent noises, the replay on the engine is wrong with probability `1 - ∏ (1 - d r)`,
where `d r` is the chance that the noise of step `r` lies in the range of the faults. -/
theorem pi_real_lateRun_turned (ν : Fin T → Measure ℝ) [∀ r, IsProbabilityMeasure (ν r)]
    {d : ℕ → ℝ} (t : Fin T) (chance : ∀ r : Fin T, t < r → (ν r).real (Iio (ε r)) = d r)
    (s : (Fin T → ℝ) → Fin T → Bool) (a : Bool) :
    (Measure.pi ν).real {u | lateRun (turned α ε) (s u) t a u ≠
        lateRun (fun h => rankedBit (α h.length) false) (s u) t a u} =
      1 - ∏ r ∈ Finset.Ico (t.val + 1) T, (1 - d r) := by
  have box : {u | lateRun (turned α ε) (s u) t a u ≠
      lateRun (fun h => rankedBit (α h.length) false) (s u) t a u} =
      (univ.pi fun r : Fin T => if t < r then Ici (ε r) else univ)ᶜ := by
    ext u
    simp only [ne_eq, lateRun_turned_eq_iff, mem_ofPred_eq, mem_compl_iff, mem_pi, mem_univ,
      true_implies]
    refine not_congr (forall_congr' fun r => ?_)
    by_cases late : t < r <;> simp [late]
  have meas : MeasurableSet (univ.pi fun r : Fin T => if t < r then Ici (ε r) else univ) := by
    refine MeasurableSet.univ_pi fun r => ?_
    split
    · exact measurableSet_Ici
    · exact MeasurableSet.univ
  rw [box, probReal_compl_eq_one_sub meas, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  congr 1
  have each (r : Fin T) : (ν r (if t < r then Ici (ε r) else univ)).toReal =
      if t.val < r.val then 1 - d r else 1 := by
    by_cases late : t < r
    · have late' : t.val < r.val := late
      rw [ite_eq_left late, ite_eq_left late', ← chance r late, ← compl_Iio, ← measureReal_def,
        probReal_compl_eq_one_sub measurableSet_Iio]
    · have late' : ¬ t.val < r.val := late
      rw [ite_eq_right late, ite_eq_right late', measure_univ, ENNReal.toReal_one]
  simp only [each]
  rw [Fin.prod_univ_eq_prod_range (fun r => if t.val < r then 1 - d r else 1) T,
    ← Finset.prod_filter]
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext r
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

/-- **The bounds are attained.** -/
theorem inexactReplayAttained : InexactReplayAttained := by
  intro T t α ε hα hε
  have hα' (r : ℕ) : α r ∈ Icc (0 : ℝ) 1 := ⟨(hα r).1.le, (hα r).2⟩
  let f : List Bool → ℝ → Bool := fun h => rankedBit (α h.length) false
  let K : TokenKernel Bool := fun h => bernoulliVec (α h.length)
  let s : Fin T → Bool := fun _ => true
  let g : List Bool → ℝ := fun h => if false ∈ h.drop (t + 1) then 0 else 1
  have yes (h : List Bool) : {z | f h z = true} = Iio (α h.length) := by
    ext z
    simp [f, rankedBit]
  have sampler : IsSampler K T uniformRank f :=
    ⟨fun h => measurableFibres_rankedBit _ _, fun h _ => isCalibrated_rankedBit (hα' _) _⟩
  have fibres := measurableFibres_turned α ε
  have fault (h : List Bool) : {z | turned α ε h z ≠ f h z} = Iio (ε h.length) := by
    ext z
    exact turned_ne_iff h z
  have probability (r : Fin T) : K (before [] s r) (s r) = α r := by
    simp only [K, s, length_before_nil, bernoulliVec_apply_true]
  have pos (r : Fin T) : 0 < K (before [] s r) (s r) := by
    rw [probability]
    exact (hα r).1
  have chance (r : Fin T) :
      (ProbabilityTheory.cond uniformRank {z | f (before [] s r) z = s r}).real (Iio (ε r)) =
        min 1 (ε r / α r) := by
    have hα₀ := (hα r).1
    rw [show {z | f (before [] s r) z = s r} = Iio (α r) by
        rw [show s r = true from rfl, yes, length_before_nil],
      measureReal_cond_eq_div _ measurableSet_Iio, Iio_inter_Iio,
      uniformRank_real_Iio (le_min hα₀.le (hε r).1) (min_le_of_left_le (hα r).2),
      uniformRank_real_Iio hα₀.le (hα r).2, ← min_div_div_right hα₀.le, div_self hα₀.ne']
  refine ⟨K, g, s, false, f, turned α ε, fun h => isProbVec_bernoulliVec (hα' _).1 (hα' _).2,
    fun h => ?_, probability, by simp [s], sampler, fibres, fun h => ?_, fun r h len => ?_, ?_⟩
  · simp only [g]
    split <;> simp
  · rw [fault, uniformRank_real_Iio (hε _).1 (hε _).2]
  · rw [fault, len, chance]
  intro given bound wrong
  have _ (r : Fin T) : IsProbabilityMeasure (noiseGiven uniformRank f s r) :=
    isProbabilityMeasure_noiseGiven sampler pos r
  have law : given = Measure.pi fun r : Fin T => noiseGiven uniformRank f s r :=
    cond_tapeLaw_eq_pi uniformRank sampler.fibres s
  have _ : IsProbabilityMeasure given := by rw [law]; infer_instance
  have run : ∀ᵐ u ∂given, rollout f [] T u = s :=
    ProbabilityTheory.ae_cond_mem (measurableFibres_rollout f sampler.fibres [] T s)
  have first : wrong s = bound := by
    change given.real _ = _
    rw [law]
    refine pi_real_lateRun_turned _ t (fun r _ => ?_) (fun _ => s) false
    rw [noiseGiven, dite_eq_left r.isLt]
    exact chance r
  have low (u : Fin T → ℝ) (hu : rollout f [] T u = s) (r : Fin T) : u r < α r := by
    have key := (rollout_eq_iff f [] T u s).mp hu r
    have mem : u r ∈ {z | f (before [] s r) z = true} := key
    rwa [yes, length_before_nil] at mem
  have read (e : List Bool → ℝ → Bool) (u : Fin T → ℝ) : g (lateRun e s t false u) =
      if ∃ i, rollout e (before [] s t ++ [false]) (T - (t + 1))
        (fun i => u ⟨t + 1 + i, by omega⟩) i = false then 0 else 1 := by
    have cut : (lateRun e s t false u).drop (t + 1) =
        List.ofFn (rollout e (before [] s t ++ [false]) (T - (t + 1))
          fun i => u ⟨t + 1 + i, by omega⟩) := by
      rw [lateRun]
      exact List.drop_left' (by
        rw [List.length_append, length_before_nil, List.length_singleton])
    simp only [g, cut, List.mem_ofFn]
  have len : (before [] s t ++ [false]).length = t + 1 := by
    rw [List.length_append, length_before_nil, List.length_singleton]
  have exact_one (u : Fin T → ℝ) (hu : rollout f [] T u = s) : g (lateRun f s t false u) = 1 := by
    rw [read]
    refine ite_eq_right ?_
    push Not
    intro i
    rw [rollout_apply_of_length (f := f) (F := fun r z => rankedBit (α r) false z)
      (fun _ _ => rfl), len]
    have key := low u hu ⟨t + 1 + i, by omega⟩
    simpa [rankedBit] using key
  have engine (u : Fin T → ℝ) (hu : rollout f [] T u = s) : g (lateRun (turned α ε) s t false u) =
      1 - {u | lateRun (turned α ε) s t false u ≠ lateRun f s t false u}.indicator 1 u := by
    by_cases same : lateRun (turned α ε) s t false u = lateRun f s t false u
    · rw [same, exact_one u hu, indicator_of_notMem (by exact fun h => h same), sub_zero]
    · rw [indicator_of_mem (by exact same), Pi.one_apply, sub_self, read]
      refine ite_eq_left ?_
      have some := same
      rw [lateRun_turned_eq_iff] at some
      push Not at some
      obtain ⟨r, late, hr⟩ := some
      have late' : t.val < r.val := late
      refine ⟨⟨r - (t + 1), by omega⟩, ?_⟩
      have back : t.val + 1 + (r.val - (t.val + 1)) = r := by omega
      rw [rollout_apply_of_length (f := turned α ε)
        (F := fun r z => if z < ε r then !rankedBit (α r) false z else rankedBit (α r) false z)
        (fun _ _ => rfl), len]
      simp only [back]
      rw [ite_eq_left hr]
      simpa [rankedBit] using low u hu r
  have differ : MeasurableSet {u | lateRun (turned α ε) s t false u ≠ lateRun f s t false u} :=
    ((measurableFibres_lateRun fibres s t false).measurableSet_eq
      (measurableFibres_lateRun sampler.fibres s t false)).compl
  refine ⟨first, ?_, ?_⟩
  · have int : Integrable ({u | lateRun (turned α ε) s t false u ≠
        lateRun f s t false u}.indicator (1 : (Fin T → ℝ) → ℝ)) given :=
      (integrable_const (1 : ℝ)).indicator differ
    have mean : ∫ u, g (lateRun (turned α ε) s t false u) ∂given = 1 - wrong s := by
      rw [integral_congr_ae (run.mono engine), integral_sub (integrable_const _) int,
        integral_const, probReal_univ, one_smul]
      congr 1
      exact integral_indicator_one differ
    have blamed : blame uniformRank f g s t false = 1 := by
      rw [blame_eq_integral_lateRun sampler.fibres]
      rw [integral_congr_ae (run.mono exact_one), integral_const, probReal_univ, one_smul]
    rw [mean, blamed, first, sub_sub_cancel_left, abs_neg, abs_of_nonneg]
    rw [← first]
    exact measureReal_nonneg
  · have total := integral_cond_fibre (tapeLaw uniformRank T)
      (measurableFibres_rollout f sampler.fibres [] T)
      (D := fun s => {u | lateRun (turned α ε) s t false u ≠ lateRun f s t false u}) fun s =>
        ((measurableFibres_lateRun fibres s t false).measurableSet_eq
          (measurableFibres_lateRun sampler.fibres s t false)).compl
    refine total.trans ?_
    exact pi_real_lateRun_turned (fun _ => uniformRank) t
      (fun r _ => uniformRank_real_Iio (hε r).1 (hε r).2) (fun u => rollout f [] T u) false

end WhichStep.Replay
