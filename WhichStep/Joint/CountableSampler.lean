module

public import WhichStep.Joint.CountableStatement
public import WhichStep.Joint.Support

/-! # Two samplers for a countable alphabet -/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence
open Replay Basic.Sampling

variable {V : Type} {T : ℕ} {K : TokenKernel V}

/-! ### A table with independent rows -/

/-- One random table `t` has independent answers at different histories. The answer at every
history has the law of its row and is supported for every draw. -/
theorem supported_rows (hK : CountableRows K) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (t : List V → Ω → V),
      IsProbabilityMeasure ν ∧ (∀ h, MeasurableFibres (t h)) ∧
      (∀ h z, 0 < K h (t h z)) ∧ ∀ (H : Finset (List V)) (u : List V → V),
        ν.real {z | ∀ h ∈ H, t h z = u h} = ∏ h ∈ H, K h (u h) := by
  let W (h : List V) := ↥(Function.support (K h))
  let _ (h : List V) : MeasurableSpace (W h) := ⊤
  have _ (h : List V) : MeasurableSingletonClass (W h) := ⟨fun _ => trivial⟩
  let row (h : List V) : Measure (W h) :=
    Measure.sum fun a : W h => ENNReal.ofReal (K h a) • Measure.dirac a
  have prob (h : List V) : IsProbabilityMeasure (row h) :=
    HasSum.isProbabilityMeasure_sum_dirac (fun a => hK.nonneg h (a : W h))
      ((hasSum_subtype_iff_of_support_subset Set.Subset.rfl).mpr (hK.total h))
  refine ⟨(h : List V) → W h, inferInstance, Measure.infinitePi row, fun h z => (z h).val,
    inferInstance, fun h a => ?_, fun h z => ?_, fun H u => ?_⟩
  · exact (measurable_pi_apply h : Measurable fun z : (i : List V) → W i => z h)
      (show MeasurableSet {w : W h | w.val = a} from trivial)
  · exact lt_of_le_of_ne (hK.nonneg h _) (Ne.symm (z h).property)
  · let A := fun h => {v : W h | v.val = u h}
    have box : {z : (h : List V) → W h | ∀ h ∈ H, (z h).val = u h} = Set.pi H A := by
      ext z
      simp [Set.mem_pi, A]
    rw [box, measureReal_def, Measure.infinitePi_pi row fun _ _ => trivial, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun h _ => ?_
    by_cases ok : K h (u h) = 0
    · have empty : A h = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro v mem
        exact v.property ((congrArg (K h) (show v.val = u h from mem)).trans ok)
      rw [empty, measure_empty, ENNReal.toReal_zero, ok]
    · have single : A h = {⟨u h, ok⟩} := by
        ext v
        exact ⟨fun eq => Subtype.ext eq, fun eq => congrArg Subtype.val eq⟩
      rw [single]
      exact (congrArg ENNReal.toReal Measure.sum_smul_dirac_singleton).trans
        (ENNReal.toReal_ofReal (hK.nonneg h (u h)))

/-- **Independent answers at all histories.** One sampler with independent steps gives, given any
recorded run, positive probability to any finitely many answers of any legal table. -/
theorem supported_spread_sampler [Inhabited V] (hK : CountableRows K) (T : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (f : List V → Ω → V),
      IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧
      (∀ h z, 0 < K h (f h z)) ∧
      ∀ (s : Fin T → V) (u : List V → V), Legal K s u → ∀ H : Finset (List V),
        0 < ProbabilityTheory.cond (tapeLaw μ T) {w | rollout f [] T w = s}
          {w | ∀ h ∈ H, response f w h = u h} := by
  classical
  obtain ⟨Ω, _, ν, f, prob, fibres, sup, law⟩ := supported_rows hK
  have hf : IsSampler K T ν f := ⟨fibres, fun h _ a => by simpa using law {h} fun _ => a⟩
  refine ⟨Ω, _, ν, f, prob, hf, sup, fun s u valid H => ?_⟩
  -- the histories of the run and those of `H`, sorted by length
  let all := H ∪ Finset.univ.image (before [] s)
  let cell (i : Fin T) : Set Ω := {z | ∀ h ∈ all.filter (·.length = i.val), f h z = u h}
  have positive (i : Fin T) : ν (cell i) ≠ 0 := by
    refine mt (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr (ne_of_gt ?_)
    rw [law]
    refine Finset.prod_pos fun h hh => (valid.1 h ?_).1
    exact (Finset.mem_filter.mp hh).2.trans_lt i.isLt
  have box : (tapeLaw ν T) (Set.univ.pi cell) ≠ 0 := by
    rw [tapeLaw_pi]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => positive i
  apply ProbabilityTheory.cond_pos_of_inter_ne_zero (measurableFibres_rollout f fibres [] T s)
  refine mt (measure_mono_null ?_) box
  intro w hw
  have answers (h : List V) (mem : h ∈ all) : response f w h = u h := by
    by_cases lt : h.length < T
    · rw [response, dite_eq_left lt]
      exact hw ⟨h.length, lt⟩ (Set.mem_univ _) h (Finset.mem_filter.mpr ⟨mem, rfl⟩)
    · rw [response, dite_eq_right lt, valid.2 h (not_lt.mp lt)]
  refine ⟨(rollout_eq_iff _ _ _ _ _).mpr fun i => ?_, fun h mem => answers h ?_⟩
  · rw [← response_at (f := f) w s i, answers _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))), valid.factual i]
  · exact Finset.mem_union_left _ mem

/-! ### Chosen tokens first -/

/-- A law is the mixture of a law on a chosen set and a second law. The weight of the first can
be any positive number up to the mass of the set. -/
theorem split_row {p : V → ℝ} (nonneg : ∀ a, 0 ≤ p a) (total : HasSum p 1) (front : V → Prop)
    [DecidablePred front] {β : ℝ} (pos : 0 < β) (le_one : β ≤ 1)
    (mass : β ≤ ∑' a, if front a then p a else 0) :
    ∃ q r : V → ℝ, ((∀ a, 0 ≤ q a) ∧ HasSum q 1) ∧ ((∀ a, 0 ≤ r a) ∧ HasSum r 1) ∧
      (∀ a, ¬ front a → q a = 0) ∧ ∀ a, β * q a + (1 - β) * r a = p a := by
  let M := ∑' a, if front a then p a else 0
  have M_pos : 0 < M := pos.trans_le mass
  have part : HasSum (fun a => if front a then p a else 0) M := by
    refine (total.summable.of_nonneg_of_le (fun a => ?_) fun a => ?_).hasSum
    · split_ifs
      exacts [nonneg a, le_rfl]
    · split_ifs
      exacts [le_rfl, nonneg a]
  let q : V → ℝ := fun a => (if front a then p a else 0) / M
  have q_nonneg (a : V) : 0 ≤ q a := by
    refine div_nonneg ?_ M_pos.le
    split_ifs
    exacts [nonneg a, le_rfl]
  have q_total : HasSum q 1 := by
    have := part.div_const M
    rwa [div_self M_pos.ne'] at this
  have below (a : V) : β * q a ≤ p a := by
    by_cases ha : front a
    · have eq : β * q a = p a * (β / M) := by
        simp only [q, ha, ite_true]
        ring
      rw [eq]
      exact mul_le_of_le_one_right (nonneg a) ((div_le_one M_pos).mpr mass)
    · simpa [q, ha] using nonneg a
  refine (lt_or_eq_of_le le_one).elim (fun lt => ?_) fun eq => ?_
  · have rest : 0 < 1 - β := sub_pos.mpr lt
    refine ⟨q, fun a => (p a - β * q a) / (1 - β), ⟨q_nonneg, q_total⟩,
      ⟨fun a => div_nonneg (sub_nonneg.mpr (below a)) rest.le, ?_⟩, fun a ha => ?_, fun a => ?_⟩
    · have := (total.sub (q_total.mul_left β)).div_const (1 - β)
      rwa [mul_one, div_self rest.ne'] at this
    · simp [q, ha]
    · rw [mul_div_cancel₀ _ rest.ne']
      ring
  · -- a front of full mass carries the whole law
    subst eq
    refine ⟨q, p, ⟨q_nonneg, q_total⟩, ⟨nonneg, total⟩, fun a ha => by simp [q, ha], fun a => ?_⟩
    have same : HasSum (fun a => p a - 1 * q a) 0 := by
      have := total.sub (q_total.mul_left 1)
      rwa [mul_one, sub_self] at this
    have zero := (hasSum_zero_iff_of_nonneg fun a => sub_nonneg.mpr (below a)).mp same
    have at_a := congrFun zero a
    simp only [Pi.zero_apply] at at_a
    linarith

/-- **Chosen tokens first.** Choose a set of tokens for every history and a positive number `β m`
for every length `m`, at most the mass of the set of each history of this length. Some sampler
with independent steps has an event of probability `β m` at every step `m`, on which the answers
to all histories of length `m` lie in the chosen sets. -/
theorem atomic_front_sampler (hK : CountableRows K) (T : ℕ) (front : List V → V → Prop)
    [∀ h, DecidablePred (front h)] {β : ℕ → ℝ} (pos : ∀ m, 0 < β m) (le_one : ∀ m, β m ≤ 1)
    (mass : ∀ h : List V, h.length < T → β h.length ≤ ∑' a, if front h a then K h a else 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (f : List V → Ω → V) (E : ℕ → Set Ω),
      IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧ (∀ m, μ.real (E m) = β m) ∧
      (∀ m, MeasurableSet (E m)) ∧
      ∀ h : List V, h.length < T → ∀ z ∈ E h.length, front h (f h z) := by
  classical
  have parts (h : List V) : ∃ q r : V → ℝ, ((∀ a, 0 ≤ q a) ∧ HasSum q 1) ∧
      ((∀ a, 0 ≤ r a) ∧ HasSum r 1) ∧ (h.length < T → ∀ a, ¬ front h a → q a = 0) ∧
      ∀ a, β h.length * q a + (1 - β h.length) * r a = K h a := by
    by_cases lt : h.length < T
    · obtain ⟨q, r, hq, hr, off, mix⟩ :=
        split_row (hK.nonneg h) (hK.total h) (front h) (pos _) (le_one _) (mass h lt)
      exact ⟨q, r, hq, hr, fun _ => off, mix⟩
    · exact ⟨K h, K h, ⟨hK.nonneg h, hK.total h⟩, ⟨hK.nonneg h, hK.total h⟩,
        fun lt' => (lt lt').elim, fun a => by ring⟩
  choose q r hq hr off mix using parts
  obtain ⟨A, _, ν, t, _, fibres, sup, law⟩ :=
    supported_rows (K := q) ⟨fun h => (hq h).1, fun h => (hq h).2⟩
  obtain ⟨B, _, ν', t', _, fibres', _, law'⟩ :=
    supported_rows (K := r) ⟨fun h => (hr h).1, fun h => (hr h).2⟩
  let f : List V → ℝ × A × B → V :=
    fun h z => if z.1 < β h.length then t h z.2.1 else t' h z.2.2
  have fibre (h : List V) (a : V) : {z | f h z = a} =
      Set.Iio (β h.length) ×ˢ ({v | t h v = a} ×ˢ (Set.univ : Set B)) ∪
        Set.Ici (β h.length) ×ˢ ((Set.univ : Set A) ×ˢ {w | t' h w = a}) := by
    ext ⟨x, v, w⟩
    by_cases lt : x < β h.length
    · simp [f, lt, not_le.mpr lt]
    · simp [f, lt, not_lt.mp lt]
  refine ⟨ℝ × A × B, inferInstance, uniformRank.prod (ν.prod ν'), f,
    fun m => Set.Iio (β m) ×ˢ ((Set.univ : Set A) ×ˢ (Set.univ : Set B)),
      inferInstance, ⟨fun h a => ?_, fun h _ a => ?_⟩, fun m => ?_,
      fun _ => measurableSet_Iio.prod (MeasurableSet.univ.prod MeasurableSet.univ),
      fun h lt z hz => ?_⟩
  · rw [fibre]
    exact (measurableSet_Iio.prod ((fibres h a).prod MeasurableSet.univ)).union
      (measurableSet_Ici.prod (MeasurableSet.univ.prod (fibres' h a)))
  · have apart : Disjoint (Set.Iio (β h.length) ×ˢ ({v | t h v = a} ×ˢ (Set.univ : Set B)))
        (Set.Ici (β h.length) ×ˢ ((Set.univ : Set A) ×ˢ {w | t' h w = a})) :=
      Set.disjoint_left.mpr fun z hz hz' =>
        (Set.mem_Iio.mp hz.1).not_ge (Set.mem_Ici.mp hz'.1)
    have one : ν.real {v | t h v = a} = q h a := by simpa using law {h} fun _ => a
    have two : ν'.real {w | t' h w = a} = r h a := by simpa using law' {h} fun _ => a
    rw [fibre, measureReal_union apart
      (measurableSet_Ici.prod (MeasurableSet.univ.prod (fibres' h a))),
      measureReal_prod_prod, measureReal_prod_prod, measureReal_prod_prod, measureReal_prod_prod,
      uniformRank_real_Iio (pos _).le (le_one _), uniformRank_real_Ici (pos _).le (le_one _),
      one, two, probReal_univ, probReal_univ, mul_one, one_mul, mix]
  · rw [measureReal_prod_prod, measureReal_prod_prod, probReal_univ, probReal_univ,
      uniformRank_real_Iio (pos m).le (le_one m), mul_one, mul_one]
  · have first : z.1 < β h.length := hz.1
    simp only [f, first, ite_true]
    exact by_contra fun bad => (sup h z.2.1).ne' (off h lt _ bad)

end WhichStep.Joint
