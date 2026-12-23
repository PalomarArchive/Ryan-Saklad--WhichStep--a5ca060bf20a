module

public import WhichStep.Replay.Looks
public import WhichStep.Replay.Revival

/-! # The blame from the first `N` noises of every step that fit

A method that has seen `N` fitting noises at every later step has `N` copies of the lost noises.
Copy number `i` takes at every step the fitting noise number `i`, in the order in which the noises
were shown. The method names the mean outcome of one replay on each copy. How it chose its looks
does not matter.

For the proof the noises that are still missing are filled in with fresh noises that fit. The chance
that the mean outcome of the `N` copies is then wrong does not change on average when one more noise
is shown. At the start all `N` copies are independent and have the law of the lost noises, so
Hoeffding's inequality bounds this chance.

* `copyMean` averages the outcomes of one replay on each of the first `N` copies.
* `missChance` measures the chance of error after filling in the missing noises.
* `lintegral_missChance_trial` preserves this chance on average. `missChance_nil_le` bounds it
  at the start.
* `LooksMethod` uses these bounds in `one_sub_le_collectCopies` to control the error probability
  of `collectCopies` when the method stops almost surely.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory ProbabilityTheory Set
open Basic.Probability (measureReal_abs_mean_sub_ge_le)
open Basic.Sampling (MeasurableFibres)
open Basic.Sequence (TokenKernel before measurableFibres_rollout rollout rollout_apply rollout_congr
  rollout_eq_iff tapeLaw tapeLaw_iIndepFun tapeLaw_map_eval)
open Basic.Testing
open scoped ENNReal

universe u v w

/-! ### Copies -/

section Copies

variable {V : Type u} {U : Type v} {T : ℕ}

/-- The outcome `g` of the replay that starts after the change of step `t` to `a`, if every later
step answers its history `h` by `φ h`. -/
def lateOutcome (g : List V → ℝ) (s : Fin T → V) (t : Fin T) (a : V) (φ : List V → V) : ℝ :=
  g (before [] s t ++ [a] ++ List.ofFn (rollout (fun h (_ : Unit) => φ h) (before [] s t ++ [a])
    (T - (t + 1)) fun _ => ()))

/-- The answers that the noises `y` give under the sampler `f`. A history that is too long gets the
token `a`. -/
def answersOf (f : List V → U → V) (a : V) (y : Fin T → U) (h : List V) : V :=
  if hr : h.length < T then f h (y ⟨h.length, hr⟩) else a

/-- The answer of a table to a history of its step. -/
def answerOf (s : Fin T → V) (τ : Table V T) (h : List V) : V :=
  if len : h.length = τ.1 then τ.2 ⟨h, len⟩ else s τ.1

theorem length_before_late (s : Fin T → V) (t : Fin T) (a : V) (x : Fin (T - (t + 1)) → V)
    (i : Fin (T - (t + 1))) :
    (before (before [] s t ++ [a]) x i).length = t + 1 + i := by
  rw [before, List.length_append, List.length_take, List.length_ofFn, min_eq_left i.2.le,
    List.length_append, length_before_nil, List.length_singleton]

/-- The outcome depends only on the answers to histories of the later steps. -/
theorem lateOutcome_congr {g : List V → ℝ} {s : Fin T → V} {t : Fin T} {a : V} {φ φ' : List V → V}
    (same : ∀ h : List V, t < h.length → h.length < T → φ h = φ' h) :
    lateOutcome g s t a φ = lateOutcome g s t a φ' := by
  have run := rollout_congr (s := fun h (_ : Unit) => φ' h) (r := fun h (_ : Unit) => φ h)
    (before [] s t ++ [a]) (T - (t + 1)) (fun _ => ()) fun i =>
      same _ (by rw [length_before_late]; omega) (by rw [length_before_late]; have := i.2; omega)
  rw [lateOutcome, run, lateOutcome]

/-- The replay on the noises `y`. -/
theorem lateReplay_eq_lateOutcome (f : List V → U → V) (g : List V → ℝ) (s : Fin T → V) (t : Fin T)
    (a : V) (y : Fin T → U) :
    lateReplay f g s t a y = lateOutcome g s t a (answersOf f a y) := by
  have run : rollout (fun h (_ : Unit) => answersOf f a y h) (before [] s t ++ [a]) (T - (t + 1))
      (fun _ => ()) = rollout f (before [] s t ++ [a]) (T - (t + 1))
        fun i => y ⟨t + 1 + i, by have := i.2; omega⟩ := by
    refine (rollout_eq_iff _ _ _ _ _).mpr fun i => ?_
    have len := length_before_late s t a (rollout f (before [] s t ++ [a]) (T - (t + 1))
      fun i => y ⟨t + 1 + i, by have := i.2; omega⟩) i
    refine Eq.trans ?_ (rollout_apply f _ _ _ i).symm
    rw [answersOf, dite_eq_left (by rw [len]; have := i.2; omega)]
    congr 2
    exact Fin.ext len
  rw [lateOutcome, run, lateReplay]

variable [DecidableEq V]

/-- The tables of step `r` in the list that fit the run `s`, in the order of the list. -/
def fitting (s : Fin T → V) (r : Fin T) (L : List (Table V T)) : List (Table V T) :=
  L.filter fun τ => τ.1 = r ∧ τ.2 (recorded s τ.1) = s τ.1

/-- Copy number `i` of the lost noises. At every step it gives the answers of the fitting table
number `i`. If there are not enough fitting tables, it gives the answers `rest`. -/
def copyAnswers (s : Fin T → V) (L : List (Table V T)) (i : ℕ) (rest : List V → V) (h : List V) :
    V :=
  if hr : h.length < T then
    ((fitting s ⟨h.length, hr⟩ L)[i]?).elim (rest h) fun τ => answerOf s τ h
  else rest h

/-- The mean outcome of one replay on each of the first `N` copies. -/
noncomputable def copyMean (g : List V → ℝ) (s : Fin T → V) (t : Fin T) (a : V) (N : ℕ)
    (L : List (Table V T)) (rest : Fin N → List V → V) : ℝ :=
  avg fun i : Fin N => lateOutcome g s t a (copyAnswers s L i (rest i))

theorem length_fitting (s : Fin T → V) (r : Fin T) (L : List (Table V T)) :
    (fitting s r L).length = fitCount s r L := List.countP_eq_length_filter.symm

/-- If enough noises have fitted, the answers `rest` are not used. -/
theorem copyMean_of_full {g : List V → ℝ} {s : Fin T → V} {t : Fin T} {a : V} {N : ℕ}
    {L : List (Table V T)} (full : ∀ r, t < r → N ≤ fitCount s r L)
    (rest rest' : Fin N → List V → V) :
    copyMean g s t a N L rest = copyMean g s t a N L rest' := by
  unfold copyMean avg
  congr 1
  refine Finset.sum_congr rfl fun i _ => lateOutcome_congr fun h low high => ?_
  have enough : (i : ℕ) < (fitting s ⟨h.length, high⟩ L).length := by
    rw [length_fitting]
    exact i.2.trans_le (full _ (Fin.lt_def.mpr low))
  simp only [copyAnswers, dite_eq_left high, List.getElem?_eq_getElem enough, Option.elim_some]

/-- A noise that does not fit changes no copy. -/
theorem copyAnswers_of_misfit {f : List V → U → V} {s : Fin T → V} {r : Fin T} {y : U}
    (misfit : f (before [] s r) y ≠ s r) (L : List (Table V T)) (i : ℕ) (rest : List V → V) :
    copyAnswers s (L ++ [tableOf f r y]) i rest = copyAnswers s L i rest := by
  have none (r' : Fin T) : fitting s r' [tableOf f r y] = [] := by
    simp [fitting, tableOf, recorded, misfit]
  funext h
  simp only [copyAnswers, fitting, List.filter_append]
  simp only [fitting] at none
  simp only [none, List.append_nil]

/-- Replace the noise of copy number `k` at step `r` by `y`, if there is such a copy. -/
def putNoise {N : ℕ} (k : ℕ) (r : Fin T) (y : U) (z : Fin N × Fin T → U) : Fin N × Fin T → U :=
  fun p => if (p.1 : ℕ) = k ∧ p.2 = r then y else z p

/-- A noise that fits is the next fitting noise of its step. So it replaces the filled-in noise of
the first copy that has no noise at this step yet. -/
theorem copyAnswers_of_fit {f : List V → U → V} {s : Fin T → V} {r : Fin T} {y : U}
    (fit : f (before [] s r) y = s r) (L : List (Table V T)) (a : V) {N : ℕ} (i : Fin N)
    (z : Fin N × Fin T → U) :
    copyAnswers s (L ++ [tableOf f r y]) i (answersOf f a fun r => z (i, r)) =
      copyAnswers s L i (answersOf f a fun r' => putNoise (fitCount s r L) r y z (i, r')) := by
  funext h
  by_cases hr : h.length < T
  swap
  · simp [copyAnswers, answersOf, hr]
  have new : fitting s ⟨h.length, hr⟩ (L ++ [tableOf f r y]) = fitting s ⟨h.length, hr⟩ L ++
      if r = ⟨h.length, hr⟩ then [tableOf f r y] else [] := by
    rw [fitting, List.filter_append]
    congr 1
    by_cases e : r = ⟨h.length, hr⟩
    · rw [ite_eq_left e, List.filter_eq_self]
      simpa [tableOf, recorded, e] using e ▸ fit
    · simp [tableOf, e]
  simp only [copyAnswers, answersOf, dite_eq_left hr, new]
  by_cases e : r = ⟨h.length, hr⟩
  · rw [ite_eq_left e]
    have count : (fitting s ⟨h.length, hr⟩ L).length = fitCount s r L := by
      rw [length_fitting, e]
    rcases lt_trichotomy (i : ℕ) (fitCount s r L) with lt | eq | gt
    · rw [List.getElem?_append_left (by rwa [count]),
        List.getElem?_eq_getElem (by rwa [count] : (i : ℕ) < _)]
      rfl
    · rw [eq, ← count, List.getElem?_concat_length, List.getElem?_eq_none le_rfl, Option.elim_some,
        Option.elim_none, count, putNoise, ite_eq_left ⟨eq, e.symm⟩, answerOf, tableOf,
        dite_eq_left (show h.length = r from (congrArg Fin.val e).symm)]
    · rw [List.getElem?_eq_none (by simp [count]; omega), List.getElem?_eq_none (by omega),
        Option.elim_none, Option.elim_none, putNoise, ite_eq_right fun h => gt.ne' h.1]
  · rw [ite_eq_right e, List.append_nil, putNoise, ite_eq_right fun h => e h.2.symm]

end Copies

/-! ### Filling in the missing noises -/

section Fill

variable {V : Type u} {U : Type v} {T : ℕ} [MeasurableSpace U] {μ : Measure U}
  {f : List V → U → V} {s : Fin T → V}

/-- One coordinate of an independent family may be drawn again. -/
theorem measurePreserving_update {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*}
    [MeasurableSpace X] (ν : ι → Measure X) [∀ i, IsProbabilityMeasure (ν i)] (j : ι) :
    MeasurePreserving (fun p : X × (ι → X) => Function.update p.2 j p.1)
      ((ν j).prod (Measure.pi ν)) (Measure.pi ν) := by
  have meas : Measurable fun p : X × (ι → X) => Function.update p.2 j p.1 := by
    refine measurable_pi_iff.mpr fun i => ?_
    by_cases h : i = j
    · subst h
      simpa using measurable_fst
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply i).comp measurable_snd
  refine ⟨meas, (Measure.pi_eq fun B hB => ?_).symm⟩
  have pre : (fun p : X × (ι → X) => Function.update p.2 j p.1) ⁻¹' Set.pi univ B =
      B j ×ˢ Set.pi univ (Function.update B j univ) := by
    ext ⟨x, z⟩
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h j, fun i => ?_⟩
      by_cases e : i = j
      · subst e
        simp
      · simpa [Function.update_of_ne e] using h i
    · rintro ⟨h, h'⟩ i
      by_cases e : i = j
      · subst e
        simpa using h
      · simpa [Function.update_of_ne e] using h' i
  rw [Measure.map_apply meas (MeasurableSet.univ_pi hB), pre, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ (fun i => ν i (B i)) (Finset.mem_univ j), Function.update_self,
    measure_univ, one_mul]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- The noises of `N` copies. They are independent, and the noise of step `r` has the law of a fresh
noise that fits. -/
noncomputable abbrev copyLaw (μ : Measure U) (f : List V → U → V) (s : Fin T → V) (N : ℕ) :
    Measure (Fin N × Fin T → U) :=
  Measure.pi fun p => noiseGiven μ f s p.2

variable [IsProbabilityMeasure μ]

/-- A fitting noise may be put in the place of a filled-in noise. -/
theorem measurePreserving_putNoise {K : TokenKernel V} (sampler : IsSampler K T μ f)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (N k : ℕ) (r : Fin T) :
    MeasurePreserving (fun p : U × (Fin N × Fin T → U) => putNoise k r p.1 p.2)
      ((noiseGiven μ f s r).prod (copyLaw μ f s N)) (copyLaw μ f s N) := by
  have prob (r : Fin T) := isProbabilityMeasure_noiseGiven sampler pos r
  have prob' (p : Fin N × Fin T) := prob p.2
  by_cases hk : k < N
  · have key := measurePreserving_update (fun p : Fin N × Fin T => noiseGiven μ f s p.2)
      (⟨k, hk⟩, r)
    convert key using 1
    funext p q
    by_cases e : q = (⟨k, hk⟩, r)
    · subst e
      simp [putNoise]
    · rw [Function.update_of_ne e, putNoise, ite_eq_right]
      rintro ⟨h, h'⟩
      exact e (Prod.ext (Fin.ext h) h')
  · have key := measurePreserving_snd (μ := noiseGiven μ f s r) (ν := copyLaw μ f s N)
    convert key using 1
    funext p q
    rw [putNoise, ite_eq_right]
    rintro ⟨h, _⟩
    exact hk (h ▸ q.1.2)

end Fill

/-! ### The chance of a wrong answer -/

section Chance

variable {V : Type u} {U : Type v} {T : ℕ} [Fintype V] [DecidableEq V] [MeasurableSpace U]
  {K : TokenKernel V} {μ : Measure U} {f : List V → U → V} {s : Fin T → V} {g : List V → ℝ}
  {t : Fin T} {a : V} {N : ℕ} {b ε : ℝ}

/-- The chance that the mean outcome of `N` copies differs from `b` by more than `ε`, if the tables
`L` have been seen and the missing noises are filled in with fresh noises that fit. -/
noncomputable def missChance (μ : Measure U) (f : List V → U → V) (g : List V → ℝ) (s : Fin T → V)
    (t : Fin T) (a : V) (N : ℕ) (b ε : ℝ) (L : List (Table V T)) : ℝ≥0∞ :=
  copyLaw μ f s N {z | ε < |copyMean g s t a N L (fun i => answersOf f a fun r => z (i, r)) - b|}

omit [DecidableEq V] in
/-- If all answers are measurable in a parameter, so is the outcome. -/
theorem measurable_lateOutcome {Z : Type*} [MeasurableSpace Z] {φ : Z → List V → V}
    (hφ : ∀ h x, MeasurableSet {z | φ z h = x}) :
    Measurable fun z => lateOutcome g s t a (φ z) := by
  intro B _
  have eq : (fun z => lateOutcome g s t a (φ z)) ⁻¹' B =
      ⋃ x ∈ {x : Fin (T - (t + 1)) → V | g (before [] s t ++ [a] ++ List.ofFn x) ∈ B},
        ⋂ i, {z | φ z (before (before [] s t ++ [a]) x i) = x i} := by
    ext z
    simp only [mem_preimage, lateOutcome, mem_iUnion, mem_iInter, Set.mem_ofPred_eq, exists_prop,
      ← rollout_eq_iff (fun h (_ : Unit) => φ z h) _ _ fun _ => (), exists_eq_right']
  rw [eq]
  exact .biUnion (Set.to_countable _) fun x _ => .iInter fun i => hφ _ _

theorem measurable_copyMean (fib : ∀ h, MeasurableFibres (f h)) (L : List (Table V T)) :
    Measurable fun z : Fin N × Fin T → U =>
      copyMean g s t a N L fun i => answersOf f a fun r => z (i, r) := by
  refine Measurable.div_const (Finset.measurable_sum _ fun i _ =>
    measurable_lateOutcome (Z := Fin N × Fin T → U) fun h x => ?_) _
  by_cases hr : h.length < T
  · simp only [copyAnswers, answersOf, dite_eq_left hr]
    cases (fitting s ⟨h.length, hr⟩ L)[(i : ℕ)]? with
    | some τ => exact MeasurableSet.const (answerOf s τ h = x)
    | none =>
      exact (measurable_pi_apply (X := fun _ : Fin N × Fin T => U) (i, ⟨h.length, hr⟩)) (fib h x)
  · simp only [copyAnswers, answersOf, dite_eq_right hr]
    exact .const _

theorem measurableSet_miss (fib : ∀ h, MeasurableFibres (f h)) (L : List (Table V T)) :
    MeasurableSet {z : Fin N × Fin T → U |
      ε < |copyMean g s t a N L (fun i => answersOf f a fun r => z (i, r)) - b|} :=
  measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((measurable_copyMean fib L).sub_const b))

variable [IsProbabilityMeasure μ]

/-- **One more noise does not change the chance on average.** -/
theorem lintegral_missChance_trial (sampler : IsSampler K T μ f)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (L : List (Table V T)) (r : Fin T) :
    ∫⁻ ω, missChance μ f g s t a N b ε (L ++ [tableOf f r (ω r 0)]) ∂supply μ T =
      missChance μ f g s t a N b ε L := by
  let _ : MeasurableSpace (Table V T) := ⊤
  have fib := sampler.fibres
  have prob (p : Fin N × Fin T) := isProbabilityMeasure_noiseGiven sampler pos p.2
  have prob' := isProbabilityMeasure_noiseGiven sampler pos r
  set C : Set U := {y | f (before [] s r) y = s r} with hC
  have hCm : MeasurableSet C := fib _ _
  have hC0 : μ C ≠ 0 := by
    intro zero
    have mass := measureReal_fits sampler s r
    rw [measureReal_def, zero, ENNReal.toReal_zero] at mass
    exact (pos r).ne mass
  have table : Measurable fun τ : Table V T => missChance μ f g s t a N b ε (L ++ [τ]) :=
    Measurable.of_discrete
  have meas : Measurable fun y => missChance μ f g s t a N b ε (L ++ [tableOf f r y]) :=
    table.comp (measurable_tableOf fib r)
  have law : noiseGiven μ f s r = ProbabilityTheory.cond μ C := by
    rw [noiseGiven, dite_eq_left r.2]
  -- the noise fits
  have fit : ∫⁻ y in C, missChance μ f g s t a N b ε (L ++ [tableOf f r y]) ∂μ =
      μ C * missChance μ f g s t a N b ε L := by
    have put (y : U) (hy : y ∈ C) : missChance μ f g s t a N b ε (L ++ [tableOf f r y]) =
        copyLaw μ f s N {z | ε < |copyMean g s t a N L (fun i => answersOf f a fun r' =>
          putNoise (fitCount s r L) r y z (i, r')) - b|} := by
      unfold missChance copyMean
      simp only [copyAnswers_of_fit hy]
    have pres := measurePreserving_putNoise sampler pos N (fitCount s r L) r
    have hE := measurableSet_miss (g := g) (s := s) (t := t) (a := a) (N := N) (b := b) (ε := ε)
      fib L
    have average : ∫⁻ y, copyLaw μ f s N {z | ε < |copyMean g s t a N L (fun i => answersOf f a
        fun r' => putNoise (fitCount s r L) r y z (i, r')) - b|} ∂noiseGiven μ f s r =
        missChance μ f g s t a N b ε L := by
      rw [missChance, ← pres.measure_preimage hE.nullMeasurableSet,
        Measure.prod_apply (pres.measurable hE)]
      rfl
    rw [setLIntegral_congr_fun hCm put, ← average, law, ProbabilityTheory.cond,
      lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hC0 (measure_ne_top μ C), one_mul]
  -- the noise does not fit
  have misfit : ∫⁻ y in Cᶜ, missChance μ f g s t a N b ε (L ++ [tableOf f r y]) ∂μ =
      missChance μ f g s t a N b ε L * μ Cᶜ := by
    rw [← setLIntegral_const]
    refine setLIntegral_congr_fun hCm.compl fun y hy => ?_
    unfold missChance copyMean
    simp only [copyAnswers_of_misfit hy]
  rw [(measurePreserving_next μ r).lintegral_comp meas, ← lintegral_add_compl _ hCm, fit, misfit,
    mul_comm (μ C), ← mul_add, measure_add_measure_compl hCm, measure_univ, mul_one]

/-- **At the start the chance of a wrong answer is small.** The copies are then independent, and the
mean outcome of a replay on one of them is the blame. -/
theorem missChance_nil_le (sampler : IsSampler K T μ f) (pos : ∀ r, 0 < K (before [] s r) (s r))
    (hg : ∀ h, g h ∈ Icc (0 : ℝ) 1) (hN : 0 < N) (hε : 0 ≤ ε) :
    missChance μ f g s t a N (blame μ f g s t a) ε [] ≤
      ENNReal.ofReal (2 * Real.exp (-2 * N * ε ^ 2)) := by
  have fib := sampler.fibres
  have prob (r : Fin T) := isProbabilityMeasure_noiseGiven sampler pos r
  have prob' (p : Fin N × Fin T) := prob p.2
  set ν := ProbabilityTheory.cond (tapeLaw μ T) {w | rollout f [] T w = s} with hν
  have law : ν = Measure.pi fun r : Fin T => noiseGiven μ f s r := cond_tapeLaw_eq_pi μ fib s
  have probν : IsProbabilityMeasure ν := by
    rw [law]
    infer_instance
  have split : MeasurePreserving (fun (z : Fin N × Fin T → U) i r => z (i, r)) (copyLaw μ f s N)
      (tapeLaw ν N) := by
    refine ⟨measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun r => measurable_pi_apply _, ?_⟩
    have h := Measure.infinitePi_map_curry fun (_ : Fin N) (r : Fin T) => noiseGiven μ f s r
    simp only [Measure.infinitePi_eq_pi] at h
    rw [tapeLaw, law]
    exact h
  have start (z : Fin N × Fin T → U) :
      copyMean g s t a N [] (fun i => answersOf f a fun r => z (i, r)) =
        (∑ i, lateReplay f g s t a fun r => z (i, r)) / N := by
    simp only [lateReplay_eq_lateOutcome]
    unfold copyMean avg
    congr 1
    refine Finset.sum_congr rfl fun i _ => lateOutcome_congr fun h _ high => ?_
    simp [copyAnswers, fitting, high]
  let X (i : Fin N) (y : Fin N → Fin T → U) : ℝ := lateReplay f g s t a (y i)
  have meas : Measurable fun y : Fin T → U => lateReplay f g s t a y := by
    simp only [lateReplay_eq_lateOutcome]
    refine measurable_lateOutcome fun h x => ?_
    by_cases hr : h.length < T
    · simp only [answersOf, dite_eq_left hr]
      exact (measurable_pi_apply (X := fun _ : Fin T => U) ⟨h.length, hr⟩) (fib h x)
    · simp only [answersOf, dite_eq_right hr]
      exact .const _
  have ind : iIndepFun X (tapeLaw ν N) :=
    (tapeLaw_iIndepFun ν N).comp (fun _ y => lateReplay f g s t a y) fun _ => meas
  have one : ∫ y, lateReplay f g s t a y ∂ν = blame μ f g s t a := by
    refine integral_congr_ae ?_
    filter_upwards [ProbabilityTheory.ae_cond_mem (measurableFibres_rollout f fib [] T s)] with y hy
    rw [ofFn_rollout_changed hy, lateReplay]
  have mean (i : Fin N) : ∫ y, X i y ∂tapeLaw ν N = blame μ f g s t a := by
    have key := integral_map (μ := tapeLaw ν N) (φ := fun y => y i)
      (measurable_pi_apply i).aemeasurable (by exact meas.aestronglyMeasurable)
    rw [tapeLaw_map_eval] at key
    rw [← one, key]
  have bound := measureReal_abs_mean_sub_ge_le (t := ε) ind
    (fun i => (meas.comp (measurable_pi_apply i)).aemeasurable) (lo := 0) (hi := 1)
    (fun i => Filter.Eventually.of_forall fun y => hg _) hε
  have hN' : (N : ℝ) ≠ 0 := by positivity
  simp only [mean, Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hN', sub_zero, one_pow, div_one] at bound
  have event : MeasurableSet {y : Fin N → Fin T → U |
      ε < |(∑ i, X i y) / N - blame μ f g s t a|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (Measurable.sub_const
      ((Finset.measurable_sum _ fun i _ => meas.comp (measurable_pi_apply i)).div_const _) _))
  simp only [missChance, start]
  calc _ = tapeLaw ν N {y | ε < |(∑ i, X i y) / N - blame μ f g s t a|} :=
        split.measure_preimage event.nullMeasurableSet
    _ ≤ tapeLaw ν N {y | ε ≤ |(∑ i, X i y) / N - blame μ f g s t a|} :=
        measure_mono fun y (hy : ε < _) => hy.le
    _ ≤ _ := by
        rw [← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal bound

end Chance

end WhichStep.Replay
