module

public import WhichStep.Replay.LooksStatement

/-! # Looks at a run whose random numbers are lost

A look is a finite recipe of trials. This file carries facts about one trial over to a whole look.
`LooksCollecting` carries facts about one look over to a method that buys looks.

* `lookMeans`: how many noises the usual looks show to the history of the run.
* `mixedSupply`, `isRenewing_tryNext`: a supply of noises of which one part is known. After a trial
  the rest of the supply is as good as new. If nothing is known, it is the plain supply
  (`mixedSupply_unit`).
* `lintegral_read_eq`: so the rest of the supply is also as good as new after every look.
* `lintegral_sum_read`: what a look brings on average, if every trial of step `r` brings `m r`.
* `lintegral_elog_read_le`: what a look tells at most about the law of the supply, if a trial of
  step `r` tells at most `D r`.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory ProbabilityTheory Set
open Basic.Sampling (MeasurableFibres)
open Basic.Sequence (before measurePreserving_infinitePi_head_tail)
open Basic.Testing
open scoped ENNReal

universe u v w z

/-! ### The means of the usual looks -/

namespace Look

variable {T : ℕ} (α : Fin T → ℝ)

theorem brings_trial (i : Fin T) (next : Bool → Look T) (r : Fin T) :
    (trial i next).brings α r = (if i = r then 1 else 0) + α i * (next true).brings α r +
      (1 - α i) * (next false).brings α r := rfl

@[simp] theorem brings_done (r : Fin T) : (done : Look T).brings α r = 0 := rfl

variable {α}

/-- No look shows a negative number of noises. -/
theorem brings_nonneg (hα : ∀ r, α r ∈ Icc (0 : ℝ) 1) (w : Look T) (r : Fin T) :
    0 ≤ w.brings α r := by
  induction w with
  | done => exact le_rfl
  | trial i next ih =>
    rw [brings_trial]
    have h1 := mul_nonneg (hα i).1 (ih true)
    have h2 := mul_nonneg (sub_nonneg.mpr (hα i).2) (ih false)
    have h3 : (0 : ℝ) ≤ if i = r then 1 else 0 := by split_ifs <;> norm_num
    linarith

variable (α)

theorem brings_draw (i r : Fin T) : (draw i).brings α r = if r = i then 1 else 0 := by
  simp [draw, brings_trial, eq_comm]

theorem brings_tokens (i r : Fin T) (k : ℕ) :
    (tokens i k).brings α r = if r = i then (k : ℝ) else 0 := by
  induction k with
  | zero => simp [tokens]
  | succ k ih =>
    rw [tokens, brings_trial, ih]
    by_cases h : r = i
    · simp only [h, ite_true]
      push_cast
      ring
    · simp [h, Ne.symm h]

theorem brings_each (l : List (Fin T)) (r : Fin T) : (each l).brings α r = l.count r := by
  induction l with
  | nil => simp [each]
  | cons i l ih =>
    rw [each, brings_trial, ih, List.count_cons]
    by_cases h : i = r
    · simp only [h, ite_true, beq_self_eq_true]
      push_cast
      ring
    · simp only [h, ite_false, beq_iff_eq]
      push_cast
      ring

theorem brings_sweep (t r : Fin T) : (sweep t).brings α r = if t < r then 1 else 0 := by
  rw [sweep, brings_each]
  by_cases h : t < r
  · rw [ite_eq_left h, List.count_eq_one_of_mem ((List.nodup_finRange T).filter _)
      (by simp [h])]
    norm_num
  · rw [ite_eq_right h, List.count_eq_zero_of_not_mem (by simp [h])]
    norm_num

/-- If the steps are tried in order until a noise does not fit, then step `r` is reached if all
earlier noises fit. -/
theorem brings_whileFits {l : List (Fin T)} (hl : l.Pairwise (· < ·)) (r : Fin T) :
    (whileFits l).brings α r = if r ∈ l then ((l.filter (· < r)).map α).prod else 0 := by
  induction l with
  | nil => simp [whileFits]
  | cons i l ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp hl
    rw [whileFits, brings_trial]
    simp only [ite_true, Bool.false_eq_true, ite_false, brings_done, mul_zero, add_zero]
    rw [ih rest]
    by_cases h : i = r
    · subst h
      have none : l.filter (· < i) = [] :=
        List.filter_eq_nil_iff.mpr fun j hj => by simpa using (first j hj).le
      have out : i ∉ l := fun hi => lt_irrefl i (first i hi)
      simp [none, out]
    · by_cases hr : r ∈ l
      · simp [h, hr, first r hr]
      · simp [h, hr, Ne.symm h]

theorem brings_goOn (i r : Fin T) :
    (goOn i).brings α r = if i ≤ r then ∏ j ∈ Finset.Ico i r, α j else 0 := by
  classical
  rw [goOn, brings_whileFits α ((List.pairwise_lt_finRange T).filter _)]
  by_cases h : i ≤ r
  · have mem : r ∈ (List.finRange T).filter (i ≤ ·) := by simp [h]
    rw [ite_eq_left mem, ite_eq_left h,
      ← List.prod_toFinset α (((List.nodup_finRange T).filter _).filter _)]
    exact Finset.prod_congr (by ext j; simp [and_comm]) fun _ _ => rfl
  · rw [ite_eq_right h, ite_eq_right (by simp [h])]

end Look

theorem lookMeans : LookMeans := fun α i r =>
  ⟨Look.brings_draw α i r, Look.brings_tokens α i r, Look.brings_sweep α i r,
    Look.brings_goOn α i r⟩

/-! ### The supply after a trial -/

section Supply

variable {U : Type v} {X : Type*} {Y : Type*} {T : ℕ} [MeasurableSpace U] [MeasurableSpace X]

/-- The next noise of step `r` and the supply that is left are independent, and the supply that is
left has the same law as the whole supply. -/
theorem measurePreserving_useUp (μ : Measure U) [IsProbabilityMeasure μ] (r : Fin T) :
    MeasurePreserving (fun ω : Fin T → ℕ → U => (ω r 0, useUp r ω)) (supply μ T)
      (μ.prod (supply μ T)) := by
  cases T with
  | zero => exact r.elim0
  | succ n =>
    have apart : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ => ℕ → U) r)
        (supply μ (n + 1)) ((freshNoise μ).prod (supply μ n)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => freshNoise μ) r
    have head := (measurePreserving_infinitePi_head_tail μ).prod (.id (supply μ n))
    have assoc := measurePreserving_prodAssoc μ (freshNoise μ) (supply μ n)
    have back := (MeasurePreserving.id μ).prod apart.symm
    convert back.comp (assoc.comp (head.comp apart)) using 1
    funext ω
    refine Prod.ext rfl ?_
    change useUp r ω = Fin.insertNthEquiv (fun _ => ℕ → U) r (fun k => ω r (k + 1), r.removeNth ω)
    rw [Fin.insertNthEquiv_apply, Fin.insertNth_removeNth]
    rfl

/-- The next noise of step `r` has the law `μ`. -/
theorem measurePreserving_next (μ : Measure U) [IsProbabilityMeasure μ] (r : Fin T) :
    MeasurePreserving (fun ω : Fin T → ℕ → U => ω r 0) (supply μ T) μ :=
  measurePreserving_fst.comp (measurePreserving_useUp μ r)

theorem measurable_useUp (r : Fin T) : Measurable (useUp r : (Fin T → ℕ → U) → _) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases h : i = r
  · subst h
    simp only [useUp, Function.update_self]
    exact measurable_pi_iff.mpr fun k => (measurable_pi_apply (k + 1)).comp (measurable_pi_apply i)
  · simp only [useUp, Function.update_of_ne h]
    exact measurable_pi_apply i

/-- A supply of noises that are partly known. The noise number `k` of step `r` is made from its
known part `σ r k` and from a fresh number of law `ν`. -/
noncomputable def mixedSupply (mix : Y → X → U) (ν : Measure X) (σ : Fin T → ℕ → Y) :
    Measure (Fin T → ℕ → U) :=
  (supply ν T).map fun x r k => mix (σ r k) (x r k)

/-- If nothing is known, this is the plain supply. -/
theorem mixedSupply_unit (μ : Measure U) (σ : Fin T → ℕ → Unit) :
    mixedSupply (fun _ z => z) μ σ = supply μ T := Measure.map_id

variable {mix : Y → X → U} {ν : Measure X}

theorem measurable_mix (hmix : ∀ y, Measurable (mix y)) (σ : Fin T → ℕ → Y) :
    Measurable fun (x : Fin T → ℕ → X) r k => mix (σ r k) (x r k) :=
  measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun k =>
    (hmix _).comp ((measurable_pi_apply k).comp (measurable_pi_apply r))

instance [IsProbabilityMeasure ν] (σ : Fin T → ℕ → Y) :
    IsProbabilityMeasure (mixedSupply mix ν σ) := by
  unfold mixedSupply
  infer_instance

omit [MeasurableSpace U] [MeasurableSpace X] in
/-- To use up a noise is to use up both of its parts. -/
theorem useUp_mix (σ : Fin T → ℕ → Y) (x : Fin T → ℕ → X) (r : Fin T) :
    useUp r (fun i k => mix (σ i k) (x i k)) = fun i k => mix (useUp r σ i k) (useUp r x i k) := by
  funext i k
  by_cases h : i = r
  · subst h
    simp [useUp]
  · simp [useUp, Function.update_of_ne h]

end Supply

/-! ### One trial -/

section Trial

variable {V : Type u} {U : Type v} {T : ℕ}

/-- One trial of step `r`: the answers of its next noise, and the supply that is left. -/
def tryNext (f : List V → U → V) (r : Fin T) (ω : Fin T → ℕ → U) :
    Table V T × (Fin T → ℕ → U) :=
  (tableOf f r (ω r 0), useUp r ω)

/-- Whether the noise with the answers `τ` fits the run. -/
def fits [DecidableEq V] (s : Fin T → V) (τ : Table V T) : Bool :=
  decide (τ.2 (recorded s τ.1) = s τ.1)

variable [Fintype V] {X : Type*} {Y : Type*} [MeasurableSpace U] [MeasurableSpace X]

/-- All sets of tables are measurable. -/
local instance : MeasurableSpace (Table V T) := ⊤

theorem measurable_tableOf {f : List V → U → V} (fib : ∀ h, MeasurableFibres (f h)) (r : Fin T) :
    Measurable (tableOf f r : U → Table V T) := by
  classical
  refine measurable_to_countable' fun ⟨r', φ⟩ => ?_
  by_cases h : r = r'
  · subst h
    have eq : tableOf f r ⁻¹' {(⟨r, φ⟩ : Table V T)} = ⋂ h, {z | f h.1 z = φ h} := by
      ext z
      simp [tableOf, funext_iff]
    rw [eq]
    exact .iInter fun h => fib h.1 (φ h)
  · have eq : tableOf f r ⁻¹' {(⟨r', φ⟩ : Table V T)} = ∅ := by
      ext z
      simp [tableOf, h]
    rw [eq]
    exact .empty

theorem measurable_tryNext {f : List V → U → V} (fib : ∀ h, MeasurableFibres (f h)) (r : Fin T) :
    Measurable (tryNext f r) :=
  ((measurable_tableOf fib r).comp ((measurable_pi_apply 0).comp (measurable_pi_apply r))).prodMk
    (measurable_useUp r)

/-- **After a trial the supply is as good as new.** This holds also if one part of the noises is
known. -/
theorem isRenewing_tryNext {f : List V → U → V} (fib : ∀ h, MeasurableFibres (f h))
    {mix : Y → X → U} (hmix : ∀ y, Measurable (mix y)) (ν : Measure X) [IsProbabilityMeasure ν] :
    IsRenewing (mixedSupply mix ν) (tryNext (T := T) f) fun σ r _ => useUp r σ where
  measurable := measurable_tryNext fib
  law σ r F hF := by
    have table : Measurable fun z => tableOf (T := T) f r (mix (σ r 0) z) :=
      (measurable_tableOf fib r).comp (hmix _)
    have meas : Measurable fun ω : Fin T → ℕ → U => F (tryNext f r ω).1 (tryNext f r ω).2 := by
      have pair : Measurable fun p : Table V T × (Fin T → ℕ → U) => F p.1 p.2 :=
        measurable_from_prod_countable_right hF
      exact pair.comp (measurable_tryNext fib r)
    have meas' : Measurable fun p : X × (Fin T → ℕ → X) =>
        F (tableOf f r (mix (σ r 0) p.1)) fun i k => mix (useUp r σ i k) (p.2 i k) := by
      have pair : Measurable fun p : Table V T × (Fin T → ℕ → X) =>
          F p.1 fun i k => mix (useUp r σ i k) (p.2 i k) :=
        measurable_from_prod_countable_right fun τ => (hF τ).comp (measurable_mix hmix _)
      exact pair.comp ((table.comp measurable_fst).prodMk measurable_snd)
    have rest (τ : Table V T) : ∫⁻ ω', F τ ω' ∂mixedSupply mix ν (useUp r σ) =
        ∫⁻ x, F τ (fun i k => mix (useUp r σ i k) (x i k)) ∂supply ν T :=
      lintegral_map (hF τ) (measurable_mix hmix _)
    have outer : Measurable fun ω : Fin T → ℕ → U =>
        ∫⁻ x, F (tryNext f r ω).1 (fun i k => mix (useUp r σ i k) (x i k)) ∂supply ν T :=
      (Measurable.of_discrete (f := fun τ : Table V T =>
        ∫⁻ x, F τ (fun i k => mix (useUp r σ i k) (x i k)) ∂supply ν T)).comp
        (measurable_tryNext fib r).fst
    simp only [rest]
    rw [mixedSupply, lintegral_map meas (measurable_mix hmix σ),
      lintegral_map outer (measurable_mix hmix σ)]
    calc _ = ∫⁻ x : Fin T → ℕ → X, F (tableOf f r (mix (σ r 0) (x r 0)))
            (fun i k => mix (useUp r σ i k) (useUp r x i k)) ∂supply ν T := by
          simp only [tryNext, useUp_mix]
      _ = ∫⁻ p, F (tableOf f r (mix (σ r 0) p.1)) (fun i k => mix (useUp r σ i k) (p.2 i k))
            ∂ν.prod (supply ν T) := (measurePreserving_useUp ν r).lintegral_comp meas'
      _ = ∫⁻ z, ∫⁻ x, F (tableOf f r (mix (σ r 0) z)) (fun i k => mix (useUp r σ i k) (x i k))
            ∂supply ν T ∂ν := lintegral_prod _ meas'.aemeasurable
      _ = _ := ((measurePreserving_next ν r).lintegral_comp
            ((Measurable.of_discrete (f := fun τ : Table V T =>
              ∫⁻ x, F τ (fun i k => mix (useUp r σ i k) (x i k)) ∂supply ν T)).comp table)).symm

end Trial

/-! ### One look -/

section OneLook

variable {V : Type u} {U : Type v} {T : ℕ} [Fintype V] [DecidableEq V] [MeasurableSpace U]
  {f : List V → U → V} {s : Fin T → V} {S : Type*} {P Q : S → Measure (Fin T → ℕ → U)}
  {step : S → Fin T → S}

local instance : MeasurableSpace (Table V T) := ⊤

local instance : MeasurableSpace (List (Table V T)) := ⊤

/-- What is known about the supply after noises with the answers `l` have been used up. -/
def stepAll (step : S → Fin T → S) (σ : S) (l : List (Table V T)) : S :=
  l.foldl (fun σ τ => step σ τ.1) σ

theorem measurable_read (fib : ∀ h, MeasurableFibres (f h)) (w : Look T) :
    Measurable (w.read f s) := by
  induction w with
  | done => exact measurable_const.prodMk measurable_id
  | trial r next ih =>
    have pair : Measurable fun p : Table V T × (Fin T → ℕ → U) =>
        (p.1 :: ((next (fits s p.1)).read f s p.2).1, ((next (fits s p.1)).read f s p.2).2) :=
      measurable_from_prod_countable_right fun τ =>
        ((Measurable.of_discrete (f := (τ :: ·))).comp (ih (fits s τ)).fst).prodMk
          (ih (fits s τ)).snd
    exact pair.comp (measurable_tryNext fib r)

/-- The first trial of a look, and what comes after it. -/
theorem lintegral_read_trial (renew : IsRenewing P (tryNext f) fun σ r _ => step σ r)
    (fib : ∀ h, MeasurableFibres (f h)) {G : List (Table V T) × (Fin T → ℕ → U) → ℝ≥0∞}
    (hG : Measurable G) (r : Fin T) (next : Bool → Look T) (σ : S) :
    ∫⁻ ω, G ((Look.trial r next).read f s ω) ∂P σ =
      ∫⁻ ω, ∫⁻ ω', G (tableOf f r (ω r 0) :: ((next (fits s (tableOf f r (ω r 0)))).read f s ω').1,
        ((next (fits s (tableOf f r (ω r 0)))).read f s ω').2) ∂P (step σ r) ∂P σ :=
  renew.law σ r (fun τ ω' => G (τ :: ((next (fits s τ)).read f s ω').1,
    ((next (fits s τ)).read f s ω').2)) fun τ => hG.comp
      (((Measurable.of_discrete (f := (τ :: ·))).comp (measurable_read fib _).fst).prodMk
        (measurable_read fib _).snd)

variable [∀ σ, IsProbabilityMeasure (P σ)] [∀ σ, IsProbabilityMeasure (Q σ)]

/-- **After a look the supply is as good as new.** -/
theorem lintegral_read_eq (renew : IsRenewing P (tryNext f) fun σ r _ => step σ r)
    (fib : ∀ h, MeasurableFibres (f h)) (w : Look T) (σ : S)
    {F : List (Table V T) → (Fin T → ℕ → U) → ℝ≥0∞} (hF : ∀ l, Measurable (F l)) :
    ∫⁻ ω, F (w.read f s ω).1 (w.read f s ω).2 ∂P σ =
      ∫⁻ ω, ∫⁻ ω', F (w.read f s ω).1 ω' ∂P (stepAll step σ (w.read f s ω).1) ∂P σ := by
  induction w generalizing σ F with
  | done => simp [Look.read, stepAll]
  | trial r next ih =>
    rw [lintegral_read_trial renew fib (G := fun p => F p.1 p.2)
        (measurable_from_prod_countable_right hF) r next σ,
      lintegral_read_trial renew fib (G := fun p => ∫⁻ ω', F p.1 ω' ∂P (stepAll step σ p.1))
        ((Measurable.of_discrete (f := fun l => ∫⁻ ω', F l ω' ∂P (stepAll step σ l))).comp
          measurable_fst) r next σ]
    exact lintegral_congr fun ω => ih _ (step σ r) (F := fun l => F (tableOf f r (ω r 0) :: l))
      fun l => hF _

omit [Fintype V] [DecidableEq V] in
theorem measurableSet_fits (fib : ∀ h, MeasurableFibres (f h)) (r : Fin T) :
    MeasurableSet {ω : Fin T → ℕ → U | f (before [] s r) (ω r 0) = s r} := by
  have first : Measurable fun ω : Fin T → ℕ → U => ω r 0 :=
    (measurable_pi_apply 0).comp (measurable_pi_apply r)
  exact first (fib (before [] s r) (s r))

variable {α : Fin T → ℝ}

omit [Fintype V] in
/-- The mean of a number that depends only on whether the next noise of step `r` fits. -/
theorem lintegral_fits (fib : ∀ h, MeasurableFibres (f h)) (hα : ∀ r, α r ∈ Icc (0 : ℝ) 1)
    (fit : ∀ σ r, P σ {ω | f (before [] s r) (ω r 0) = s r} = ENNReal.ofReal (α r))
    (E : Bool → ℝ≥0∞) (r : Fin T) (σ : S) :
    ∫⁻ ω, E (fits s (tableOf f r (ω r 0))) ∂P σ =
      ENNReal.ofReal (α r) * E true + ENNReal.ofReal (1 - α r) * E false := by
  have meas := measurableSet_fits (s := s) fib r
  have split (ω : Fin T → ℕ → U) : E (fits s (tableOf f r (ω r 0))) =
      {ω : Fin T → ℕ → U | f (before [] s r) (ω r 0) = s r}.indicator (fun _ => E true) ω +
        {ω : Fin T → ℕ → U | f (before [] s r) (ω r 0) = s r}ᶜ.indicator (fun _ => E false) ω := by
    by_cases h : f (before [] s r) (ω r 0) = s r
    · have : fits s (tableOf f r (ω r 0)) = true := decide_eq_true h
      simp [this, h]
    · have : fits s (tableOf f r (ω r 0)) = false := decide_eq_false h
      simp [this, h]
  simp only [split]
  rw [lintegral_add_left (measurable_const.indicator meas), lintegral_indicator_const meas,
    lintegral_indicator_const meas.compl, prob_compl_eq_one_sub meas, fit, mul_comm,
    mul_comm (E false), ENNReal.ofReal_sub _ (hα r).1, ENNReal.ofReal_one]

/-- The weighted sum of the means of a look that starts with a trial of step `i`. -/
theorem sum_mul_brings_trial (hα : ∀ r, α r ∈ Icc (0 : ℝ) 1) (m : Fin T → ℝ≥0∞) (i : Fin T)
    (next : Bool → Look T) :
    ∑ r, m r * ENNReal.ofReal ((Look.trial i next).brings α r) =
      m i + (ENNReal.ofReal (α i) * ∑ r, m r * ENNReal.ofReal ((next true).brings α r) +
        ENNReal.ofReal (1 - α i) * ∑ r, m r * ENNReal.ofReal ((next false).brings α r)) := by
  have h1 := (hα i).1
  have h2 := sub_nonneg.mpr (hα i).2
  have term (r : Fin T) : m r * ENNReal.ofReal ((Look.trial i next).brings α r) =
      (if i = r then m r else 0) +
        (ENNReal.ofReal (α i) * (m r * ENNReal.ofReal ((next true).brings α r)) +
          ENNReal.ofReal (1 - α i) * (m r * ENNReal.ofReal ((next false).brings α r))) := by
    have p1 := mul_nonneg h1 ((next true).brings_nonneg hα r)
    have p2 := mul_nonneg h2 ((next false).brings_nonneg hα r)
    have p3 : (0 : ℝ) ≤ if i = r then 1 else 0 := by split_ifs <;> norm_num
    rw [Look.brings_trial, ENNReal.ofReal_add (add_nonneg p3 p1) p2, ENNReal.ofReal_add p3 p1,
      ENNReal.ofReal_mul h1, ENNReal.ofReal_mul h2]
    split_ifs
    · rw [ENNReal.ofReal_one]
      ring
    · rw [ENNReal.ofReal_zero]
      ring
  simp only [term, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

/-- **What a look brings on average.** If in every state a trial of step `r` brings `m r` on
average, and if it fits with probability `α r`, then a look brings on average the sum of `m r` times
the mean number of its trials of step `r`. -/
theorem lintegral_sum_read (renew : IsRenewing P (tryNext f) fun σ r _ => step σ r)
    (fib : ∀ h, MeasurableFibres (f h)) (hα : ∀ r, α r ∈ Icc (0 : ℝ) 1)
    (fit : ∀ σ r, P σ {ω | f (before [] s r) (ω r 0) = s r} = ENNReal.ofReal (α r))
    {ψ : Table V T → ℝ≥0∞} {m : Fin T → ℝ≥0∞}
    (mean : ∀ σ r, ∫⁻ ω, ψ (tableOf f r (ω r 0)) ∂P σ = m r) (w : Look T) (σ : S) :
    ∫⁻ ω, ((w.read f s ω).1.map ψ).sum ∂P σ = ∑ r, m r * ENNReal.ofReal (w.brings α r) := by
  induction w generalizing σ with
  | done => simp [Look.read]
  | trial i next ih =>
    have first : Measurable fun ω : Fin T → ℕ → U => ψ (tableOf f i (ω i 0)) :=
      (Measurable.of_discrete (f := ψ)).comp (measurable_tryNext fib i).fst
    rw [lintegral_read_trial renew fib (G := fun p => (p.1.map ψ).sum)
      ((Measurable.of_discrete (f := fun l : List (Table V T) => (l.map ψ).sum)).comp
        measurable_fst) i next σ]
    simp only [List.map_cons, List.sum_cons]
    have inner (ω : Fin T → ℕ → U) : ∫⁻ ω', (ψ (tableOf f i (ω i 0)) +
          (((next (fits s (tableOf f i (ω i 0)))).read f s ω').1.map ψ).sum) ∂P (step σ i) =
        ψ (tableOf f i (ω i 0)) + ∑ r, m r *
          ENNReal.ofReal ((next (fits s (tableOf f i (ω i 0)))).brings α r) := by
      rw [lintegral_add_left measurable_const, ih, lintegral_const, measure_univ, mul_one]
    simp only [inner]
    rw [lintegral_add_left first, mean, sum_mul_brings_trial hα,
      lintegral_fits fib hα fit (fun b => ∑ r, m r * ENNReal.ofReal ((next b).brings α r))]

/-- **What a look tells.** Suppose that in every state a trial of step `r` tells at most `D r` about
whether the law of the supply is `P` or `Q`, and that it fits with probability `α r` under `P`. Then
a look tells at most the sum of `D r` times the mean number of its trials of step `r`. -/
theorem lintegral_elog_read_le (hP : IsRenewing P (tryNext f) fun σ r _ => step σ r)
    (hQ : IsRenewing Q (tryNext f) fun σ r _ => step σ r)
    (fib : ∀ h, MeasurableFibres (f h)) (hα : ∀ r, α r ∈ Icc (0 : ℝ) 1)
    (fit : ∀ σ r, P σ {ω | f (before [] s r) (ω r 0) = s r} = ENNReal.ofReal (α r))
    {D : Fin T → ℝ≥0∞} (tell : TellAtMost P Q (tryNext f) D) {C : ℝ≥0∞} (hC : C ≠ ∞) (w : Look T)
    {Z : List (Table V T) → ℝ≥0∞} (one : ∀ l, 1 ≤ Z l) (bound : ∀ l, Z l ≤ C) (σ : S) :
    ∫⁻ ω, elog (Z (w.read f s ω).1) ∂P σ ≤
      ∑ r, D r * ENNReal.ofReal (w.brings α r) + elog (∫⁻ ω, Z (w.read f s ω).1 ∂Q σ) := by
  induction w generalizing σ Z with
  | done => simp [Look.read]
  | trial i next ih =>
    set Z' : Table V T → ℝ≥0∞ := fun τ =>
      ∫⁻ ω', Z (τ :: ((next (fits s τ)).read f s ω').1) ∂Q (step σ i) with hZ'
    have oneZ (τ : Table V T) : 1 ≤ Z' τ := by
      calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂Q (step σ i) := by simp
        _ ≤ Z' τ := lintegral_mono fun ω' => one _
    have boundZ (τ : Table V T) : Z' τ ≤ C := by
      calc Z' τ ≤ ∫⁻ _, C ∂Q (step σ i) := lintegral_mono fun ω' => bound _
        _ = C := by simp
    have meas : Measurable fun ω : Fin T → ℕ → U => elog (Z' (tableOf f i (ω i 0))) :=
      (Measurable.of_discrete (f := fun τ => elog (Z' τ))).comp (measurable_tryNext fib i).fst
    rw [lintegral_read_trial hP fib (G := fun p => elog (Z p.1))
        ((Measurable.of_discrete (f := fun l => elog (Z l))).comp measurable_fst) i next σ,
      lintegral_read_trial hQ fib (G := fun p => Z p.1)
        ((Measurable.of_discrete (f := Z)).comp measurable_fst) i next σ, sum_mul_brings_trial hα,
      ← lintegral_fits fib hα fit (fun b => ∑ r, D r * ENNReal.ofReal ((next b).brings α r)) i σ]
    calc _ ≤ ∫⁻ ω, (∑ r, D r * ENNReal.ofReal ((next (fits s (tableOf f i (ω i 0)))).brings α r) +
            elog (Z' (tableOf f i (ω i 0)))) ∂P σ :=
          lintegral_mono fun ω => ih _ (Z := fun l => Z (tableOf f i (ω i 0) :: l))
            (fun l => one _) (fun l => bound _) _
      _ = ∫⁻ ω, ∑ r, D r * ENNReal.ofReal ((next (fits s (tableOf f i (ω i 0)))).brings α r) ∂P σ +
            ∫⁻ ω, elog (Z' (tableOf f i (ω i 0))) ∂P σ := lintegral_add_right _ meas
      _ ≤ ∫⁻ ω, ∑ r, D r * ENNReal.ofReal ((next (fits s (tableOf f i (ω i 0)))).brings α r) ∂P σ +
            (D i + elog (∫⁻ ω, Z' (tableOf f i (ω i 0)) ∂Q σ)) := by
          gcongr
          exact tell σ i Z' oneZ ⟨C, hC, boundZ⟩
      _ = _ := by ring

end OneLook

end WhichStep.Replay
