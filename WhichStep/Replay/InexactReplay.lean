module

public import WhichStep.Basic.Analysis
public import WhichStep.Replay.InexactReplayStatement
public import WhichStep.Replay.Revival

/-! # Replays on an engine that does not always repeat itself

Two runs on one tape of independent noises agree as long as no step makes a fault. Before a step
both stand at the same history, which does not depend on the noise of this step. So the chance that
they agree to the end is at least the product of the chances that the single steps make no fault
(`prod_le_pi_rollout_eq`). The noises of the steps may have different laws.

The exact replay of a change and the replay on an engine are two such runs, once the steps before
the change are taken from the run itself (`merged`). This holds also for a change that looks at the
run up to its own step (`pi_real_lateRun_ne_le`). For fresh noises the bound is
`inexactReplayOnAverage`. Given the run, the noise of step `r` is conditioned on an event of
probability `α r`, and a fault becomes more likely by a factor of at most `1 / α r`
(`noiseGiven_real_le`). This gives `inexactReplay`.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory ProbabilityTheory Set
open Basic.Analysis (one_sub_prod_le_sum_one_sub)
open Basic.Probability (measureReal_cond_eq_div)
open Basic.Sampling (MeasurableFibres)
open Basic.Sequence (TokenKernel before measurableFibres_rollout rollout rolloutList
  rolloutList_append rolloutList_cons rolloutList_ofFn tapeLaw)
open scoped ENNReal

universe u v

/-! ### Two runs on one tape -/

section Tape

variable {V : Type u} [Countable V] {U : Type v} [MeasurableSpace U] {f e : List V → U → V}

/-- **Two runs on one tape.** The noises of the steps are independent, and the noise of step `i` has
the law `ν i`. At every history that has the length of step `i`, the steps `e` and `f` answer
differently with probability at most `δ i`. Then the two runs from `h` are equal with probability at
least `∏ (1 - δ i)`. -/
theorem prod_le_pi_rollout_eq {n : ℕ} (ν : Fin n → Measure U) [∀ i, IsProbabilityMeasure (ν i)]
    (hf : ∀ h, MeasurableFibres (f h)) (he : ∀ h, MeasurableFibres (e h)) (h : List V)
    {δ : Fin n → ℝ} (le_one : ∀ i, δ i ≤ 1)
    (rare : ∀ (i : Fin n) (h' : List V), h'.length = h.length + i →
      (ν i).real {z | e h' z ≠ f h' z} ≤ δ i) :
    ENNReal.ofReal (∏ i, (1 - δ i)) ≤ Measure.pi ν {u | rollout e h n u = rollout f h n u} := by
  induction n generalizing h with
  | zero =>
    have all : {u : Fin 0 → U | rollout e h 0 u = rollout f h 0 u} = univ := by
      ext u
      simp [eq_iff_true_of_subsingleton]
    rw [all, measure_univ]
    simp
  | succ n ih =>
    let S : Set (U × (Fin n → U)) := {p | rollout e h (n + 1) (Fin.cons p.1 p.2) =
      rollout f h (n + 1) (Fin.cons p.1 p.2)}
    have whole : MeasurableSet {u : Fin (n + 1) → U | rollout e h (n + 1) u =
        rollout f h (n + 1) u} :=
      (measurableFibres_rollout e he h (n + 1)).measurableSet_eq
        (measurableFibres_rollout f hf h (n + 1))
    have cut : MeasurableEquiv.piFinSuccAbove (fun _ => U) 0 ⁻¹' S =
        {u : Fin (n + 1) → U | rollout e h (n + 1) u = rollout f h (n + 1) u} := by
      ext u
      have join : Fin.cons (u 0) (Fin.removeNth 0 u) = u := by
        rw [Fin.removeNth_zero, Fin.cons_self_tail]
      change rollout e h (n + 1) (Fin.cons (u 0) (Fin.removeNth 0 u)) =
        rollout f h (n + 1) (Fin.cons (u 0) (Fin.removeNth 0 u)) ↔ _
      rw [join]
      rfl
    have hS : MeasurableSet S :=
      (MeasurableEquiv.piFinSuccAbove (fun _ => U) 0).measurableSet_preimage.mp (cut ▸ whole)
    have slice (z : U) (hz : e h z = f h z) : Prod.mk z ⁻¹' S =
        {w | rollout e (h ++ [f h z]) n w = rollout f (h ++ [f h z]) n w} := by
      ext w
      simp [S, hz]
    have hA : MeasurableSet {z | e h z = f h z} := (he h).measurableSet_eq (hf h)
    have first : ENNReal.ofReal (1 - δ 0) ≤ ν 0 {z | e h z = f h z} := by
      have key := rare 0 h rfl
      have compl : {z | e h z ≠ f h z} = {z | e h z = f h z}ᶜ := rfl
      rw [compl, probReal_compl_eq_one_sub hA] at key
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    rw [← cut, (measurePreserving_piFinSuccAbove ν 0).measure_preimage hS.nullMeasurableSet,
      Measure.prod_apply hS, Fin.prod_univ_succ, ENNReal.ofReal_mul (by linarith [le_one 0])]
    calc _ ≤ ENNReal.ofReal (∏ i : Fin n, (1 - δ i.succ)) * ν 0 {z | e h z = f h z} := by
          rw [mul_comm]
          gcongr
      _ = ∫⁻ z, {z | e h z = f h z}.indicator
            (fun _ => ENNReal.ofReal (∏ i : Fin n, (1 - δ i.succ))) z ∂ν 0 :=
          (lintegral_indicator_const hA _).symm
      _ ≤ _ := lintegral_mono fun z => by
          by_cases hz : e h z = f h z
          · rw [indicator_of_mem (by exact hz), slice z hz]
            refine ih (fun j => ν (Fin.succAbove 0 j)) (h ++ [f h z]) (fun i => le_one _)
              fun i h' len => ?_
            refine rare i.succ h' ?_
            simp only [List.length_append, List.length_singleton] at len
            rw [len, Fin.val_succ]
            omega
          · rw [indicator_of_notMem (by exact hz)]
            exact zero_le

/-- The two runs from `h` differ with probability at most `1 - ∏ (1 - δ i)`. -/
theorem pi_real_rollout_ne_le {n : ℕ} (ν : Fin n → Measure U) [∀ i, IsProbabilityMeasure (ν i)]
    (hf : ∀ h, MeasurableFibres (f h)) (he : ∀ h, MeasurableFibres (e h)) (h : List V)
    {δ : Fin n → ℝ} (le_one : ∀ i, δ i ≤ 1)
    (rare : ∀ (i : Fin n) (h' : List V), h'.length = h.length + i →
      (ν i).real {z | e h' z ≠ f h' z} ≤ δ i) :
    (Measure.pi ν).real {u | rollout e h n u ≠ rollout f h n u} ≤ 1 - ∏ i, (1 - δ i) := by
  have key := prod_le_pi_rollout_eq ν hf he h le_one rare
  rw [← ofReal_measureReal, ENNReal.ofReal_le_ofReal_iff measureReal_nonneg] at key
  have compl : {u : Fin n → U | rollout e h n u ≠ rollout f h n u} =
      {u | rollout e h n u = rollout f h n u}ᶜ := rfl
  rw [compl, probReal_compl_eq_one_sub ((measurableFibres_rollout e he h n).measurableSet_eq
    (measurableFibres_rollout f hf h n))]
  linarith

end Tape

/-! ### The replay of a change as one run -/

section Merged

variable {V : Type u} {U : Type v}

/-- The history `h` with the change put in at step `t`. The new token is chosen from the tokens up
to step `t`. -/
def putIn (t : ℕ) (a : List V → V) (h : List V) : List V :=
  h.take t ++ [a (h.take (t + 1))] ++ h.drop (t + 1)

/-- The steps of a run that repeats the run of `f` up to step `t` and then answers with `e` to the
history with the change put in. -/
def merged (f e : List V → U → V) (t : ℕ) (a : List V → V) : List V → U → V :=
  fun h z => if h.length ≤ t then f h z else e (putIn t a h) z

private theorem rolloutList_congr_of_le {f f' : List V → U → V} (h : List V) (l : List U)
    (agree : ∀ h' : List V, h'.length < h.length + l.length → ∀ z, f h' z = f' h' z) :
    rolloutList f h l = rolloutList f' h l := by
  induction l generalizing h with
  | nil => rfl
  | cons z l ih =>
    rw [rolloutList_cons, rolloutList_cons, agree h (by simp) z, ih]
    intro h' len
    simp only [List.length_append, List.length_singleton] at len
    exact agree h' (by simp only [List.length_cons]; omega)

private theorem rolloutList_merged (f e : List V → U → V) {t : ℕ} (a : List V → V) {p : List V}
    (hp : p.length = t + 1) (w : List V) (l : List U) :
    rolloutList (merged f e t a) (p ++ w) l = rolloutList e (p.take t ++ [a p] ++ w) l := by
  induction l generalizing w with
  | nil => rfl
  | cons z l ih =>
    have now : merged f e t a (p ++ w) z = e (p.take t ++ [a p] ++ w) z := by
      have late : ¬ (p ++ w).length ≤ t := by rw [List.length_append]; omega
      rw [merged, ite_eq_right late, putIn, List.take_append_of_le_length (by omega),
        List.take_append_of_le_length hp.ge, List.take_of_length_le hp.le,
        List.drop_append_of_le_length hp.ge, List.drop_of_length_le hp.le, List.nil_append]
    rw [rolloutList_cons, rolloutList_cons, now, List.append_assoc p w, ih,
      List.append_assoc (p.take t ++ [a p]) w]

/-- The merged run is the run up to step `t`, followed by the later tokens of the replay. -/
theorem ofFn_rollout_merged (f e : List V → U → V) {T : ℕ} (t : Fin T) (a : List V → V)
    (u : Fin T → U) :
    List.ofFn (rollout (merged f e t a) [] T u) =
      (List.ofFn (rollout f [] T u)).take (t + 1) ++
        List.ofFn (rollout e (before [] (rollout f [] T u) t ++
          [a ((List.ofFn (rollout f [] T u)).take (t + 1))]) (T - (t + 1))
          fun i => u ⟨t + 1 + i, by omega⟩) := by
  have ht := t.isLt
  set p := (List.ofFn (rollout f [] T u)).take (t + 1) with hp
  have len : p.length = t + 1 := by
    rw [hp, List.length_take, List.length_ofFn]
    omega
  have start : before [] (rollout f [] T u) t = p.take t := by
    rw [before, hp, List.take_take, min_eq_left (Nat.le_succ _), List.nil_append]
  have late : (List.ofFn u).drop (t + 1) =
      List.ofFn fun i : Fin (T - (t + 1)) => u ⟨t + 1 + i, by omega⟩ := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp
  have early : rolloutList f [] ((List.ofFn u).take (t + 1)) = p := by
    have key := congrArg (List.take (t + 1))
      (rolloutList_append f [] ((List.ofFn u).take (t + 1)) ((List.ofFn u).drop (t + 1)))
    rw [List.take_append_drop, rolloutList_ofFn, List.take_append_of_le_length (by simp),
      List.take_of_length_le (l := rolloutList f [] ((List.ofFn u).take (t + 1))) (by simp)] at key
    exact key.symm
  have same : rolloutList (merged f e t a) [] ((List.ofFn u).take (t + 1)) = p := by
    rw [← early]
    refine rolloutList_congr_of_le [] _ fun h' hl z => ite_eq_left ?_
    simp only [List.length_nil, List.length_take, List.length_ofFn] at hl
    omega
  have rest := rolloutList_merged f e a len [] ((List.ofFn u).drop (t + 1))
  rw [List.append_nil, List.append_nil] at rest
  rw [← rolloutList_ofFn, ← List.take_append_drop (t + 1) (List.ofFn u), rolloutList_append,
    List.nil_append, same, rest, late, rolloutList_ofFn, start]

/-- If the merged runs with the sampler and with the engine agree, so do the two replays. -/
theorem lateRun_eq_of_merged {f e : List V → U → V} {T : ℕ} {t : Fin T} {a : List V → V}
    {u : Fin T → U}
    (same : rollout (merged f e t a) [] T u = rollout (merged f f t a) [] T u) :
    lateRun e (rollout f [] T u) t (a ((List.ofFn (rollout f [] T u)).take (t + 1))) u =
      lateRun f (rollout f [] T u) t (a ((List.ofFn (rollout f [] T u)).take (t + 1))) u := by
  have key := congrArg List.ofFn same
  rw [ofFn_rollout_merged, ofFn_rollout_merged] at key
  rw [lateRun, lateRun, List.append_cancel_left key]

variable [Countable V] [MeasurableSpace U]

/-- **The replay of a change that may look back.** The noises of the steps are independent, and the
noise of step `r` has the law `ν r`. After step `t` the engine makes a fault at step `r` with
probability at most `δ r`. Then the replay on the engine differs from the exact one with
probability at most `1 - ∏ (1 - δ r)`, where the product runs over the steps after `t`. -/
theorem pi_real_lateRun_ne_le {T : ℕ} (ν : Fin T → Measure U) [∀ i, IsProbabilityMeasure (ν i)]
    {f e : List V → U → V} (hf : ∀ h, MeasurableFibres (f h)) (he : ∀ h, MeasurableFibres (e h))
    (t : Fin T) (a : List V → V) {δ : ℕ → ℝ} (le_one : ∀ r, δ r ≤ 1)
    (rare : ∀ (r : Fin T) (h : List V), t < r → h.length = r →
      (ν r).real {z | e h z ≠ f h z} ≤ δ r) :
    (Measure.pi ν).real
        {u | lateRun e (rollout f [] T u) t (a ((List.ofFn (rollout f [] T u)).take (t + 1))) u ≠
          lateRun f (rollout f [] T u) t (a ((List.ofFn (rollout f [] T u)).take (t + 1))) u} ≤
      1 - ∏ r ∈ Finset.Ico (t.val + 1) T, (1 - δ r) := by
  have fibres {e : List V → U → V} (he : ∀ h, MeasurableFibres (e h)) (h : List V) :
      MeasurableFibres (merged f e t a h) := by
    unfold merged
    split
    · exact hf h
    · exact he _
  have cover :
      {u | lateRun e (rollout f [] T u) t (a ((List.ofFn (rollout f [] T u)).take (t + 1))) u ≠
        lateRun f (rollout f [] T u) t (a ((List.ofFn (rollout f [] T u)).take (t + 1))) u} ⊆
      {u | rollout (merged f e t a) [] T u ≠ rollout (merged f f t a) [] T u} :=
    fun u differ same => differ (lateRun_eq_of_merged same)
  refine (measureReal_mono cover).trans
    ((pi_real_rollout_ne_le ν (fibres hf) (fibres he) []
      (δ := fun i => if i.val ≤ t then 0 else δ i) (fun i => ?_) fun i h len => ?_).trans_eq ?_)
  · split
    · exact zero_le_one
    · exact le_one i
  · rw [List.length_nil, zero_add] at len
    by_cases hi : i.val ≤ t
    · have none : {z | merged f e t a h z ≠ merged f f t a h z} = ∅ := by
        ext z
        simp [merged, len, hi]
      rw [none, measureReal_empty, ite_eq_left hi]
    · have now : {z | merged f e t a h z ≠ merged f f t a h z} =
          {z | e (putIn t a h) z ≠ f (putIn t a h) z} := by
        ext z
        simp [merged, len, hi]
      rw [now, ite_eq_right hi]
      refine rare i _ (Fin.lt_def.mpr (by omega)) ?_
      have := i.isLt
      simp only [putIn, List.length_append, List.length_take, List.length_singleton,
        List.length_drop, len]
      omega
  · rw [Fin.prod_univ_eq_prod_range (fun i => 1 - if i ≤ t.val then 0 else δ i) T]
    congr 1
    refine (Finset.prod_subset_one_on_sdiff (fun r hr => ?_) (fun r hr => ?_) fun r hr => ?_).symm
    · exact Finset.mem_range.mpr (Finset.mem_Ico.mp hr).2
    · have := Finset.mem_sdiff.mp hr
      rw [Finset.mem_range, Finset.mem_Ico] at this
      rw [ite_eq_left (by omega), sub_zero]
    · rw [ite_eq_right (by have := Finset.mem_Ico.mp hr; omega)]

/-- The transcript of a replay has measurable fibres. -/
theorem measurableFibres_lateRun {f : List V → U → V} (hf : ∀ h, MeasurableFibres (f h)) {T : ℕ}
    (s : Fin T → V) (t : Fin T) (a : V) : MeasurableFibres (lateRun f s t a) := by
  intro y
  have later : Measurable fun (u : Fin T → U) (i : Fin (T - (t + 1))) =>
      u ⟨t + 1 + i, by omega⟩ := measurable_pi_iff.mpr fun i => measurable_pi_apply _
  exact later ((measurableFibres_rollout f hf (before [] s t ++ [a])
    (T - (t + 1))).measurableSet_preimage {x | before [] s t ++ [a] ++ List.ofFn x = y})

end Merged

/-! ### Two general facts -/

section General

variable {Ω X : Type*} [MeasurableSpace Ω] [Countable X]

/-- Two variables that differ with a small probability have almost the same mean outcome, if the
outcome lies in `[0, 1]`. -/
theorem abs_integral_sub_integral_le_measureReal_ne (P : Measure Ω) [IsProbabilityMeasure P]
    {φ ψ : Ω → X} (hφ : MeasurableFibres φ) (hψ : MeasurableFibres ψ) {g : X → ℝ}
    (hg : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    |∫ ω, g (φ ω) ∂P - ∫ ω, g (ψ ω) ∂P| ≤ P.real {ω | φ ω ≠ ψ ω} := by
  have int {φ : Ω → X} (hφ : MeasurableFibres φ) : Integrable (fun ω => g (φ ω)) P := by
    have meas : Measurable fun ω => g (φ ω) := fun B _ => hφ.measurableSet_preimage (g ⁻¹' B)
    refine Integrable.of_bound meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(hg (φ ω)).1], (hg (φ ω)).2⟩
  have differ : MeasurableSet {ω | φ ω ≠ ψ ω} := (hφ.measurableSet_eq hψ).compl
  rw [← integral_sub (int hφ) (int hψ), ← integral_indicator_one differ]
  refine abs_integral_le_integral_abs.trans (integral_mono ((int hφ).sub (int hψ)).abs
    ((integrable_const (1 : ℝ)).indicator differ) fun ω => ?_)
  by_cases same : φ ω = ψ ω
  · simp [same]
  · rw [indicator_of_mem (by exact same)]
    have h₁ := hg (φ ω)
    have h₂ := hg (ψ ω)
    simp only [Pi.one_apply]
    rw [abs_le]
    exact ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩

/-- **Total probability.** An event `D x` may depend on the value `x` of the variable `R`. Its
chance given the value of `R`, averaged over the values of `R`, is the chance that `D` holds for the
value that `R` has. -/
theorem integral_cond_fibre (Q : Measure Ω) [IsProbabilityMeasure Q] {R : Ω → X}
    (hR : MeasurableFibres R) {D : X → Set Ω} (hD : ∀ x, MeasurableSet (D x)) :
    ∫ ω, (ProbabilityTheory.cond Q {ω' | R ω' = R ω}).real (D (R ω)) ∂Q =
      Q.real {ω | ω ∈ D (R ω)} := by
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  have hm : Measurable R := hR.measurable
  have parts : {ω | ω ∈ D (R ω)} = ⋃ x, {ω | R ω = x} ∩ D x := by
    ext ω
    simp
  have mass : Q {ω | ω ∈ D (R ω)} = ∑' x, Q ({ω | R ω = x} ∩ D x) := by
    rw [parts]
    refine measure_iUnion (fun x y hxy => disjoint_left.mpr ?_) fun x => (hR x).inter (hD x)
    intro ω (h : R ω = x ∧ ω ∈ D x) (h' : R ω = y ∧ ω ∈ D y)
    exact hxy (h.1.symm.trans h'.1)
  have average : ∫⁻ ω, ProbabilityTheory.cond Q {ω' | R ω' = R ω} (D (R ω)) ∂Q =
      Q {ω | ω ∈ D (R ω)} := by
    rw [← lintegral_map (f := fun x => ProbabilityTheory.cond Q {ω' | R ω' = x} (D x))
      measurable_from_top hm, lintegral_countable', mass]
    refine tsum_congr fun x => ?_
    rw [Measure.map_apply hm (measurableSet_singleton x)]
    exact cond_mul_eq_inter (hR x) (D x) Q
  have key := integral_toReal (μ := Q) ((measurable_from_top (f := fun x =>
    ProbabilityTheory.cond Q {ω' | R ω' = x} (D x))).comp hm).aemeasurable
    (Filter.Eventually.of_forall fun ω => measure_lt_top _ _)
  rw [measureReal_def, ← average]
  exact key

end General

/-! ### Given the run -/

section Given

variable {V : Type u} {K : TokenKernel V} {T : ℕ} {s : Fin T → V} {U : Type v} [MeasurableSpace U]
  {μ : Measure U} [IsProbabilityMeasure μ] {f : List V → U → V}

/-- **Dividing by the probability of the token.** Given that the noise of step `r` gives the run its
token, an event of probability at most `ε` has probability at most `min 1 (ε / α)`, where `α` is
the probability of this token. -/
theorem noiseGiven_real_le (hf : IsSampler K T μ f) (pos : ∀ r, 0 < K (before [] s r) (s r))
    (r : Fin T) {A : Set U} {ε : ℝ} (rare : μ.real A ≤ ε) :
    (noiseGiven μ f s r).real A ≤ min 1 (ε / taken K s r) := by
  have := isProbabilityMeasure_noiseGiven hf pos r
  refine le_min measureReal_le_one ?_
  rw [noiseGiven, dite_eq_left r.isLt, measureReal_cond_eq_div _ (hf.fibres _ _),
    hf.law _ (by rw [length_before_nil]; exact r.isLt), taken, dite_eq_left r.isLt]
  exact div_le_div_of_nonneg_right ((measureReal_mono inter_subset_right).trans rare) (pos r).le

omit [IsProbabilityMeasure μ] in
/-- Given the run, the blame is the mean outcome of the exact replay that starts after the
change. -/
theorem blame_eq_integral_lateRun (fibres : ∀ h, MeasurableFibres (f h)) (g : List V → ℝ)
    (s : Fin T → V) (t : Fin T) (a : V) :
    blame μ f g s t a = ∫ u, g (lateRun f s t a u)
      ∂ProbabilityTheory.cond (tapeLaw μ T) {u | rollout f [] T u = s} := by
  refine integral_congr_ae ?_
  filter_upwards [ProbabilityTheory.ae_cond_mem (measurableFibres_rollout f fibres [] T s)]
    with u hu
  rw [lateRun, ← ofFn_rollout_changed hu]

/-- **Inexact replay, given the run.** -/
theorem inexactReplay : InexactReplay.{u, v} := by
  intro V _ K T s pos U _ μ _ f e hf he t a ε faults given bound
  have _ (r : Fin T) : IsProbabilityMeasure (noiseGiven μ f s r) :=
    isProbabilityMeasure_noiseGiven hf pos r
  have law : given = Measure.pi fun r : Fin T => noiseGiven μ f s r :=
    cond_tapeLaw_eq_pi μ hf.fibres s
  have _ : IsProbabilityMeasure given := by rw [law]; infer_instance
  have run : ∀ᵐ u ∂given, rollout f [] T u = s :=
    ProbabilityTheory.ae_cond_mem (measurableFibres_rollout f hf.fibres [] T s)
  have nonneg {r : ℕ} (hr : r ∈ Finset.Ico (t.val + 1) T) : 0 ≤ ε r / taken K s r := by
    obtain ⟨low, high⟩ := Finset.mem_Ico.mp hr
    have some := faults (List.replicate r (s t)) (by rw [List.length_replicate]; omega)
      (by rw [List.length_replicate]; omega)
    rw [List.length_replicate] at some
    rw [taken, dite_eq_left high]
    exact div_nonneg (measureReal_nonneg.trans some) (pos _).le
  have first : given.real {u | lateRun e s t a u ≠ lateRun f s t a u} ≤ bound := by
    have key := pi_real_lateRun_ne_le (fun r : Fin T => noiseGiven μ f s r) hf.fibres he t
      (fun _ => a) (δ := fun r => min 1 (ε r / taken K s r)) (fun r => min_le_left _ _)
      fun r h late len => noiseGiven_real_le hf pos r (len ▸ faults h (by
        rw [len]; exact late) (by rw [len]; exact r.isLt))
    rw [← law] at key
    refine le_trans (le_of_eq (measureReal_congr (Filter.eventuallyEqSet_iff.mpr ?_))) key
    filter_upwards [run] with u hu
    simp only [hu]
  refine ⟨first, ?_, fun {g} hg => ?_⟩
  · refine (one_sub_prod_le_sum_one_sub _ (fun r => 1 - min 1 (ε r / taken K s r))
      (fun r _ => sub_nonneg.mpr (min_le_left _ _)) fun r hr => ?_).trans
      (Finset.sum_le_sum fun r _ => ?_)
    · linarith [le_min zero_le_one (nonneg hr)]
    · rw [sub_sub_cancel]
      exact min_le_right _ _
  · rw [blame_eq_integral_lateRun hf.fibres]
    exact (abs_integral_sub_integral_le_measureReal_ne given (measurableFibres_lateRun he s t a)
      (measurableFibres_lateRun hf.fibres s t a) hg).trans first

/-- **Inexact replay, on average over all runs.** -/
theorem inexactReplayOnAverage : InexactReplayOnAverage.{u, v} := by
  intro V _ U _ μ _ f e hf he T t a ε le_one faults change wrong
  have total := integral_cond_fibre (tapeLaw μ T) (measurableFibres_rollout f hf [] T)
    (D := fun s => {u | lateRun e s t (change s) u ≠ lateRun f s t (change s) u}) fun s =>
      ((measurableFibres_lateRun he s t _).measurableSet_eq
        (measurableFibres_lateRun hf s t _)).compl
  refine ⟨total.le.trans ?_, ?_⟩
  · exact pi_real_lateRun_ne_le (fun _ => μ) hf he t a le_one fun r h late len =>
      len ▸ faults h (by rw [len]; exact late) (by rw [len]; exact r.isLt)
  · refine (one_sub_prod_le_sum_one_sub _ (fun r => 1 - ε r)
      (fun r _ => sub_nonneg.mpr (le_one r)) fun r hr => ?_).trans
      (Finset.sum_le_sum fun r _ => (sub_sub_cancel 1 (ε r)).le)
    obtain ⟨low, high⟩ := Finset.mem_Ico.mp hr
    have some := faults (List.replicate r (a [])) (by rw [List.length_replicate]; omega)
      (by rw [List.length_replicate]; omega)
    rw [List.length_replicate] at some
    linarith [measureReal_nonneg.trans some]

end Given

end WhichStep.Replay
