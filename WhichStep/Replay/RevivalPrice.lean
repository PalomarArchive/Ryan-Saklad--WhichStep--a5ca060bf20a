module

public import WhichStep.Basic.Divergence
public import WhichStep.Replay.ReplayKernel
public import WhichStep.Replay.RevivalStatement

/-! # No method is cheaper in general than bringing back the later steps

A method learns about the lost noise only by draws. A draw takes a fresh noise of a step that the
method chooses, and shows the answers to all histories of that step. The method may look at all
earlier answers before it chooses the next draw, stops, or names a number.

* `ofReal_le_mul_lintegral_drawCount` holds for any two samplers that answer by the same rule on a
  finite noise space. If the relative entropy of one draw is at most `D` and the two blames differ
  by at least `2 ε`, then a method that is right for both samplers with probability at least `1 - δ`
  takes at least `(1 - 2 δ) log ((1 - δ) / δ) / D` draws on average. The reason is that the relative
  entropy of everything that the method sees is at most `D` times its mean number of draws
  (`integral_shownBy_le`).
* `revivalPrice` applies this to an agent that, after the change, repeats its last token at every
  step or flips it with a small probability. The two samplers differ a little in how often a noise
  that flips the token also gives the run its token. The blame adds up these differences with the
  weights `1 / α r`, and one draw shows only a single step.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory ProbabilityTheory Set Filter
open Basic.Decision (expectation)
open Basic.Divergence (expectation_sub_kl_le_log_expectation_exp kl)
open Basic.Probability (IsProbVec toMeasure toMeasure_real_setOf)
open Basic.Sequence (TokenKernel before before_zero measurePreserving_infinitePi_head_tail)
open scoped ENNReal Topology

universe u v w

/-! ### What a method has seen -/

section Paths

variable {V : Type u} {U : Type v} {T : ℕ} {f : List V → U → V} {M : DrawMethod V T}

/-- If the method draws from step `r`, it sees the answers to the next noise and goes on. -/
theorem shownBy_of_draw {past : List (List V → Option V)} {r : Fin T} (h : M past = .inl r)
    (w : ℕ → U) (n : ℕ) : shownBy f M past w (n + 1) =
      shownBy f M (answersAt f r (w 0) :: past) (fun i => w (i + 1)) n := by
  simp [shownBy, h]

/-- If the method stops at once, it sees nothing beyond `past`. -/
theorem shownBy_of_stop {past : List (List V → Option V)} {x : ℝ} (h : M past = .inr x)
    (w : ℕ → U) (n : ℕ) : shownBy f M past w n = past := by
  cases n with
  | zero => rfl
  | succ n => simp [shownBy, h]

/-- Every draw adds one list of answers, so `n` draws add at most `n`. -/
theorem length_shownBy (past : List (List V → Option V)) (w : ℕ → U) (n : ℕ) :
    past.length ≤ (shownBy f M past w n).length ∧
      (shownBy f M past w n).length ≤ past.length + n := by
  induction n generalizing past w with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    cases h : M past with
    | inl r =>
      rw [shownBy_of_draw h]
      have := ih (answersAt f r (w 0) :: past) fun i => w (i + 1)
      simp only [List.length_cons] at this
      omega
    | inr x =>
      rw [shownBy_of_stop h]
      omega

/-- A method that has stopped sees nothing more. -/
theorem shownBy_add_of_stop {past : List (List V → Option V)} {w : ℕ → U} {n : ℕ} {x : ℝ}
    (h : M (shownBy f M past w n) = .inr x) (k : ℕ) :
    shownBy f M past w (n + k) = shownBy f M past w n := by
  induction n generalizing past w with
  | zero => exact shownBy_of_stop h _ _
  | succ n ih =>
    cases hp : M past with
    | inl r =>
      rw [shownBy_of_draw hp] at h ⊢
      rw [show n + 1 + k = (n + k) + 1 by omega, shownBy_of_draw hp]
      exact ih h
    | inr y => rw [shownBy_of_stop hp, shownBy_of_stop hp]

/-- A method names at most one number. -/
theorem shownBy_stop_unique {past : List (List V → Option V)} {w : ℕ → U} {n n' : ℕ} {x x' : ℝ}
    (h : M (shownBy f M past w n) = .inr x) (h' : M (shownBy f M past w n') = .inr x') :
    x = x' := by
  rcases le_total n n' with hn | hn
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [shownBy_add_of_stop h, h] at h'
    exact Sum.inr_injective h'
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [shownBy_add_of_stop h', h'] at h
    exact (Sum.inr_injective h).symm

/-- A method cannot be close to two numbers that are far apart. -/
theorem not_namesWithin_of_far {b b' ε : ℝ} (far : 2 * ε ≤ |b - b'|) {w : ℕ → U}
    (h : NamesWithin f M b ε w) : ¬ NamesWithin f M b' ε w := by
  rintro ⟨n', x', stop', near'⟩
  obtain ⟨n, x, stop, near⟩ := h
  obtain rfl := shownBy_stop_unique stop stop'
  have := abs_sub_le b x b'
  rw [abs_sub_comm b x] at this
  linarith

end Paths

/-! ### The information in all answers together -/

/-- The answers to one noise tell the laws `μ` and `ν` of the noise apart by a relative entropy of
at most `D`, whichever step is drawn. This is the dual form of the relative entropy: for every
positive function `Z` of the answers, the mean of `log Z` under `μ` is at most `D` plus the
logarithm of the mean of `Z` under `ν`. -/
def DrawsTellAtMost {V : Type u} {U : Type v} [MeasurableSpace U] (μ ν : Measure U)
    (f : List V → U → V) (T : ℕ) (D : ℝ) : Prop :=
  ∀ (r : Fin T) (Z : (List V → Option V) → ℝ), (∀ a, 0 < Z a) →
    ∫ z, Real.log (Z (answersAt f r z)) ∂μ ≤ D + Real.log (∫ z, Z (answersAt f r z) ∂ν)

section Information

variable {V : Type u} {U : Type v} {T : ℕ} {f : List V → U → V} {M : DrawMethod V T}
  [MeasurableSpace U] [Finite U] [MeasurableSingletonClass U]

/-- On a finite noise space everything that a method has seen after `n` draws is measurable. -/
theorem measurable_shownBy {β : Type*} [MeasurableSpace β] (F : List (List V → Option V) → β)
    (past : List (List V → Option V)) (n : ℕ) :
    Measurable fun w : ℕ → U => F (shownBy f M past w n) := by
  induction n generalizing past with
  | zero =>
    simp only [shownBy]
    exact measurable_const
  | succ n ih =>
    cases h : M past with
    | inl r =>
      have pair : Measurable fun p : U × (ℕ → U) =>
          F (shownBy f M (answersAt f r p.1 :: past) p.2 n) :=
        measurable_from_prod_countable_right fun z => ih (answersAt f r z :: past)
      have split : Measurable fun w : ℕ → U => (w 0, fun i => w (i + 1)) :=
        (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun i => measurable_pi_apply (i + 1))
      simp only [shownBy_of_draw h]
      exact pair.comp split
    | inr x =>
      simp only [shownBy_of_stop h]
      exact measurable_const

/-- The mean over all noises is the mean over the first noise of the mean over the later ones. -/
private theorem integral_shownBy_succ (κ : Measure U) [IsProbabilityMeasure κ]
    {past : List (List V → Option V)} {r : Fin T} (h : M past = .inl r) (n : ℕ)
    {F : List (List V → Option V) → ℝ} {c : ℝ}
    (bound : ∀ l, l.length ≤ past.length + 1 + n → |F l| ≤ c) :
    ∫ w, F (shownBy f M past w (n + 1)) ∂freshNoise κ =
      ∫ z, ∫ w, F (shownBy f M (answersAt f r z :: past) w n) ∂freshNoise κ ∂κ := by
  have meas : Measurable fun p : U × (ℕ → U) => F (shownBy f M (answersAt f r p.1 :: past) p.2 n) :=
    measurable_from_prod_countable_right fun z => measurable_shownBy F (answersAt f r z :: past) n
  have int : Integrable (fun p : U × (ℕ → U) => F (shownBy f M (answersAt f r p.1 :: past) p.2 n))
      (κ.prod (freshNoise κ)) := by
    refine Integrable.of_bound meas.aestronglyMeasurable c (Eventually.of_forall fun p => ?_)
    refine bound _ ((length_shownBy _ _ _).2.trans_eq ?_)
    simp
  have split := measurePreserving_infinitePi_head_tail κ
  simp only [shownBy_of_draw h]
  rw [← integral_prod _ int, ← split.map_eq, integral_map split.measurable.aemeasurable (by
    rw [split.map_eq]; exact meas.aestronglyMeasurable)]

variable {μ ν : Measure U} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {D : ℝ}

/-- **The information adds up along the draws.** If the relative entropy of one draw is at most `D`,
then the relative entropy of everything that a method sees in its first `n` draws is at most `D`
times the mean number of these draws. This is stated in the dual form, for every bounded function
`φ` of what the method has seen. -/
theorem integral_shownBy_le (one : DrawsTellAtMost μ ν f T D)
    {φ : List (List V → Option V) → ℝ} {c : ℝ} (hφ : ∀ l, |φ l| ≤ c)
    (past : List (List V → Option V)) (n : ℕ) :
    ∫ w, φ (shownBy f M past w n) ∂freshNoise μ ≤
      D * ∫ w, (((shownBy f M past w n).length : ℝ) - past.length) ∂freshNoise μ +
        Real.log (∫ w, Real.exp (φ (shownBy f M past w n)) ∂freshNoise ν) := by
  induction n generalizing past with
  | zero => simp [shownBy]
  | succ n ih =>
    cases h : M past with
    | inr x => simp [shownBy_of_stop h]
    | inl r =>
      have hexp (l : List (List V → Option V)) : |Real.exp (φ l)| ≤ Real.exp c := by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hφ l))
      have hlen (l : List (List V → Option V)) (hl : l.length ≤ past.length + 1 + n) :
          |(l.length : ℝ) - past.length| ≤ past.length + 1 + n := by
        have h1 : (l.length : ℝ) ≤ past.length + 1 + n := by exact_mod_cast hl
        have h2 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
        have h3 : (0 : ℝ) ≤ past.length := Nat.cast_nonneg _
        have h4 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        rw [abs_le]
        constructor <;> linarith
      rw [integral_shownBy_succ μ h n fun l _ => hφ l,
        integral_shownBy_succ μ h n (F := fun l => (l.length : ℝ) - past.length) hlen,
        integral_shownBy_succ ν h n (F := fun l => Real.exp (φ l)) fun l _ => hexp l]
      set Z : (List V → Option V) → ℝ := fun a =>
        ∫ w, Real.exp (φ (shownBy f M (a :: past) w n)) ∂freshNoise ν with hZ
      set L : U → ℝ := fun z => ∫ w, (((shownBy f M (answersAt f r z :: past) w n).length : ℝ) -
        past.length) ∂freshNoise μ with hL
      have posZ (a : List V → Option V) : 0 < Z a :=
        integral_exp_pos (Integrable.of_bound
          (measurable_shownBy (fun l => Real.exp (φ l)) _ n).aestronglyMeasurable (Real.exp c)
          (Eventually.of_forall fun w => hexp _))
      have step (z : U) : ∫ w, φ (shownBy f M (answersAt f r z :: past) w n) ∂freshNoise μ ≤
          D * (L z - 1) + Real.log (Z (answersAt f r z)) := by
        have int : Integrable (fun w => (((shownBy f M (answersAt f r z :: past) w n).length : ℝ) -
            past.length)) (freshNoise μ) :=
          Integrable.of_bound (measurable_shownBy (fun l => (l.length : ℝ) - past.length)
            _ n).aestronglyMeasurable _ (Eventually.of_forall fun w =>
              hlen _ ((length_shownBy _ _ _).2.trans_eq (by simp)))
        have shift : ∫ w, (((shownBy f M (answersAt f r z :: past) w n).length : ℝ) -
            (answersAt f r z :: past).length) ∂freshNoise μ = L z - 1 := by
          calc _ = ∫ w, (((shownBy f M (answersAt f r z :: past) w n).length : ℝ) - past.length - 1)
                  ∂freshNoise μ := by
                simp only [List.length_cons, Nat.cast_add_one, sub_sub]
            _ = _ := by
                rw [integral_sub int (integrable_const 1), integral_const, probReal_univ, one_smul]
        rw [← shift]
        exact ih _
      calc _ ≤ ∫ z, (D * (L z - 1) + Real.log (Z (answersAt f r z))) ∂μ :=
            integral_mono .of_finite .of_finite step
        _ = D * ((∫ z, L z ∂μ) - 1) + ∫ z, Real.log (Z (answersAt f r z)) ∂μ := by
            rw [integral_add .of_finite .of_finite, integral_const_mul,
              integral_sub .of_finite .of_finite]
            simp
        _ ≤ D * ((∫ z, L z ∂μ) - 1) +
              (D + Real.log (∫ z, Z (answersAt f r z) ∂ν)) :=
            add_le_add_right (one r Z posZ) _
        _ = _ := by ring

/-- The method has stopped and has named a number within less than `ε` of `b`. -/
private def Named (M : DrawMethod V T) (b ε : ℝ) (l : List (List V → Option V)) : Prop :=
  ∃ x, M l = .inr x ∧ |x - b| < ε

private theorem measurableSet_named (b ε : ℝ) (n : ℕ) :
    MeasurableSet {w : ℕ → U | Named M b ε (shownBy f M [] w n)} :=
  measurableSet_setOfPred.mpr (measurable_shownBy (Named M b ε) [] n)

omit [MeasurableSpace U] [Finite U] [MeasurableSingletonClass U] in
private theorem monotone_named (b ε : ℝ) :
    Monotone fun n => {w : ℕ → U | Named M b ε (shownBy f M [] w n)} := by
  refine monotone_nat_of_le_succ fun n w => ?_
  rintro ⟨x, stop, near⟩
  exact ⟨x, by rwa [shownBy_add_of_stop stop], near⟩

omit [MeasurableSpace U] [Finite U] [MeasurableSingletonClass U] in
private theorem iUnion_named (b ε : ℝ) :
    ⋃ n, {w : ℕ → U | Named M b ε (shownBy f M [] w n)} = {w | NamesWithin f M b ε w} := by
  ext w
  simp [Named, NamesWithin]

private theorem integral_two_values {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {A : Set Ω} [DecidablePred (· ∈ A)] (hA : MeasurableSet A) (a b : ℝ) :
    ∫ w, (if w ∈ A then a else b) ∂P = a * P.real A + b * (1 - P.real A) := by
  have split : (fun w => if w ∈ A then a else b) = fun w => A.indicator (fun _ => a - b) w + b := by
    ext w
    by_cases h : w ∈ A <;> simp [h]
  rw [split, integral_add ((integrable_const _).indicator hA) (integrable_const _),
    integral_indicator_const _ hA, integral_const, probReal_univ, smul_eq_mul, one_smul]
  ring

/-- The price of telling two numbers apart, for a method without coins. If the method names a number
close to `b` under `μ` and a number close to `b'` under `ν`, both with large probability, then `D`
times its mean number of draws under `μ` is large. -/
private theorem testing_le (one : DrawsTellAtMost μ ν f T D)
    (hD : 0 ≤ D) {b b' ε : ℝ} (far : 2 * ε ≤ |b - b'|) {l : ℝ} (hl : 0 ≤ l) :
    ENNReal.ofReal (l * (2 * (freshNoise μ).real {w | NamesWithin f M b ε w} - 1) -
        (Real.exp l * (1 - (freshNoise ν).real {w | NamesWithin f M b' ε w}) +
          Real.exp (-l) * (freshNoise ν).real {w | NamesWithin f M b' ε w} - 1)) ≤
      ENNReal.ofReal D * ∫⁻ w, drawCount f M w ∂freshNoise μ := by
  classical
  set q := (freshNoise ν).real {w | NamesWithin f M b' ε w} with hq
  set A : ℕ → Set (ℕ → U) := fun n => {w | Named M b ε (shownBy f M [] w n)} with hA
  have measA (n : ℕ) : MeasurableSet (A n) := measurableSet_named b ε n
  have lim : Tendsto (fun n => (freshNoise μ).real (A n)) atTop
      (𝓝 ((freshNoise μ).real {w | NamesWithin f M b ε w})) := by
    rw [← iUnion_named]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iUnion_atTop (monotone_named b ε))
  have measB : MeasurableSet {w | NamesWithin f M b' ε w} := by
    rw [← iUnion_named]
    exact MeasurableSet.iUnion fun n => measurableSet_named b' ε n
  refine le_of_tendsto' (ENNReal.tendsto_ofReal
    ((((lim.const_mul 2).sub_const 1).const_mul l).sub_const _)) fun n => ?_
  have small : (freshNoise ν).real (A n) ≤ 1 - q := by
    rw [hq, ← probReal_compl_eq_one_sub measB]
    refine measureReal_mono fun w hw => ?_
    exact not_namesWithin_of_far far ⟨n, hw⟩
  have info := integral_shownBy_le (M := M) one (φ := fun t => if Named M b ε t then l else -l)
    (c := l) (fun t => by split_ifs <;> simp [abs_of_nonneg hl]) [] n
  have left := integral_two_values (freshNoise μ) (measA n) l (-l)
  have right := integral_two_values (freshNoise ν) (measA n) (Real.exp l) (Real.exp (-l))
  simp only [hA, Set.mem_ofPred_eq] at left right
  simp only [apply_ite Real.exp, left, right, List.length_nil, Nat.cast_zero, sub_zero] at info
  have grow : Real.exp (-l) ≤ Real.exp l := Real.exp_le_exp.mpr (by linarith)
  have pos : 0 < Real.exp l * (freshNoise ν).real (A n) +
      Real.exp (-l) * (1 - (freshNoise ν).real (A n)) := by
    have h0 : 0 ≤ (freshNoise ν).real (A n) := measureReal_nonneg
    have h1 : (freshNoise ν).real (A n) ≤ 1 := measureReal_le_one
    have h2 := mul_le_mul_of_nonneg_right grow h0
    have h3 := Real.exp_pos (-l)
    nlinarith
  have logs := Real.log_le_sub_one_of_pos pos
  have mult := mul_le_mul_of_nonneg_left small (sub_nonneg.mpr grow)
  have int : Integrable (fun w => ((shownBy f M [] w n).length : ℝ)) (freshNoise μ) :=
    Integrable.of_bound (measurable_shownBy (fun t => (t.length : ℝ)) [] n).aestronglyMeasurable n
      (Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Nat.cast_le]
        simpa using (length_shownBy (f := f) (M := M) [] w n).2)
  calc _ ≤ ENNReal.ofReal (D * ∫ w, ((shownBy f M [] w n).length : ℝ) ∂freshNoise μ) := by
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith
    _ = ENNReal.ofReal D * ∫⁻ w, ((shownBy f M [] w n).length : ℝ≥0∞) ∂freshNoise μ := by
        rw [ENNReal.ofReal_mul hD, ofReal_integral_eq_lintegral_ofReal int
          (Eventually.of_forall fun w => Nat.cast_nonneg _)]
        simp only [ENNReal.ofReal_natCast]
    _ ≤ _ := by
        gcongr with w
        exact le_iSup (fun n => ((shownBy f M [] w n).length : ℝ≥0∞)) n

private theorem ofReal_integral_le {C : Type w} [MeasurableSpace C] {κ : Measure C} {h : C → ℝ}
    (int : Integrable h κ) : ENNReal.ofReal (∫ c, h c ∂κ) ≤ ∫⁻ c, ENNReal.ofReal (h c) ∂κ := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part int]
  exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
    ENNReal.ofReal_toReal_le

private theorem integral_affine {C : Type w} [MeasurableSpace C] {κ : Measure C}
    [IsProbabilityMeasure κ] {p q : C → ℝ} (hp : Integrable p κ) (hq : Integrable q κ)
    (a b d : ℝ) : Integrable (fun c => a * p c + b * q c + d) κ ∧
      ∫ c, (a * p c + b * q c + d) ∂κ = a * ∫ c, p c ∂κ + b * ∫ c, q c ∂κ + d := by
  have both : Integrable (fun c => a * p c + b * q c) κ := (hp.const_mul a).add (hq.const_mul b)
  refine ⟨both.add (integrable_const d), ?_⟩
  rw [integral_add both (integrable_const d), integral_add (hp.const_mul a) (hq.const_mul b),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]

/-- **A lower bound for the mean number of draws.** Let the relative entropy of one draw be at most
`D`, and let the numbers `b` and `b'` differ by at least `2 ε`. Let a method, which may toss coins
`c`, name a number within less than `ε` of `b` under `μ` and a number within less than `ε` of `b'`
under `ν`, both with probability at least `1 - δ`. Then `D` times its mean number of draws under `μ`
is at least `(1 - 2 * δ) * log ((1 - δ) / δ)`. -/
theorem ofReal_le_mul_lintegral_drawCount (one : DrawsTellAtMost μ ν f T D)
    (hD : 0 ≤ D) {b b' ε : ℝ} (far : 2 * ε ≤ |b - b'|) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2))
    {C : Type w} [MeasurableSpace C] {κ : Measure C} [IsProbabilityMeasure κ]
    {M : C → DrawMethod V T}
    (good : 1 - δ ≤ ∫ c, (freshNoise μ).real {w | NamesWithin f (M c) b ε w} ∂κ)
    (good' : 1 - δ ≤ ∫ c, (freshNoise ν).real {w | NamesWithin f (M c) b' ε w} ∂κ) :
    ENNReal.ofReal ((1 - 2 * δ) * Real.log ((1 - δ) / δ)) ≤
      ENNReal.ofReal D * ∫⁻ c, ∫⁻ w, drawCount f (M c) w ∂freshNoise μ ∂κ := by
  obtain ⟨h0, h1⟩ := hδ
  have int : Integrable (fun c => (freshNoise μ).real {w | NamesWithin f (M c) b ε w}) κ := by
    by_contra h
    rw [integral_undef h] at good
    linarith
  have int' : Integrable (fun c => (freshNoise ν).real {w | NamesWithin f (M c) b' ε w}) κ := by
    by_contra h
    rw [integral_undef h] at good'
    linarith
  have ratio : 0 < (1 - δ) / δ := div_pos (by linarith) h0
  set l := Real.log ((1 - δ) / δ) with hl
  have hl0 : 0 ≤ l := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  have e1 : Real.exp l * δ = 1 - δ := by
    rw [hl, Real.exp_log ratio, div_mul_cancel₀ _ h0.ne']
  have e2 : Real.exp (-l) * (1 - δ) = δ := by
    rw [← e1, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have grow : Real.exp (-l) ≤ Real.exp l := Real.exp_le_exp.mpr (by linarith)
  obtain ⟨intF, mean⟩ := integral_affine int int' (2 * l) (Real.exp l - Real.exp (-l))
    (1 - l - Real.exp l)
  calc _ ≤ ENNReal.ofReal (∫ c, (2 * l * (freshNoise μ).real {w | NamesWithin f (M c) b ε w} +
          (Real.exp l - Real.exp (-l)) * (freshNoise ν).real {w | NamesWithin f (M c) b' ε w} +
            (1 - l - Real.exp l)) ∂κ) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mean]
        have a1 := mul_le_mul_of_nonneg_left good hl0
        have a2 := mul_le_mul_of_nonneg_left good' (sub_nonneg.mpr grow)
        nlinarith
    _ ≤ _ := ofReal_integral_le intF
    _ ≤ ∫⁻ c, ENNReal.ofReal D * ∫⁻ w, drawCount f (M c) w ∂freshNoise μ ∂κ :=
        lintegral_mono fun c =>
          (ENNReal.ofReal_le_ofReal (by ring_nf; rfl)).trans (testing_le one hD far hl0)
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end Information

/-! ### Logarithms and products -/

private theorem ratio_eq {a x : ℝ} (hx : 0 ≤ x) (hxa : x < a) :
    (1 + x / a) / (1 - x / a) = (a + x) / (a - x) := by
  have ha : 0 < a := hx.trans_lt hxa
  have : a - x ≠ 0 := by linarith
  have : 1 - x / a ≠ 0 := by
    have := (div_lt_one ha).mpr hxa
    linarith
  field_simp

/-- Two bounds for `log ((a + x) / (a - x))`. -/
private theorem log_ratio_bounds {a x : ℝ} (hx : 0 ≤ x) (hxa : x < a) :
    2 * x - 2 * x ^ 2 / a ≤ (a - x) * Real.log ((a + x) / (a - x)) ∧
      (a + x) * Real.log ((a + x) / (a - x)) ≤ 2 * x + 2 * x ^ 2 / (a - x) := by
  have ha : 0 < a := hx.trans_lt hxa
  have h0 : 0 ≤ x / a := div_nonneg hx ha.le
  have h1 : x / a < 1 := (div_lt_one ha).mpr hxa
  have low := Real.sum_range_le_log_div h0 h1 1
  have high := Real.log_div_le_sum_range_add h0 h1 0
  rw [ratio_eq hx hxa] at low high
  simp only [Finset.sum_range_one, Finset.sum_range_zero, mul_zero, zero_add, pow_one,
    Nat.cast_zero, div_one] at low high
  have gap : 0 < a - x := sub_pos.mpr hxa
  have := gap.ne'
  have : a ^ 2 - x ^ 2 ≠ 0 := by nlinarith
  have : 1 - (x / a) ^ 2 ≠ 0 := by nlinarith
  constructor
  · calc 2 * x - 2 * x ^ 2 / a = (a - x) * (2 * (x / a)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) gap.le
  · calc _ ≤ (a + x) * (2 * (x / a / (1 - (x / a) ^ 2))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = _ := by
          field_simp
          ring

/-- A bound for `log ((a + x) / (a - x))` when `x` is at most half of `a`. -/
private theorem log_ratio_le {a x : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hxa : 2 * x ≤ a) :
    Real.log ((a + x) / (a - x)) ≤ 7 / 3 * (x / a) := by
  have h0 : 0 ≤ x / a := div_nonneg hx ha.le
  have h1 : x / a ≤ 1 / 2 := by
    rw [div_le_iff₀ ha]
    linarith
  have high := Real.log_div_le_sum_range_add h0 (h1.trans_lt (by norm_num)) 2
  rw [ratio_eq hx (by linarith)] at high
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at high
  norm_num at high
  set y := x / a
  have sq : y ^ 2 ≤ 1 / 4 := by nlinarith
  have cube : y ^ 3 / 3 ≤ y / 12 := by nlinarith [mul_le_mul_of_nonneg_left sq h0]
  have rest : y ^ 5 / (1 - y ^ 2) ≤ y / 12 := by
    rw [div_le_iff₀ (by linarith)]
    have : y ^ 2 * y ^ 2 ≤ 1 / 16 := by nlinarith [sq_nonneg y]
    nlinarith [mul_le_mul_of_nonneg_left this h0, mul_le_mul_of_nonneg_left sq h0]
  linarith

/-- A product of numbers below one is at least one minus the sum of the gaps. -/
private theorem one_sub_sum_le_prod {ι : Type*} (S : Finset ι) {a : ι → ℝ} (h0 : ∀ i, 0 ≤ a i)
    (h1 : ∀ i, a i ≤ 1) : 1 - ∑ i ∈ S, a i ≤ ∏ i ∈ S, (1 - a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have := Finset.sum_nonneg fun i (_ : i ∈ S) => h0 i
    nlinarith [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (h1 i)), mul_nonneg (h0 i) this]

/-- If the factors of a product move by `x i` up or down, the two products differ by at least twice
the sum of the `x i`, times the product. -/
private theorem prod_add_sub_prod_sub {ι : Type*} (S : Finset ι) {A x : ι → ℝ} (h0 : ∀ i, 0 ≤ A i)
    (h1 : ∀ i, A i ≤ 1) (hx : ∀ i, 0 ≤ x i) :
    2 * (∑ i ∈ S, x i) * ∏ i ∈ S, A i ≤ ∏ i ∈ S, (A i + x i) - ∏ i ∈ S, (A i - x i) ∧
      2 * ∏ i ∈ S, A i ≤ ∏ i ∈ S, (A i + x i) + ∏ i ∈ S, (A i - x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => norm_num
  | insert i S hi ih =>
    obtain ⟨far, large⟩ := ih
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    have p0 := Finset.prod_nonneg fun i (_ : i ∈ S) => h0 i
    have s0 := Finset.sum_nonneg fun i (_ : i ∈ S) => hx i
    have a1 := mul_le_mul_of_nonneg_left far (h0 i)
    have a2 := mul_le_mul_of_nonneg_left large (hx i)
    have a3 := mul_le_mul_of_nonneg_left large (h0 i)
    have a4 := mul_le_mul_of_nonneg_left far (hx i)
    have a5 := mul_nonneg (mul_nonneg (hx i) p0) (sub_nonneg.mpr (h1 i))
    have a6 := mul_nonneg (hx i) (mul_nonneg s0 p0)
    constructor <;> nlinarith

/-! ### The agent and its samplers -/

section Agent

/-- The last token of a history. -/
private def lastToken (h : List Bool) : Bool := h.getLast?.getD false

/-- A history that starts with `false` goes on with `false` with probability `p r`, where `r` is its
length. A history that starts with `true` repeats its last token with probability `1 - 2 * k`. -/
private noncomputable def priceKernel (p : ℕ → ℝ) (k : ℝ) : TokenKernel Bool := fun h b =>
  if h.head? = some true then if b = lastToken h then 1 - 2 * k else 2 * k
  else if b = true then 1 - p h.length else p h.length

/-- A run is a success if its first and its last token are `true`. -/
private noncomputable def endsTrue (h : List Bool) : ℝ :=
  if h.head? = some true ∧ lastToken h = true then 1 else 0

/-- The law of the noise of one step. The first bit is the answer to every history that does not
start with `true`. The second bit tells whether the last token of a history that starts with `true`
is flipped. The number `x` moves the joint law of the two bits and leaves the law of each. -/
private noncomputable def cell (p k x : ℝ) : Bool × Bool → ℝ
  | (true, true) => k + x
  | (true, false) => 1 - p - k - x
  | (false, true) => k - x
  | (false, false) => p - k + x

/-- The answer to the history `h` on the noise `e` of its step. -/
private def answer (h : List Bool) (e : Bool × Bool) : Bool :=
  if h.head? = some true then xor (lastToken h) e.2 else e.1

/-- The answer rule of both samplers: a step reads the noise at its own place only. -/
private def rule (T : ℕ) (h : List Bool) (z : Fin T → Bool × Bool) : Bool :=
  if hr : h.length < T then answer h (z ⟨h.length, hr⟩) else false

variable {T : ℕ} {p : ℕ → ℝ} {k x : ℝ}

/-- The law of one noise: independent pairs of bits, one pair for every step. -/
private noncomputable abbrev noise (T : ℕ) (p : ℕ → ℝ) (k x : ℝ)
    (hc : ∀ r, IsProbVec (cell (p r) k x)) : Measure (Fin T → Bool × Bool) :=
  Measure.pi fun r => toMeasure (cell (p r) k x) (hc r)

private theorem noise_real (hc : ∀ r, IsProbVec (cell (p r) k x)) (r : Fin T)
    (P : Bool × Bool → Prop) [DecidablePred P] :
    (noise T p k x hc).real {z | P (z r)} = ∑ e, if P e then cell (p r) k x e else 0 := by
  have eval := measurePreserving_eval (fun r : Fin T => toMeasure (cell (p r) k x) (hc r)) r
  have meas : MeasurableSet {e | P e} := (Set.toFinite _).measurableSet
  rw [← toMeasure_real_setOf (hc r) P, measureReal_def, measureReal_def,
    ← eval.measure_preimage meas.nullMeasurableSet]
  rfl

private theorem isSampler_rule (hc : ∀ r, IsProbVec (cell (p r) k x)) :
    IsSampler (priceKernel p k) T (noise T p k x hc) (rule T) := by
  refine ⟨fun h b => (Set.toFinite _).measurableSet, fun h hh b => ?_⟩
  simp only [rule, dite_eq_left hh]
  rw [noise_real hc ⟨h.length, hh⟩ fun e => answer h e = b]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, answer, priceKernel, cell]
  by_cases hd : h.head? = some true <;> cases b <;> cases lastToken h <;> simp [hd] <;> ring_nf

private theorem head_recorded (r : Fin T) :
    (before [] (fun _ : Fin T => false) r).head? ≠ some true := by
  intro h
  have := List.mem_of_mem_head? h
  simp only [before, List.nil_append] at this
  have := List.mem_of_mem_take this
  simp at this

private theorem priceKernel_recorded (r : Fin T) :
    priceKernel p k (before [] (fun _ : Fin T => false) r) false = p r := by
  simp [priceKernel, head_recorded, length_before_nil]

/-- Given the token `false` of the run, a history that starts with `true` flips its last token with
probability `(k - x) / p r`. -/
private theorem posteriorKernel_rule (hc : ∀ r, IsProbVec (cell (p r) k x)) {h : List Bool}
    (hd : h.head? = some true) (hh : h.length < T) (b : Bool) :
    posteriorKernel (noise T p k x hc) (rule T) (fun _ : Fin T => false) (rule T) h b =
      (if b = lastToken h then p h.length - k + x else k - x) / p h.length := by
  rw [posteriorKernel_eq_div (isSampler_rule hc) _ _ hh, priceKernel_recorded]
  congr 1
  have len := length_before_nil (fun _ : Fin T => false) ⟨h.length, hh⟩
  have first (z : Fin T → Bool × Bool) :
      rule T (before [] (fun _ : Fin T => false) ⟨h.length, hh⟩) z = (z ⟨h.length, hh⟩).1 := by
    simp only [rule, answer, len, head_recorded, ite_false, dite_eq_left hh]
  simp only [Basic.Sampling.sharedNoiseTable, first]
  simp only [rule, dite_eq_left hh]
  rw [noise_real hc ⟨h.length, hh⟩ fun e => e.1 = false ∧ answer h e = b]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, answer, cell, hd]
  cases b <;> cases lastToken h <;> simp

/-- The chance of success after a history that starts with `true`. -/
private theorem value_rule (hc : ∀ r, IsProbVec (cell (p r) k x)) (hp : ∀ r, p r ≠ 0) (n : ℕ)
    {h : List Bool} (hd : h.head? = some true) (hn : h.length + n = T) :
    value (posteriorKernel (noise T p k x hc) (rule T) (fun _ : Fin T => false) (rule T))
        endsTrue n h =
      (1 + (if lastToken h = true then 1 else -1) *
        ∏ r ∈ Finset.Ico h.length T, (1 - 2 * ((k - x) / p r))) / 2 := by
  induction n generalizing h with
  | zero =>
    rw [value_at_end, ← hn, Nat.add_zero, Finset.Ico_self, Finset.prod_empty]
    cases hl : lastToken h <;> simp [endsTrue, hd, hl]
  | succ n ih =>
    have next (b : Bool) : (h ++ [b]).head? = some true := by
      cases h with
      | nil => simp at hd
      | cons c l => simpa using hd
    have last (b : Bool) : lastToken (h ++ [b]) = b := by simp [lastToken]
    have len (b : Bool) : (h ++ [b]).length = h.length + 1 := by simp
    rw [value_one_step, Fintype.sum_bool, ih (next true) (by rw [len]; omega),
      ih (next false) (by rw [len]; omega), last, last, len, len,
      posteriorKernel_rule hc hd (by omega), posteriorKernel_rule hc hd (by omega),
      Finset.prod_eq_prod_Ico_succ_bot (show h.length < T by omega)]
    have := hp h.length
    cases lastToken h <;> simp <;> field_simp <;> ring

/-- The blame of the first step against the token `true`. -/
private theorem blame_rule {m : ℕ} (hc : ∀ r, IsProbVec (cell (p r) k x)) (hp : ∀ r, 0 < p r) :
    blame (noise (m + 1) p k x hc) (rule (m + 1)) endsTrue (fun _ : Fin (m + 1) => false) 0 true =
      (1 + ∏ r : Fin m, (1 - 2 * ((k - x) / p (r + 1)))) / 2 := by
  rw [blame_eq_value (isSampler_rule hc) (fun r => by rw [priceKernel_recorded]; exact hp r),
    before_zero (n := m), List.nil_append]
  refine (value_rule hc (fun r => (hp r).ne') m (h := [true]) rfl (by simp; omega)).trans ?_
  rw [Finset.prod_Ico_eq_prod_range, List.length_singleton, Nat.add_sub_cancel,
    Finset.prod_range fun r => 1 - 2 * ((k - x) / p (1 + r))]
  simp [lastToken, add_comm 1]

/-- The answers that one noise of step `r` shows. -/
private def shows (r : ℕ) (e : Bool × Bool) : List Bool → Option Bool := fun h =>
  if h.length = r then some (answer h e) else none

private theorem answersAt_rule (r : Fin T) (z : Fin T → Bool × Bool) :
    answersAt (rule T) r z = shows r (z r) := by
  obtain ⟨r, hr⟩ := r
  ext1 h
  by_cases hh : h.length = r
  · subst hh
    simp [answersAt, shows, rule, hr]
  · simp [answersAt, shows, hh]

private theorem integral_answersAt (hc : ∀ r, IsProbVec (cell (p r) k x)) (r : Fin T)
    (F : (List Bool → Option Bool) → ℝ) :
    ∫ z, F (answersAt (rule T) r z) ∂noise T p k x hc =
      expectation (cell (p r) k x) fun e => F (shows r e) := by
  simp only [answersAt_rule]
  rw [integral_comp_eq_sum _ (φ := fun z : Fin T → Bool × Bool => z r)
    (fun _ => (Set.toFinite _).measurableSet) fun e => F (shows r e), expectation]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [noise_real hc r fun e' => e' = e, Finset.sum_ite_eq' Finset.univ e, mul_comm]
  simp

/-- The relative entropies of one draw between the two laws of the noise. -/
private theorem kl_cell_le (hk : 0 < k) (hx : 0 ≤ x) (hxk : 2 * x ≤ k) {q : ℝ} (h6 : 6 * k ≤ q)
    (h2 : 2 * k ≤ 1 - q) :
    kl (cell q k x) (cell q k (-x)) ≤ 136 / 15 * (x ^ 2 / k) ∧
      kl (cell q k (-x)) (cell q k x) ≤ 136 / 15 * (x ^ 2 / k) := by
  have flipped := mul_le_mul_of_nonneg_left (log_ratio_le hx hk hxk) (show 0 ≤ 2 * x by linarith)
  obtain ⟨a₁, a₂⟩ := log_ratio_bounds hx (show x < q - k by linarith)
  obtain ⟨b₁, b₂⟩ := log_ratio_bounds hx (show x < 1 - q - k by linarith)
  have turn (a : ℝ) : Real.log ((a - x) / (a + x)) = -Real.log ((a + x) / (a - x)) := by
    rw [← Real.log_inv, inv_div]
  have first : kl (cell q k x) (cell q k (-x)) =
      2 * x * Real.log ((k + x) / (k - x)) +
        (q - k + x) * Real.log ((q - k + x) / (q - k - x)) -
          (1 - q - k - x) * Real.log ((1 - q - k + x) / (1 - q - k - x)) := by
    simp only [kl, Fintype.sum_prod_type, Fintype.sum_bool, cell, sub_neg_eq_add,
      ← sub_eq_add_neg, turn]
    ring
  have second : kl (cell q k (-x)) (cell q k x) =
      2 * x * Real.log ((k + x) / (k - x)) +
        (1 - q - k + x) * Real.log ((1 - q - k + x) / (1 - q - k - x)) -
          (q - k - x) * Real.log ((q - k + x) / (q - k - x)) := by
    simp only [kl, Fintype.sum_prod_type, Fintype.sum_bool, cell, sub_neg_eq_add,
      ← sub_eq_add_neg, turn]
    ring
  have shrink {a c : ℝ} (hc : 0 < c) (hca : c * k ≤ a) : 2 * x ^ 2 / a ≤ 2 / c * (x ^ 2 / k) := by
    calc 2 * x ^ 2 / a ≤ 2 * x ^ 2 / (c * k) := by gcongr
      _ = _ := by
          have := hc.ne'
          field_simp
  have e₀ : 2 * x * (7 / 3 * (x / k)) = 14 / 3 * (x ^ 2 / k) := by ring
  have e₁ := shrink (a := q - k) (c := 5) (by norm_num) (by linarith)
  have e₂ := shrink (a := q - k - x) (c := 9 / 2) (by norm_num) (by linarith)
  have e₃ := shrink (a := 1 - q - k) (c := 1) (by norm_num) (by linarith)
  have e₄ := shrink (a := 1 - q - k - x) (c := 1 / 2) (by norm_num) (by linarith)
  have nonneg : 0 ≤ x ^ 2 / k := by positivity
  rw [first, second]
  norm_num at e₁ e₂ e₃ e₄
  constructor <;> linarith

private theorem cell_pos {q : ℝ} (hx : |x| < k) (h1 : k + |x| < q) (h2 : k + |x| < 1 - q)
    (e : Bool × Bool) : 0 < cell q k x e := by
  obtain ⟨low, high⟩ := abs_le.mp (le_refl |x|)
  rcases e with ⟨_ | _, _ | _⟩ <;> simp only [cell] <;> linarith

private theorem isProbVec_cell {q : ℝ} (hx : |x| < k) (h1 : k + |x| < q) (h2 : k + |x| < 1 - q) :
    IsProbVec (cell q k x) := by
  refine ⟨fun e => (cell_pos hx h1 h2 e).le, ?_⟩
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, cell]
  ring

/-- If the relative entropy of the pair of bits is at most `D` at every step, then one draw tells
the two laws of the noise apart by a relative entropy of at most `D`. -/
private theorem one_draw {y D : ℝ} (hc : ∀ r, IsProbVec (cell (p r) k x))
    (hc' : ∀ r, IsProbVec (cell (p r) k y)) (pos : ∀ r e, cell (p r) k y e ≠ 0)
    (small : ∀ r, kl (cell (p r) k x) (cell (p r) k y) ≤ D) :
    DrawsTellAtMost (noise T p k x hc) (noise T p k y hc') (rule T) T D := by
  intro r Z hZ
  rw [integral_answersAt hc r fun a => Real.log (Z a), integral_answersAt hc' r]
  have gibbs := (expectation_sub_kl_le_log_expectation_exp (hc r) (hc' r).1
    (fun e he => absurd he (pos r e)) fun e => Real.log (Z (shows r e))).1
  have back : (Real.exp ∘ fun e => Real.log (Z (shows r e))) = fun e => Z (shows r e) :=
    funext fun e => Real.exp_log (hZ _)
  rw [back] at gibbs
  linarith [small r]

/-! ### The lower bound -/

/-- The probability of the recorded token at every step: `3 / 4` at the first step and the numbers
`α` at the later ones. -/
private noncomputable def level {m : ℕ} (α : Fin m → ℝ) : ℕ → ℝ
  | 0 => 3 / 4
  | r + 1 => if h : r < m then α ⟨r, h⟩ else 3 / 4

private theorem level_succ {m : ℕ} (α : Fin m → ℝ) (r : Fin m) : level α (r + 1) = α r := by
  simp [level]

private theorem level_bounds {m : ℕ} (hm : 0 < m) {α : Fin m → ℝ} {k : ℝ}
    (h6 : ∀ r, 6 * k ≤ α r) (h2 : ∀ r, 2 * k ≤ 1 - α r) (r : ℕ) :
    6 * k ≤ level α r ∧ 2 * k ≤ 1 - level α r := by
  have := h6 ⟨0, hm⟩
  have := h2 ⟨0, hm⟩
  unfold level
  split
  · constructor <;> linarith
  · split_ifs
    · exact ⟨h6 _, h2 _⟩
    · constructor <;> linarith

/-- **No method is cheaper in general.** -/
theorem revivalPrice : RevivalPrice.{w} := by
  intro m α hα W g hW hg
  obtain rfl | hm := Nat.eq_zero_or_pos m
  · refine ⟨fun _ _ => 1 / 2, fun _ => 0, fun _ => false, true, fun h => ⟨fun b => by norm_num, ?_⟩,
      fun h b => by norm_num, fun r => r.elim0, fun h => Or.inl rfl, rfl, by simp,
      fun {ε} hε hεg => ?_⟩
    · norm_num
    · have : g ≤ 0 := by simpa [hW] using hg.le
      linarith
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have inv (r : Fin m) : 0 < 1 / α r := one_div_pos.mpr (hα r).1
  have le_W (r : Fin m) : 1 / α r ≤ W :=
    hW ▸ Finset.single_le_sum (f := fun r => 1 / α r) (fun r _ => (inv r).le) (Finset.mem_univ r)
  have W_pos : 0 < W := (inv ⟨0, hm⟩).trans_le (le_W _)
  obtain ⟨r₀, hr₀⟩ := exists_eq_ciInf_of_finite (f := fun r => 1 - α r)
  have gap_pos : 0 < ⨅ r, (1 - α r) := hr₀ ▸ sub_pos.mpr (hα r₀).2
  have g_pos : 0 < g := hg ▸ lt_min (by norm_num) (by positivity)
  have g_le : g ≤ 1 / 6 := hg ▸ min_le_left _ _
  have g_le' (r : Fin m) : g ≤ W / 2 * (1 - α r) :=
    (hg ▸ min_le_right _ _ : g ≤ W / 2 * ⨅ r, (1 - α r)).trans
      (mul_le_mul_of_nonneg_left (ciInf_le (Set.finite_range _).bddBelow r) (by positivity))
  set k := g / W with hk
  have k_pos : 0 < k := div_pos g_pos W_pos
  have kW : k * W = g := div_mul_cancel₀ g W_pos.ne'
  have h6 (r : Fin m) : 6 * k ≤ α r := by
    have := (div_le_iff₀ (hα r).1).mp (le_W r)
    rw [hk, ← mul_div_assoc, div_le_iff₀ W_pos]
    linarith
  have h2 (r : Fin m) : 2 * k ≤ 1 - α r := by
    rw [hk, ← mul_div_assoc, div_le_iff₀ W_pos]
    linarith [g_le' r]
  have bounds := level_bounds hm h6 h2
  have lev_pos (r : ℕ) : 0 < level α r := by linarith [(bounds r).1]
  have lev_lt (r : ℕ) : level α r < 1 := by linarith [(bounds r).2]
  have k_small : 2 * k < 1 := by linarith [h2 r₀, (hα r₀).1]
  refine ⟨priceKernel (level α) k, endsTrue, fun _ => false, true, fun h => ⟨fun b => ?_, ?_⟩,
    fun h b => ?_, fun r => ?_, fun h => ?_, ?_, by simp, fun {ε} hε hεg => ?_⟩
  · have := lev_pos h.length
    have := lev_lt h.length
    unfold priceKernel
    split_ifs <;> linarith
  · simp only [priceKernel, Fintype.sum_bool]
    cases lastToken h <;> split_ifs <;> simp_all
  · have := lev_pos h.length
    have := lev_lt h.length
    unfold priceKernel
    split_ifs <;> linarith
  · rw [priceKernel_recorded, Fin.val_succ, level_succ]
  · unfold endsTrue
    split_ifs <;> simp
  · simp [endsTrue, List.ofFn_succ]
  -- The two samplers.
  set P := ∏ r, (1 - 2 * k / α r) with hP
  have a0 (r : Fin m) : 0 ≤ 2 * k / α r := div_nonneg (by linarith) (hα r).1.le
  have a1 (r : Fin m) : 2 * k / α r ≤ 1 := (div_le_one (hα r).1).mpr (by linarith [h6 r])
  have P_ge : 2 / 3 ≤ P := by
    refine le_trans ?_ (one_sub_sum_le_prod Finset.univ a0 a1)
    have : ∑ r, 2 * k / α r = 2 * g := by
      rw [← kW, hW, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [this]
    linarith
  have P_pos : 0 < P := by linarith
  set x := ε / (P * W) with hx
  have x_pos : 0 < x := by positivity
  have xPW : x * (P * W) = ε := div_mul_cancel₀ ε (by positivity)
  have x_small : 2 * x ≤ k := by
    have h1 : x * (2 / 3 * W) ≤ x * (P * W) := by gcongr
    have h3 : 2 * x * W ≤ k * W := by linarith
    exact le_of_mul_le_mul_right h3 W_pos
  have room {y : ℝ} (hy : |y| = x) (r : ℕ) :
      |y| < k ∧ k + |y| < level α r ∧ k + |y| < 1 - level α r := by
    obtain ⟨b6, b2⟩ := bounds r
    rw [hy]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have plus : |x| = x := abs_of_pos x_pos
  have minus : |-x| = x := by rw [abs_neg, plus]
  have hc (r : ℕ) := isProbVec_cell (room plus r).1 (room plus r).2.1 (room plus r).2.2
  have hc' (r : ℕ) := isProbVec_cell (room minus r).1 (room minus r).2.1 (room minus r).2.2
  refine ⟨Fin (m + 1) → Bool × Bool, inferInstance, noise (m + 1) (level α) k x hc,
    noise (m + 1) (level α) k (-x) hc', rule (m + 1), inferInstance, inferInstance,
    isSampler_rule hc, isSampler_rule hc', fun {δ} hδ {C} _ κ _ M good good' => ?_⟩
  -- The two blames differ by at least `2 * ε`.
  have far : 2 * ε ≤ |blame (noise (m + 1) (level α) k x hc) (rule (m + 1)) endsTrue
      (fun _ : Fin (m + 1) => false) 0 true - blame (noise (m + 1) (level α) k (-x) hc')
        (rule (m + 1)) endsTrue (fun _ : Fin (m + 1) => false) 0 true| := by
    refine le_trans ?_ (le_abs_self _)
    rw [blame_rule hc lev_pos, blame_rule hc' lev_pos]
    simp only [level_succ]
    have apart := (prod_add_sub_prod_sub Finset.univ (A := fun r => 1 - 2 * k / α r)
      (x := fun r => 2 * x * (1 / α r)) (fun r => sub_nonneg.mpr (a1 r))
        (fun r => sub_le_self _ (a0 r)) fun r => mul_nonneg (by linarith) (inv r).le).1
    rw [← Finset.mul_sum, ← hW, ← hP] at apart
    have up : ∏ r, (1 - 2 * k / α r + 2 * x * (1 / α r)) = ∏ r, (1 - 2 * ((k - x) / α r)) :=
      Finset.prod_congr rfl fun r _ => by ring
    have down : ∏ r, (1 - 2 * k / α r - 2 * x * (1 / α r)) =
        ∏ r, (1 - 2 * ((k - -x) / α r)) := Finset.prod_congr rfl fun r _ => by ring
    rw [up, down] at apart
    have : 2 * (2 * x * W) * P = 4 * ε := by rw [← xPW]; ring
    linarith
  -- One draw tells little.
  set D := 136 / 15 * (x ^ 2 / k) with hD
  have D_pos : 0 < D := by positivity
  have small (r : ℕ) := kl_cell_le k_pos x_pos.le x_small (bounds r).1 (bounds r).2
  have tell := one_draw (T := m + 1) hc hc'
    (fun r e => (cell_pos (room minus r).1 (room minus r).2.1 (room minus r).2.2 e).ne')
      fun r => (small r).1
  have tell' := one_draw (T := m + 1) hc' hc
    (fun r e => (cell_pos (room plus r).1 (room plus r).2.1 (room plus r).2.2 e).ne')
      fun r => (small r).2
  have scale : g * W / (21 * ε ^ 2) * D ≤ 1 := by
    have : g * W / (21 * ε ^ 2) * D = 136 / 315 / P ^ 2 := by
      rw [hD, ← xPW, ← kW]
      have := P_pos.ne'
      field_simp
      norm_num
    rw [this, div_le_one (by positivity)]
    nlinarith
  have finish {L : ℝ≥0∞}
      (price : ENNReal.ofReal ((1 - 2 * δ) * Real.log ((1 - δ) / δ)) ≤ ENNReal.ofReal D * L) :
      ENNReal.ofReal (g / 21 * (1 - 2 * δ) * Real.log ((1 - δ) / δ) * W / ε ^ 2) ≤ L := by
    calc _ = ENNReal.ofReal (g * W / (21 * ε ^ 2)) *
          ENNReal.ofReal ((1 - 2 * δ) * Real.log ((1 - δ) / δ)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
      _ ≤ ENNReal.ofReal (g * W / (21 * ε ^ 2)) * (ENNReal.ofReal D * L) := by gcongr
      _ ≤ 1 * L := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          gcongr
          exact ENNReal.ofReal_le_one.mpr scale
      _ = L := one_mul L
  exact ⟨finish (ofReal_le_mul_lintegral_drawCount tell D_pos.le far hδ good good'),
    finish (ofReal_le_mul_lintegral_drawCount tell' D_pos.le (by rwa [abs_sub_comm]) hδ good' good)⟩

end Agent

end WhichStep.Replay
