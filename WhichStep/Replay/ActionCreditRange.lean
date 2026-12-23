module

public import WhichStep.Replay.ActionCredit
public import WhichStep.Replay.BlameRangeAttained

/-! # The range of the Shapley credit of an action

The credit of an action is a sum over the runs in which each step of the world has one factor, the
probability of its answer given the run (`actionCredit_eq_sum`). So the credit is the value of a
recursion over the histories that chooses one row for every history (`creditRows`): the constant row
`1` at an action, the point mass at the token of the run at the histories of the run, and any part
of mass `α` of the law of the kernel at the other histories of the world, where `α` is the
probability that the run gave to its token at this step.

* `exists_creditRows`, `exists_sampler_of_creditRows`: the credits under a sampler come from such
  rows, and every choice of rows comes from a sampler. The rows do not depend on the action, so this
  describes the credits of all actions at once.
* `creditPass_le_value`, `exists_value_eq_creditPass`: the backward pass is the least value over all
  choices of rows, because each row enters linearly.
* `actionCreditRange`: the values form an interval, because the rows form a convex set.
* `isLeast_leastCredit`, `isGreatest_greatestCredit`: the ends of the interval are the least and the
  greatest credit over all samplers with the kernel.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Bounds (envelope_compact envelope_convex lowerTail nominal_mem_envelope rowEnvelope
  upperTail upperTail_eq_neg_lowerTail)
open Basic.Decision (expectation)
open Basic.Probability (IsRowStochastic)
open Basic.Sampling (sharedNoiseTable)
open Basic.Sequence (TokenKernel before traceMass_prod)

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {T : ℕ}

/-- The rows from which the backward pass chooses at the history `h`. At an action this is the row
that is constant `1`, at a history of the run `s` the point mass at the token of `s`, and after any
other history of the world every part of mass `taken K s h.length` of the law of the kernel. -/
noncomputable def creditRows (K : TokenKernel V) (A : Finset (Fin T)) (s : Fin T → V) (h : List V) :
    Set (V → ℝ) :=
  if hr : h.length < T then
    if (⟨h.length, hr⟩ : Fin T) ∈ A then {fun _ => 1}
    else if h = before [] s ⟨h.length, hr⟩ then {Pi.single (s ⟨h.length, hr⟩) 1}
    else rowEnvelope (K h) (taken K s h.length)
  else {0}

variable {K : TokenKernel V} {A : Finset (Fin T)} {s : Fin T → V}

/-! ### Samplers and rows -/

omit [Fintype V] in
/-- For a complete run the weighted outcome is the outcome times the weight. -/
theorem weightedOutcome_ofFn (K : TokenKernel V) (g : List V → ℝ) (A : Finset (Fin T))
    (s : Fin T → V) (t : Fin T) (x : Fin T → V) :
    weightedOutcome K g A s t (List.ofFn x) = g (List.ofFn x) * actionWeight K A s t x := by
  rw [weightedOutcome, dite_eq_left (List.length_ofFn)]
  congr 2
  funext r
  simp

/-- A sampler and rows that agree with it after every history give the same credits. -/
private theorem actionCredit_eq_value_of_rows {U : Type v} [MeasurableSpace U] {μ : Measure U}
    [IsProbabilityMeasure μ] {f : List V → U → V} (hf : IsSampler K T μ f)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) {c : TokenKernel V}
    (action : ∀ h : List V, ∀ hr : h.length < T, (⟨h.length, hr⟩ : Fin T) ∈ A → c h = fun _ => 1)
    (world : ∀ h : List V, ∀ hr : h.length < T, (⟨h.length, hr⟩ : Fin T) ∉ A →
      c h = posteriorKernel μ f s f h) (g : List V → ℝ) {t : Fin T} (ht : t ∈ A) :
    actionCredit μ f g A s t = value c (weightedOutcome K g A s t) T [] := by
  rw [actionCredit_eq_sum hf pos g ht, value, expectation]
  refine Finset.sum_congr rfl fun x _ => ?_
  have len (r : Fin T) : (before [] x r).length = r := length_before_nil x r
  have hr (r : Fin T) : (before [] x r).length < T := by rw [len]; exact r.2
  have same (r : Fin T) : (⟨(before [] x r).length, hr r⟩ : Fin T) = r := Fin.ext (len r)
  have ones : ∏ r ∈ A, c (before [] x r) (x r) = 1 :=
    Finset.prod_eq_one fun r hA => by rw [action _ (hr r) (by rwa [same])]
  rw [List.nil_append, weightedOutcome_ofFn, traceMass_prod, ← Finset.prod_mul_prod_compl A, ones,
    one_mul, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun r hA => by
    rw [world _ (hr r) (by rw [same]; exact Finset.mem_compl.mp hA)]

omit [Fintype V] in
/-- After the history of the run, given that the noise gave the run its token, the answer is this
token. -/
theorem posteriorKernel_on_run {U : Type v} [MeasurableSpace U] {μ : Measure U}
    [IsProbabilityMeasure μ] {f : List V → U → V} (hf : IsSampler K T μ f)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (r : Fin T) :
    posteriorKernel μ f s f (before [] s r) = Pi.single (s r) 1 := by
  have len : (before [] s r).length = r := length_before_nil s r
  have hr : (before [] s r).length < T := by rw [len]; exact r.2
  have same : (⟨(before [] s r).length, hr⟩ : Fin T) = r := Fin.ext len
  have law := hf.law (before [] s r) hr (s r)
  funext b
  rw [posteriorKernel_eq_div hf s f hr, same, sharedNoiseTable]
  by_cases hb : b = s r
  · subst hb
    simp only [and_self, law, Pi.single_eq_same, div_self (pos r).ne']
  · have none : {z | f (before [] s r) z = s r ∧ f (before [] s r) z = b} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      exact fun h h' => hb (h'.symm.trans h)
    rw [none, measureReal_empty, zero_div, Pi.single_eq_of_ne hb]

/-- **The credits of a sampler come from rows.** For every sampler there are rows in `creditRows`
such that the credit of every action is the value of the recursion with these rows. -/
theorem exists_creditRows (hK : IsRowStochastic K) {U : Type v} [MeasurableSpace U] {μ : Measure U}
    [IsProbabilityMeasure μ] {f : List V → U → V} (hf : IsSampler K T μ f)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (A : Finset (Fin T)) (g : List V → ℝ) :
    ∃ c : TokenKernel V, (∀ h, c h ∈ creditRows K A s h) ∧
      ∀ t ∈ A, actionCredit μ f g A s t = value c (weightedOutcome K g A s t) T [] := by
  let c : TokenKernel V := fun h =>
    if hr : h.length < T then
      if (⟨h.length, hr⟩ : Fin T) ∈ A then fun _ => 1 else posteriorKernel μ f s f h
    else 0
  have action (h : List V) (hr : h.length < T) (hA : (⟨h.length, hr⟩ : Fin T) ∈ A) :
      c h = fun _ => 1 := by simp only [c, dite_eq_left hr, ite_eq_left hA]
  have world (h : List V) (hr : h.length < T) (hA : (⟨h.length, hr⟩ : Fin T) ∉ A) :
      c h = posteriorKernel μ f s f h := by simp only [c, dite_eq_left hr, ite_eq_right hA]
  refine ⟨c, fun h => ?_, fun t ht => actionCredit_eq_value_of_rows hf pos action world g ht⟩
  by_cases hr : h.length < T
  · by_cases hA : (⟨h.length, hr⟩ : Fin T) ∈ A
    · simp only [creditRows, dite_eq_left hr, ite_eq_left hA, action h hr hA, mem_singleton_iff]
    · rw [creditRows, dite_eq_left hr, ite_eq_right hA, world h hr hA]
      by_cases run : h = before [] s ⟨h.length, hr⟩
      · rw [ite_eq_left run, mem_singleton_iff]
        conv_lhs => rw [run]
        exact posteriorKernel_on_run hf pos _
      · rw [ite_eq_right run]
        exact posteriorKernel_mem_rowEnvelope hK hf pos hr
  · simp only [creditRows, c, dite_eq_right hr, mem_singleton_iff]

/-- **Every choice of rows comes from a sampler.** For every choice of one row from `creditRows`
after each history there is one sampler with the kernel such that the credit of every action is the
value of the recursion with these rows. -/
theorem exists_sampler_of_creditRows (hK : IsRowStochastic K)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) {c : TokenKernel V}
    (rows : ∀ h, c h ∈ creditRows K A s h) (g : List V → ℝ) :
    ∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
      IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧
        (∀ (h : List V) (hr : h.length < T), (⟨h.length, hr⟩ : Fin T) ∉ A →
          posteriorKernel μ f s f h = c h) ∧
        ∀ t ∈ A, actionCredit μ f g A s t = value c (weightedOutcome K g A s t) T [] := by
  have own (h : List V) (hr : h.length < T) : K h ∈ rowEnvelope (K h) (taken K s h.length) := by
    rw [taken, dite_eq_left hr]
    exact nominal_mem_envelope _ (hK h) (pos _) ((hK _).le_one _)
  let c' : TokenKernel V := fun h =>
    if hr : h.length < T then
      if (⟨h.length, hr⟩ : Fin T) ∈ A ∨ h = before [] s ⟨h.length, hr⟩ then K h else c h
    else K h
  have rows' (h : List V) (hr : h.length < T) :
      c' h ∈ rowEnvelope (K h) (taken K s h.length) := by
    by_cases free : (⟨h.length, hr⟩ : Fin T) ∈ A ∨ h = before [] s ⟨h.length, hr⟩
    · simp only [c', dite_eq_left hr, ite_eq_left free]
      exact own h hr
    · have row := rows h
      obtain ⟨hA, run⟩ := not_or.mp free
      rw [creditRows, dite_eq_left hr, ite_eq_right hA, ite_eq_right run] at row
      simpa only [c', dite_eq_left hr, ite_eq_right free] using row
  obtain ⟨U, _, μ, f, _, hf, hit⟩ := exists_sampler_of_rows hK pos rows'
  have action (h : List V) (hr : h.length < T) (hA : (⟨h.length, hr⟩ : Fin T) ∈ A) :
      c h = fun _ => 1 := by
    have row := rows h
    rwa [creditRows, dite_eq_left hr, ite_eq_left hA] at row
  have world (h : List V) (hr : h.length < T) (hA : (⟨h.length, hr⟩ : Fin T) ∉ A) :
      c h = posteriorKernel μ f s f h := by
    have row := rows h
    rw [creditRows, dite_eq_left hr, ite_eq_right hA] at row
    by_cases run : h = before [] s ⟨h.length, hr⟩
    · rw [ite_eq_left run, mem_singleton_iff] at row
      rw [row]
      conv_rhs => rw [run]
      exact (posteriorKernel_on_run hf pos _).symm
    · have off : ¬ h <+: List.ofFn s := fun p => run (List.prefix_iff_eq_take.mp p)
      rw [hit h hr off]
      simp only [c', dite_eq_left hr, ite_eq_right (not_or.mpr ⟨hA, run⟩)]
  exact ⟨U, _, μ, f, inferInstance, hf, fun h hr hA => (world h hr hA).symm,
    fun t ht => actionCredit_eq_value_of_rows hf pos action world g ht⟩

/-! ### The backward pass -/

omit [DecidableEq V] in
private theorem row_mean_continuous (z : V → ℝ) : Continuous fun r : V → ℝ => ∑ b, r b * z b := by
  fun_prop

/-- **One step of the backward pass.** The value of the backward pass with the worst parts is the
least value over the rows in `creditRows`. -/
theorem isLeast_creditPass (hK : IsRowStochastic K) (pos : ∀ r, 0 < K (before [] s r) (s r))
    (G : List V → ℝ) (n : ℕ) (h : List V) :
    IsLeast ((fun r => ∑ b, r b * creditPass lowerTail K A s G n (h ++ [b])) '' creditRows K A s h)
      (creditPass lowerTail K A s G (n + 1) h) := by
  rw [creditPass, creditRows]
  by_cases hr : h.length < T
  · rw [dite_eq_left hr, dite_eq_left hr]
    by_cases hA : (⟨h.length, hr⟩ : Fin T) ∈ A
    · rw [ite_eq_left hA, ite_eq_left hA, image_singleton]
      simp
    · rw [ite_eq_right hA, ite_eq_right hA]
      by_cases run : h = before [] s ⟨h.length, hr⟩
      · rw [ite_eq_left run, ite_eq_left run, image_singleton]
        simp [Pi.single_apply]
      · rw [ite_eq_right run, ite_eq_right run]
        have ne : (rowEnvelope (K h) (taken K s h.length)).Nonempty := by
          rw [taken, dite_eq_left hr]
          exact ⟨_, nominal_mem_envelope _ (hK h) (pos _) ((hK _).le_one _)⟩
        exact ((envelope_compact _ _).image (row_mean_continuous _)).isLeast_sInf (ne.image _)
  · rw [dite_eq_right hr, dite_eq_right hr, image_singleton]
    simp

/-- Every row in `creditRows` is nonnegative. -/
theorem creditRows_nonneg {h : List V} {r : V → ℝ} (hr : r ∈ creditRows K A s h) (b : V) :
    0 ≤ r b := by
  unfold creditRows at hr
  split_ifs at hr
  · rw [mem_singleton_iff] at hr
    simp [hr]
  · rw [mem_singleton_iff] at hr
    rw [hr, Pi.single_apply]
    split_ifs <;> simp
  · exact (hr.1 b).1
  · rw [mem_singleton_iff] at hr
    simp [hr]

/-- The rows in `creditRows` form a convex set. -/
theorem creditRows_convex (K : TokenKernel V) (A : Finset (Fin T)) (s : Fin T → V) (h : List V) :
    Convex ℝ (creditRows K A s h) := by
  unfold creditRows
  split_ifs
  · exact convex_singleton _
  · exact convex_singleton _
  · exact envelope_convex _ _
  · exact convex_singleton _

/-- **The backward pass is a lower bound.** It is at most the value of the recursion for every
choice of rows in `creditRows`. -/
theorem creditPass_le_value (hK : IsRowStochastic K) (pos : ∀ r, 0 < K (before [] s r) (s r))
    {c : TokenKernel V} (rows : ∀ h, c h ∈ creditRows K A s h) (G : List V → ℝ) (n : ℕ)
    (h : List V) : creditPass lowerTail K A s G n h ≤ value c G n h := by
  induction n generalizing h with
  | zero => rw [creditPass, value_at_end]
  | succ n ih =>
    rw [value_one_step]
    refine ((isLeast_creditPass hK pos G n h).2 ⟨c h, rows h, rfl⟩).trans ?_
    exact Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (ih _) (creditRows_nonneg (rows h) b)

/-- **The backward pass is attained.** Some choice of rows in `creditRows` gives the recursion the
value of the backward pass. -/
theorem exists_value_eq_creditPass (hK : IsRowStochastic K)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (A : Finset (Fin T)) (G : List V → ℝ) (N : ℕ) :
    ∃ c : TokenKernel V, (∀ h, c h ∈ creditRows K A s h) ∧
      ∀ n h, h.length + n = N → value c G n h = creditPass lowerTail K A s G n h := by
  choose row mem eq using fun n h => (isLeast_creditPass (A := A) hK pos G n h).1
  refine ⟨fun h => row (N - (h.length + 1)) h, fun h => mem _ h, fun n => ?_⟩
  induction n with
  | zero => exact fun h _ => by rw [creditPass, value_at_end]
  | succ n ih =>
    intro h len
    rw [value_one_step, ← eq n h, show N - (h.length + 1) = n by omega]
    exact Finset.sum_congr rfl fun b _ => by
      rw [ih (h ++ [b]) (by simp only [List.length_append, List.length_singleton]; omega)]

/-- The backward pass with the best parts is the one with the worst parts for the opposite
outcome. -/
theorem creditPass_upperTail (K : TokenKernel V) (A : Finset (Fin T)) (s : Fin T → V)
    (G : List V → ℝ) (n : ℕ) (h : List V) :
    creditPass upperTail K A s G n h = -creditPass lowerTail K A s (fun h => -G h) n h := by
  induction n generalizing h with
  | zero => simp [creditPass]
  | succ n ih =>
    simp only [creditPass, ih, upperTail_eq_neg_lowerTail, neg_neg]
    split_ifs <;> simp

omit [DecidableEq V] in
/-- The recursion with the opposite outcome has the opposite value. -/
private theorem value_neg (c : TokenKernel V) (G : List V → ℝ) (n : ℕ) (h : List V) :
    value c (fun h => -G h) n h = -value c G n h := by
  simp [value, expectation]

omit [DecidableEq V] in
/-- **All values between.** If two choices of rows are allowed and the allowed rows form a convex
set after every history, then every number between the values of the recursion for the two choices
is its value for some allowed choice. -/
private theorem exists_value_eq_of_mem_Icc {R : List V → Set (V → ℝ)} (convex : ∀ h, Convex ℝ (R h))
    {c c' : TokenKernel V} (hc : ∀ h, c h ∈ R h) (hc' : ∀ h, c' h ∈ R h) (G : List V → ℝ) (n : ℕ)
    (h : List V) {v : ℝ} (hv : v ∈ Icc (value c G n h) (value c' G n h)) :
    ∃ d : TokenKernel V, (∀ h, d h ∈ R h) ∧ value d G n h = v := by
  let mix (θ : ℝ) : TokenKernel V := fun h b => (1 - θ) * c h b + θ * c' h b
  have cont : Continuous fun θ => value (mix θ) G n h := by
    simp only [value, expectation, traceMass_prod, mix]
    fun_prop
  have start : mix 0 = c := by funext h b; simp [mix]
  have stop : mix 1 = c' := by funext h b; simp [mix]
  have between : v ∈ Icc (value (mix 0) G n h) (value (mix 1) G n h) := by rwa [start, stop]
  obtain ⟨θ, hθ, eq⟩ := intermediate_value_Icc zero_le_one cont.continuousOn between
  exact ⟨mix θ, fun h => convex h (hc h) (hc' h) (sub_nonneg.mpr hθ.2) hθ.1 (sub_add_cancel 1 θ),
    eq⟩

/-! ### The range -/

/-- **The range of the recursion.** The values of the recursion over all choices of rows in
`creditRows` are the numbers between the two backward passes. -/
theorem exists_creditRows_value_iff (hK : IsRowStochastic K)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (A : Finset (Fin T)) (G : List V → ℝ) (v : ℝ) :
    (∃ c : TokenKernel V, (∀ h, c h ∈ creditRows K A s h) ∧ value c G T [] = v) ↔
      v ∈ Icc (creditPass lowerTail K A s G T []) (creditPass upperTail K A s G T []) := by
  rw [creditPass_upperTail]
  constructor
  · rintro ⟨c, rows, rfl⟩
    have up := creditPass_le_value hK pos rows (fun h => -G h) T []
    rw [value_neg] at up
    exact ⟨creditPass_le_value hK pos rows G T [], by linarith⟩
  · intro hv
    obtain ⟨c, rows, low⟩ := exists_value_eq_creditPass hK pos A G T
    obtain ⟨c', rows', high⟩ := exists_value_eq_creditPass hK pos A (fun h => -G h) T
    have low := low T [] (by simp)
    have high := high T [] (by simp)
    rw [value_neg] at high
    rw [← low, ← high, neg_neg] at hv
    exact exists_value_eq_of_mem_Icc (creditRows_convex K A s) rows rows' G T [] hv

/-- **The range of the credit.** For every sampler with the kernel the credit of an action lies
between the two backward passes, and every number between them is the credit under some sampler. -/
theorem actionCreditRange : ActionCreditRange.{u, v} := by
  intro V _ _ K hK g T A s pos t ht
  have range := exists_creditRows_value_iff hK pos A (weightedOutcome K g A s t)
  refine ⟨?_, fun {U} _ {μ} _ {f} hf => ?_, fun c hc => ?_⟩
  · obtain ⟨c, rows, _⟩ := exists_value_eq_creditPass hK pos A (weightedOutcome K g A s t) T
    have mem := (range _).mp ⟨c, rows, rfl⟩
    exact mem.1.trans mem.2
  · obtain ⟨c, rows, eq⟩ := exists_creditRows hK hf pos A g
    exact (range _).mp ⟨c, rows, (eq t ht).symm⟩
  · obtain ⟨c, rows, rfl⟩ := (range c).mpr hc
    obtain ⟨U, _, μ, f, prob, hf, _, eq⟩ := exists_sampler_of_creditRows hK pos rows g
    exact ⟨U, _, μ, f, prob, hf, eq t ht⟩

/-- **The least credit.** The backward pass with the worst parts is the least credit of the action
over all samplers with the kernel. -/
theorem isLeast_leastCredit (hK : IsRowStochastic K) (pos : ∀ r, 0 < K (before [] s r) (s r))
    (g : List V → ℝ) {t : Fin T} (ht : t ∈ A) :
    IsLeast {c | ∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
      IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧ actionCredit μ f g A s t = c}
      (leastCredit K g A s t) := by
  obtain ⟨le, bound, attained⟩ := actionCreditRange.{u, u} hK g A pos t ht
  exact ⟨attained _ (left_mem_Icc.mpr le), fun c ⟨U, _, μ, f, _, hf, eq⟩ => eq ▸ (bound hf).1⟩

/-- **The greatest credit.** The backward pass with the best parts is the greatest credit of the
action over all samplers with the kernel. -/
theorem isGreatest_greatestCredit (hK : IsRowStochastic K)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (g : List V → ℝ) {t : Fin T} (ht : t ∈ A) :
    IsGreatest {c | ∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
      IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧ actionCredit μ f g A s t = c}
      (greatestCredit K g A s t) := by
  obtain ⟨le, bound, attained⟩ := actionCreditRange.{u, u} hK g A pos t ht
  exact ⟨attained _ (right_mem_Icc.mpr le), fun c ⟨U, _, μ, f, _, hf, eq⟩ => eq ▸ (bound hf).2⟩

end WhichStep.Replay
