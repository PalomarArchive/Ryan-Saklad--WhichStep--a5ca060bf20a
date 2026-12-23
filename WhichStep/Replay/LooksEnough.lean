module

public import WhichStep.Replay.LooksMethod

/-! # The price of a method that is right for all samplers

The method `collectCopies` buys the looks of a plan and then draws until `N` noises have fitted at
every later step. Let the plan have about `N` times the looks of the cheapest mix for one copy.
While it is carried out, `N` noises fit on average at every later step, and the number varies by an
amount of order `√N`. So on average only a number of draws of order `√N` is needed afterwards.

* `lintegral_asked_collect_le`: a bound for the price from a bound for the number of noises that are
  still missing. `lintegral_pays_collect_eq`: the exact price from the exact mean of this number.
* `ae_exists_stop_collectCopies`: the method stops.
* `lintegral_pays_collect_le`: the price of the method for any plan that is large enough.
* `one_sub_le_real_collectCopies`: how often the method is right, for a given `N`.
* `looksEnough`: the headline statement.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory ProbabilityTheory Set
open Basic.Sampling (MeasurableFibres)
open Basic.Sequence (TokenKernel before)
open Basic.Feasibility
open Basic.Testing
open scoped ENNReal

universe u v w

/-! ### The price of the method -/

section Price

variable {V : Type u} {U : Type v} {T : ℕ} {ι : Type w} [Fintype ι] [Fintype V] [DecidableEq V]
  [MeasurableSpace U] {K : TokenKernel V} {μ : Measure U} [IsProbabilityMeasure μ]
  {f : List V → U → V} {s : Fin T → V} {g : List V → ℝ} {t : Fin T} {a : V} {N : ℕ}
  {menu : ι → Look T} {plan : List ι} {pick : Later t → ι}

omit [Fintype ι] in
/-- The mean of a weighted sum over the later steps. -/
theorem integral_add_sum_read (fib : ∀ h, MeasurableFibres (f h)) (w : Look T) (A : ℝ)
    (B : Later t → ℝ) (F : List (Table V T) → Later t → ℝ) :
    ∫ ω, (A + ∑ r, B r * F (w.read f s ω).1 r) ∂supply μ T =
      A + ∑ r, B r * ∫ ω, F (w.read f s ω).1 r ∂supply μ T := by
  have int (r : Later t) : Integrable (fun ω => B r * F (w.read f s ω).1 r) (supply μ T) :=
    (integrable_read fib w fun l => F l r).const_mul _
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun r _ => int r), integral_const,
    integral_finsetSum _ fun r _ => int r]
  simp [integral_const_mul]

omit [Fintype ι] in
/-- One draw of a later step at which noises are missing lowers the mean number of missing noises of
this step by the probability that a noise fits, and it changes nothing at the other steps. -/
theorem integral_missing_draw (sampler : IsSampler K T μ f) {L : List (Table V T)} {i : Fin T}
    (missing : fitCount s i L < N) (r : Fin T) :
    ∫ ω, ((N - fitCount s r (L ++ ((Look.draw i).read f s ω).1) : ℕ) : ℝ) ∂supply μ T =
      ((N - fitCount s r L : ℕ) : ℝ) - if r = i then taken K s i else 0 := by
  have split (ω : Fin T → ℕ → U) :
      ((N - fitCount s r (L ++ ((Look.draw i).read f s ω).1) : ℕ) : ℝ) =
        ((N - fitCount s r L : ℕ) : ℝ) - fitCount s r ((Look.draw i).read f s ω).1 := by
    have one : fitCount s r ((Look.draw i).read f s ω).1 ≤ 1 := fitCount_read_le _ _ _
    rw [fitCount_append]
    by_cases h : r = i
    · subst h
      rw [← Nat.sub_sub, Nat.cast_sub (by omega)]
    · have none : fitCount s r ((Look.draw i).read f s ω).1 = 0 := by
        simp [fitCount, Look.draw, Look.read, tableOf, Ne.symm h]
      rw [none]
      simp
  simp only [split]
  rw [integral_sub (integrable_const _)
    (integrable_read sampler.fibres (Look.draw i) fun l => (fitCount s r l : ℝ)),
    integral_fitCount_read sampler, Look.brings_draw]
  by_cases h : r = i
  · subst h
    simp
  · simp [h]

/-- What the method still has to pay, if on average `need past r` noises of the later step `r` are
missing after the plan: the rest of the plan, and `1 / α r` draws for every missing noise. -/
noncomputable def furtherPrice (K : TokenKernel V) (s : Fin T → V) (c : ι → ℝ) (plan : List ι)
    (pick : Later t → ι) (need : List ((ι ⊕ Fin T) × List (Table V T)) → Later t → ℝ)
    (past : List ((ι ⊕ Fin T) × List (Table V T))) : ℝ :=
  ((plan.drop past.length).map c).sum + ∑ r, c (pick r) / taken K s r * need past r

variable {c : ι → ℝ} {need : List ((ι ⊕ Fin T) × List (Table V T)) → Later t → ℝ}

omit [Fintype ι] [Fintype V] [DecidableEq V] in
theorem furtherPrice_nonneg (pos : ∀ r, 0 < K (before [] s r) (s r)) (hc : ∀ w, 0 ≤ c w)
    (need0 : ∀ past r, 0 ≤ need past r) (past : List ((ι ⊕ Fin T) × List (Table V T))) :
    0 ≤ furtherPrice K s c plan pick need past := by
  refine add_nonneg (List.sum_nonneg fun x hx => ?_) (Finset.sum_nonneg fun r _ =>
    mul_nonneg (div_nonneg (hc _) (by rw [taken_fin]; exact (pos r).le)) (need0 past r))
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
  exact hc w

omit [Fintype ι] in
/-- The mean of the further price after one more look. -/
theorem add_lintegral_furtherPrice (sampler : IsSampler K T μ f)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (hc : ∀ w, 0 ≤ c w)
    (need0 : ∀ past r, 0 ≤ need past r) (past : List ((ι ⊕ Fin T) × List (Table V T))) (w : ι) :
    ENNReal.ofReal (c w) + ∫⁻ ω, ENNReal.ofReal (furtherPrice K s c plan pick need
        ((.inl w, ((menu w).read f s ω).1) :: past)) ∂supply μ T =
      ENNReal.ofReal (c w + (((plan.drop (past.length + 1)).map c).sum + ∑ r, c (pick r) /
        taken K s r * ∫ ω, need ((.inl w, ((menu w).read f s ω).1) :: past) r ∂supply μ T)) := by
  have nonneg := furtherPrice_nonneg (plan := plan) (pick := pick) pos hc need0
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_read sampler.fibres (menu w) fun l =>
      furtherPrice K s c plan pick need ((.inl w, l) :: past))
      (Filter.Eventually.of_forall fun ω => nonneg _),
    ← ENNReal.ofReal_add (hc w) (integral_nonneg fun ω => nonneg _)]
  congr 2
  simp only [furtherPrice, List.length_cons]
  exact integral_add_sum_read sampler.fibres (menu w) _ _ fun l r => need ((.inl w, l) :: past) r

omit [Fintype ι] in
/-- One look of the plan, and all that comes after it. -/
theorem price_plan_step (sampler : IsSampler K T μ f) (pos : ∀ r, 0 < K (before [] s r) (s r))
    (hc : ∀ w, 0 ≤ c w) (need0 : ∀ past r, 0 ≤ need past r)
    {past : List ((ι ⊕ Fin T) × List (Table V T))} {w : ι} (hw : plan[past.length]? = some w) :
    ENNReal.ofReal (c w) + ∫⁻ ω, ENNReal.ofReal (furtherPrice K s c plan pick need
        ((.inl w, ((menu w).read f s ω).1) :: past)) ∂supply μ T =
      ENNReal.ofReal (((plan.drop past.length).map c).sum + ∑ r, c (pick r) / taken K s r *
        ∫ ω, need ((.inl w, ((menu w).read f s ω).1) :: past) r ∂supply μ T) := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hw
  rw [add_lintegral_furtherPrice sampler pos hc need0, List.drop_eq_getElem_cons hlt, hget,
    List.map_cons, List.sum_cons, add_assoc]

omit [Fintype ι] in
/-- After the plan, one draw at a step at which noises are missing costs on average exactly what it
saves later. -/
theorem price_draw_step (sampler : IsSampler K T μ f) (pos : ∀ r, 0 < K (before [] s r) (s r))
    (hc : ∀ w, 0 ≤ c w) (hpick : ∀ r, menu (pick r) = Look.draw r)
    (need0 : ∀ past r, 0 ≤ need past r)
    (last : ∀ past : List ((ι ⊕ Fin T) × List (Table V T)), plan.length ≤ past.length →
      ∀ r : Later t, need past r = ((N - fitCount s r (shown past) : ℕ) : ℝ))
    {past : List ((ι ⊕ Fin T) × List (Table V T))} (long : plan.length ≤ past.length)
    {i : Later t} (few : fitCount s i (shown past) < N) :
    ENNReal.ofReal (c (pick i)) + ∫⁻ ω, ENNReal.ofReal (furtherPrice K s c plan pick need
        ((.inl (pick i), ((menu (pick i)).read f s ω).1) :: past)) ∂supply μ T =
      ENNReal.ofReal (furtherPrice K s c plan pick need past) := by
  have hα : taken K s i ≠ 0 := by
    rw [taken_fin]
    exact (pos i).ne'
  have still (l : List (Table V T)) (r : Later t) :
      need ((.inl (pick i), l) :: past) r = ((N - fitCount s r (shown past ++ l) : ℕ) : ℝ) := by
    rw [last _ (by simp only [List.length_cons]; omega), shown_cons]
  rw [add_lintegral_furtherPrice sampler pos hc need0]
  congr 1
  simp only [furtherPrice, still, hpick i, integral_missing_draw sampler few,
    List.drop_eq_nil_of_le long, List.drop_eq_nil_of_le (long.trans (Nat.le_succ _)),
    last past long, List.map_nil, List.sum_nil, zero_add, mul_sub, Finset.sum_sub_distrib,
    Subtype.val_inj, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    div_mul_cancel₀ _ hα]
  ring

/-- **The price of the method, from a bound for the missing noises.** Let `need past r` be a number
that bounds how many noises of the later step `r` will be missing after the plan: after the plan it
is the number of missing noises, and no look of the plan raises its mean. Then the method pays on
average at most the price of the plan and, for every later step, the price of a draw times
`need [] r` times the mean number `1 / α r` of draws for a fitting noise. The method passes over no
noise, so this holds for any price `e` of passing over a noise. -/
theorem lintegral_asked_collect_le (sampler : IsSampler K T μ f)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (hc : ∀ w, 0 ≤ c w)
    (hpick : ∀ r, menu (pick r) = Look.draw r) (need0 : ∀ past r, 0 ≤ need past r)
    (last : ∀ past : List ((ι ⊕ Fin T) × List (Table V T)), plan.length ≤ past.length →
      ∀ r : Later t, need past r = ((N - fitCount s r (shown past) : ℕ) : ℝ))
    (next : ∀ past w, plan[past.length]? = some w → ∀ r : Later t,
      ∫ ω, need ((.inl w, ((menu w).read f s ω).1) :: past) r ∂supply μ T ≤ need past r)
    (e : Fin T → ℝ≥0∞) :
    ∫⁻ ω, ∑ j, Sum.elim (fun w => ENNReal.ofReal (c w)) e j *
        asked (carryOut menu f s) (collectCopies plan pick g s a N) j ω ∂supply μ T ≤
      ENNReal.ofReal ((plan.map c).sum + ∑ r, c (pick r) / taken K s r * need [] r) := by
  let _ : MeasurableSpace (Table V T) := ⊤
  let _ : MeasurableSpace (List (Table V T)) := ⊤
  have fib := sampler.fibres
  refine lintegral_sum_mul_asked_le (P := fun _ : Unit => supply μ T)
    (M := collectCopies plan pick g s a N)
    (isRenewing_carryOut (s := s) (isRenewing_plain fib) fib menu)
    (cost := Sum.elim (fun w => ENNReal.ofReal (c w)) e)
    (G := fun past => ENNReal.ofReal (furtherPrice K s c plan pick need past)) ?_ ()
  rintro _ past j ask
  rcases collectCopies_cases plan pick g s a N past with ⟨w, hw, h⟩ | ⟨long, i, few, h⟩ | ⟨_, _, h⟩
  · obtain rfl := Sum.inl_injective (h.symm.trans ask)
    refine (price_plan_step sampler pos hc need0 hw).trans_le (ENNReal.ofReal_le_ofReal ?_)
    refine add_le_add_right (Finset.sum_le_sum fun r _ =>
      mul_le_mul_of_nonneg_left (next past w hw r) (div_nonneg (hc _) ?_)) _
    rw [taken_fin]
    exact (pos r).le
  · obtain rfl := Sum.inl_injective (h.symm.trans ask)
    exact (price_draw_step sampler pos hc hpick need0 last long few).le
  · exact absurd (h.symm.trans ask) Sum.inr_ne_inl

omit [Fintype V] [MeasurableSpace U] in
/-- To pass over a noise is free. -/
theorem pays_eq_sum (c : ι → ℝ) (M : LookMethod V T ι) (ω : Fin T → ℕ → U) :
    pays menu c f s M ω = ∑ j, Sum.elim (fun w => ENNReal.ofReal (c w)) (fun _ => 0) j *
      asked (carryOut menu f s) M j ω := by
  rw [pays, Fintype.sum_sum_type]
  simp

/-- **The method stops**, almost surely. -/
theorem ae_exists_stop_collectCopies (sampler : IsSampler K T μ f)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (hpick : ∀ r, menu (pick r) = Look.draw r) :
    ∀ᵐ ω ∂supply μ T, ∃ n x, collectCopies plan pick g s a N
      (seen (carryOut menu f s) (collectCopies plan pick g s a N) [] ω n) = .inr x := by
  let _ : MeasurableSpace (Table V T) := ⊤
  let _ : MeasurableSpace (List (Table V T)) := ⊤
  have fib := sampler.fibres
  let need (past : List ((ι ⊕ Fin T) × List (Table V T))) (r : Later t) : ℝ :=
    if plan.length ≤ past.length then ((N - fitCount s r (shown past) : ℕ) : ℝ) else N
  have need_le (past : List ((ι ⊕ Fin T) × List (Table V T))) (r : Later t) : need past r ≤ N := by
    simp only [need]
    split_ifs
    · exact Nat.cast_le.mpr (Nat.sub_le _ _)
    · exact le_rfl
  have price := lintegral_asked_collect_le (g := g) (a := a) (N := N) (plan := plan)
    (c := fun _ => 1) (need := need) sampler pos (fun _ => zero_le_one) hpick
    (fun past r => by simp only [need]; split_ifs <;> exact Nat.cast_nonneg _)
    (fun past long r => ite_eq_left long)
    (fun past w hw r => by
      have short : ¬ plan.length ≤ past.length :=
        not_le.mpr (List.getElem?_eq_some_iff.mp hw).1
      calc _ ≤ ∫ _, (N : ℝ) ∂supply μ T :=
            integral_mono (integrable_read fib (menu w) fun l => need ((.inl w, l) :: past) r)
              (integrable_const _) fun ω => need_le _ r
        _ = need past r := by simp [need, short]) fun _ => 1
  refine ae_exists_stop (P := fun _ : Unit => supply μ T) (σ := ())
    (isRenewing_carryOut (s := s) (isRenewing_plain fib) fib menu) (ne_top_of_le_ne_top
      ENNReal.ofReal_ne_top (le_of_eq_of_le (lintegral_congr fun ω => ?_) price))
  refine Finset.sum_congr rfl fun j _ => ?_
  cases j <;> simp

/-- **The exact price.** If every look of the plan keeps the mean of `need`, and `need` is bounded,
then the method pays on average exactly the price of the plan and, for every later step, the price
of a draw times `need [] r` times `1 / α r`. -/
theorem lintegral_pays_collect_eq (sampler : IsSampler K T μ f)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (hc : ∀ w, 0 ≤ c w)
    (hpick : ∀ r, menu (pick r) = Look.draw r) (need0 : ∀ past r, 0 ≤ need past r) {l : ℝ}
    (need1 : ∀ past r, need past r ≤ l)
    (last : ∀ past : List ((ι ⊕ Fin T) × List (Table V T)), plan.length ≤ past.length →
      ∀ r : Later t, need past r = ((N - fitCount s r (shown past) : ℕ) : ℝ))
    (next : ∀ past w, plan[past.length]? = some w → ∀ r : Later t,
      ∫ ω, need ((.inl w, ((menu w).read f s ω).1) :: past) r ∂supply μ T = need past r) :
    ∫⁻ ω, pays menu c f s (collectCopies plan pick g s a N) ω ∂supply μ T =
      ENNReal.ofReal ((plan.map c).sum + ∑ r, c (pick r) / taken K s r * need [] r) := by
  let _ : MeasurableSpace (Table V T) := ⊤
  let _ : MeasurableSpace (List (Table V T)) := ⊤
  have fib := sampler.fibres
  simp only [pays_eq_sum]
  refine le_antisymm (lintegral_asked_collect_le sampler pos hc hpick need0 last
    (fun past w hw r => (next past w hw r).le) fun _ => 0) ?_
  refine le_lintegral_sum_mul_asked (P := fun _ : Unit => supply μ T) (σ := ())
    (M := collectCopies plan pick g s a N)
    (isRenewing_carryOut (s := s) (isRenewing_plain fib) fib menu)
    (cost := Sum.elim (fun w => ENNReal.ofReal (c w)) fun _ => 0)
    (G := fun past => ENNReal.ofReal (furtherPrice K s c plan pick need past)) ?_
    (C := ENNReal.ofReal ((plan.map c).sum + ∑ r : Later t, c (pick r) / taken K s r * l))
    ENNReal.ofReal_ne_top (fun past => ENNReal.ofReal_le_ofReal (add_le_add ?_
      (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (need1 past r)
        (div_nonneg (hc _) (by rw [taken_fin]; exact (pos r).le))))) ?_
    (ae_exists_stop_collectCopies sampler pos hpick)
  · rintro _ past j ask
    rcases collectCopies_cases plan pick g s a N past with
      ⟨w, hw, h⟩ | ⟨long, i, few, h⟩ | ⟨_, _, h⟩
    · obtain rfl := Sum.inl_injective (h.symm.trans ask)
      refine le_of_eq (Eq.trans ?_ (price_plan_step sampler pos hc need0 hw).symm)
      simp only [next past w hw, furtherPrice]
    · obtain rfl := Sum.inl_injective (h.symm.trans ask)
      exact (price_draw_step sampler pos hc hpick need0 last long few).ge
    · exact absurd (h.symm.trans ask) Sum.inr_ne_inl
  · conv_rhs => rw [← List.take_append_drop past.length plan, List.map_append, List.sum_append]
    refine le_add_of_nonneg_left (List.sum_nonneg fun x hx => ?_)
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
    exact hc w
  · intro past x named
    rcases collectCopies_cases plan pick g s a N past with
      ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨long, full, _⟩
    · exact absurd (h.symm.trans named) Sum.inl_ne_inr
    · exact absurd (h.symm.trans named) Sum.inl_ne_inr
    · have none (r : Later t) : need past r = 0 := by
        rw [last past long r, Nat.sub_eq_zero_of_le (full r), Nat.cast_zero]
      simp [furtherPrice, none, List.drop_eq_nil_of_le long]

/-- **The price of the method.** Let the looks of the plan bring on average at least `N` fitting
noises of every later step. Then the method pays on average at most the price of the plan and the
price of a number of draws of order `√N`. -/
theorem lintegral_pays_collect_le (sampler : IsSampler K T μ f)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (hc : ∀ w, 0 ≤ c w)
    (hpick : ∀ r, menu (pick r) = Look.draw r) (hN : 0 < N) {l : ℝ}
    (size : ∀ w, ((menu w).size : ℝ) ≤ l)
    (enough : ∀ r : Later t, N ≤ (plan.map fun w =>
      taken K s r * (menu w).brings (fun r => taken K s r) r).sum) :
    ∫⁻ ω, pays menu c f s (collectCopies plan pick g s a N) ω ∂supply μ T ≤
      ENNReal.ofReal ((plan.map c).sum + ∑ r, c (pick r) / taken K s r *
        (plan.length * l ^ 2 / (2 * √N) + √N / 2)) := by
  have fib := sampler.fibres
  have root : 0 < √(N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  let m (r : Later t) (w : ι) : ℝ := taken K s r * (menu w).brings (fun r => taken K s r) r
  let far (past : List ((ι ⊕ Fin T) × List (Table V T))) (r : Later t) : ℝ :=
    (plan.map (m r)).sum - fitCount s r (shown past) - ((plan.drop past.length).map (m r)).sum
  let bound (past : List ((ι ⊕ Fin T) × List (Table V T))) (r : Later t) : ℝ :=
    (far past r ^ 2 + (plan.drop past.length).length * l ^ 2) / (2 * √N) + √N / 2
  let need (past : List ((ι ⊕ Fin T) × List (Table V T))) (r : Later t) : ℝ :=
    if plan.length ≤ past.length then ((N - fitCount s r (shown past) : ℕ) : ℝ) else bound past r
  have need_le (past : List ((ι ⊕ Fin T) × List (Table V T))) (r : Later t) :
      need past r ≤ bound past r := by
    simp only [need]
    split_ifs with long
    swap
    · exact le_rfl
    have rest : plan.drop past.length = [] := List.drop_eq_nil_of_le long
    have le : ((N - fitCount s r (shown past) : ℕ) : ℝ) ≤ |far past r| := by
      simp only [far, rest, List.map_nil, List.sum_nil, sub_zero]
      rcases le_total N (fitCount s r (shown past)) with h | h
      · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
        exact abs_nonneg _
      · rw [Nat.cast_sub h]
        exact (sub_le_sub_right (enough r) _).trans (le_abs_self _)
    refine le.trans ?_
    simp only [bound, rest, List.length_nil, Nat.cast_zero, zero_mul, add_zero]
    rw [← sq_abs (far past r), div_add_div _ _ (by positivity) two_ne_zero,
      le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (|far past r| - √N), Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N)]
  have price := lintegral_asked_collect_le (g := g) (a := a) (N := N) (plan := plan)
    (need := need) sampler pos hc hpick
    (fun past r => by
      simp only [need, bound]
      split_ifs
      · exact Nat.cast_nonneg _
      · positivity)
    (fun past long r => ite_eq_left long)
    (fun past w hw r => by
      obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hw
      have rest : plan.drop past.length = w :: plan.drop (past.length + 1) := by
        rw [List.drop_eq_getElem_cons hlt, hget]
      set y : ℝ := (plan.map (m r)).sum - fitCount s r (shown past) -
        ((plan.drop (past.length + 1)).map (m r)).sum with hy
      set k : ℝ := ((plan.drop (past.length + 1)).length : ℝ) * l ^ 2 with hk
      have new (L : List (Table V T)) : bound ((.inl w, L) :: past) r =
          ((y - fitCount s r L) ^ 2 + k) / (2 * √N) + √N / 2 := by
        simp only [bound, far, shown_cons, fitCount_append, List.length_cons, hy, hk]
        push_cast
        ring
      have old : bound past r = ((y - m r w) ^ 2 + l ^ 2 + k) / (2 * √N) + √N / 2 := by
        simp only [bound, far, rest, List.map_cons, List.sum_cons, List.length_cons, hy, hk]
        push_cast
        ring
      have int (φ : List (Table V T) → ℝ) := integrable_read (s := s) (μ := μ) fib (menu w) φ
      have l0 : (0 : ℝ) ≤ (menu w).size := Nat.cast_nonneg _
      calc _ ≤ ∫ ω, bound ((.inl w, ((menu w).read f s ω).1) :: past) r ∂supply μ T :=
            integral_mono (int fun L => need ((.inl w, L) :: past) r)
              (int fun L => bound ((.inl w, L) :: past) r) fun ω => need_le _ r
        _ = ((∫ ω, (y - fitCount s r ((menu w).read f s ω).1) ^ 2 ∂supply μ T) + k) / (2 * √N) +
              √N / 2 := by
            simp only [new]
            rw [integral_add ((int fun L => ((y - fitCount s r L) ^ 2 + k)).div_const _)
                (integrable_const _), integral_div,
              integral_add (int fun L => (y - fitCount s r L) ^ 2) (integrable_const _)]
            simp
        _ ≤ ((y - m r w) ^ 2 + l ^ 2 + k) / (2 * √N) + √N / 2 := by
            gcongr
            exact (integral_sq_sub_fitCount_le sampler (menu w) r y).trans
              (add_le_add_right (pow_le_pow_left₀ l0 (size w) 2) _)
        _ = need past r := by
            rw [← old]
            exact (ite_eq_right (not_le.mpr hlt)).symm) fun _ => 0
  have start (r : Later t) : need [] r ≤ plan.length * l ^ 2 / (2 * √N) + √N / 2 := by
    refine (need_le [] r).trans (le_of_eq ?_)
    simp [bound, far, shown, fitCount]
  calc _ = ∫⁻ ω, ∑ j, Sum.elim (fun w => ENNReal.ofReal (c w)) (fun _ => 0) j *
          asked (carryOut menu f s) (collectCopies plan pick g s a N) j ω ∂supply μ T :=
        lintegral_congr fun ω => pays_eq_sum c _ ω
    _ ≤ _ := price
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (add_le_add_right (Finset.sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_left (start r) (div_nonneg (hc _) ?_)) _)
        rw [taken_fin]
        exact (pos r).le

/-- **How often the method is right.** If `N` is at least `log (2 / δ) / (2 * ε ^ 2)`, the method
names the blame within `ε` with probability at least `1 - δ`. This holds for every sampler of every
agent that can produce the run. -/
theorem one_sub_le_real_collectCopies (sampler : IsSampler K T μ f)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (hpick : ∀ r, menu (pick r) = Look.draw r)
    (hg : ∀ h, g h ∈ Icc (0 : ℝ) 1) (hN : 0 < N) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (enough : Real.log (2 / δ) / (2 * ε ^ 2) ≤ N) :
    1 - δ ≤ (supply μ T).real {ω | NamesNear (carryOut menu f s) (collectCopies plan pick g s a N)
      (blame μ f g s t a) ε ω} := by
  have h := one_sub_le_collectCopies (ε := ε) sampler pos hg hN hε.le
    (ae_exists_stop_collectCopies (menu := menu) (g := g) (a := a) (N := N) (plan := plan) sampler
      pos hpick)
  have small : 2 * Real.exp (-2 * N * ε ^ 2) ≤ δ := by
    have ratio : 0 < 2 / δ := div_pos two_pos hδ
    have le : Real.log (2 / δ) ≤ N * (2 * ε ^ 2) := (div_le_iff₀ (by positivity)).mp enough
    calc 2 * Real.exp (-2 * N * ε ^ 2) ≤ 2 * Real.exp (-Real.log (2 / δ)) := by
          gcongr
          linarith
      _ = δ := by
          rw [Real.exp_neg, Real.exp_log ratio, inv_div]
          ring
  rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _),
    ENNReal.ofReal_sub _ hδ.le, ENNReal.ofReal_one]
  exact (tsub_le_tsub_left (ENNReal.ofReal_le_ofReal small) 1).trans h

end Price

/-! ### The headline statement -/

/-- A list with `k w` copies of every `w`. -/
theorem exists_plan {ι : Type w} [Fintype ι] (k : ι → ℕ) :
    ∃ plan : List ι, ∀ F : ι → ℝ, (plan.map F).sum = ∑ w, k w * F w := by
  classical
  suffices h : ∀ S : Finset ι, ∃ plan : List ι, ∀ F : ι → ℝ,
      (plan.map F).sum = ∑ w ∈ S, k w * F w from h Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨[], fun F => by simp⟩
  | insert w S hw ih =>
    obtain ⟨plan, h⟩ := ih
    exact ⟨List.replicate (k w) w ++ plan, fun F => by
      rw [List.map_append, List.sum_append, h, Finset.sum_insert hw, List.map_replicate,
        List.sum_replicate, nsmul_eq_mul]⟩

/-- If a draw is for sale at every later step, some mix of looks brings enough. -/
theorem leastPrice_ne_top_of_draws {ι : Type w} [Fintype ι] {T : ℕ} {menu : ι → Look T} (c : ι → ℝ)
    {t : Fin T} {pick : Later t → ι} (hpick : ∀ r, menu (pick r) = Look.draw r) {α : Fin T → ℝ}
    (hα : ∀ r, α r ∈ Icc (0 : ℝ) 1) :
    leastPrice c (fun w => (menu w).brings α) (fun r => if t < r then 1 / α r else 0) ≠ ∞ := by
  classical
  have mix : IsMix (fun w => (menu w).brings α) (fun r => if t < r then 1 / α r else 0)
      fun w => ∑ i : Later t, if pick i = w then 1 / α i else 0 := by
    have inv (i : Later t) : 0 ≤ 1 / α i := one_div_nonneg.mpr (hα i).1
    refine ⟨fun w => Finset.sum_nonneg fun i _ => by split_ifs <;> [exact inv i; exact le_rfl],
      fun r => ?_⟩
    have swap : ∑ w, (∑ i : Later t, if pick i = w then 1 / α i else 0) * (menu w).brings α r =
        ∑ i : Later t, 1 / α i * (menu (pick i)).brings α r := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by simp
    have terms (i : Later t) : 0 ≤ 1 / α i * (menu (pick i)).brings α r :=
      mul_nonneg (inv i) ((menu (pick i)).brings_nonneg hα r)
    rw [swap]
    beta_reduce
    by_cases h : t < r
    · rw [ite_eq_left h]
      calc 1 / α r = 1 / α (⟨r, h⟩ : Later t) * (menu (pick ⟨r, h⟩)).brings α r := by
            simp [hpick, Look.brings_draw]
        _ ≤ _ := Finset.single_le_sum (f := fun i : Later t =>
              1 / α i * (menu (pick i)).brings α r) (fun i _ => terms i) (Finset.mem_univ _)
    · rw [ite_eq_right h]
      exact Finset.sum_nonneg fun i _ => terms i
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top mix.leastPrice_le

/-- **Enough.** -/
theorem looksEnough : LooksEnough.{u, v, w} := by
  intro ι _ T menu c hc t draws α hα
  choose pick hpick using fun r : Later t => draws r.1 r.2
  have hα' (r : Fin T) : α r ∈ Icc (0 : ℝ) 1 := ⟨(hα r).1.le, (hα r).2⟩
  obtain ⟨n, mix, cheapest⟩ :=
    exists_isMix_eq_leastPrice (leastPrice_ne_top_of_draws c hpick hα')
  let l : ℝ := ∑ w, ((menu w).size : ℝ)
  have size (w : ι) : ((menu w).size : ℝ) ≤ l :=
    Finset.single_le_sum (f := fun w => ((menu w).size : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_univ w)
  let q : ℝ := ∑ w, n w + Fintype.card ι
  refine ⟨∑ w, c w + ∑ r : Later t, c (pick r) / α r * (q * l ^ 2 / 2 + 1 / 2),
    fun N hN V _ _ g hg s a => ?_⟩
  obtain ⟨plan, hplan⟩ := exists_plan fun w => ⌈N * n w⌉₊
  refine ⟨collectCopies plan pick g s a N, fun {K} pos {U} _ {μ} _ {f} sampler => ⟨?_, ?_⟩⟩
  · intro ε δ hε hδ enough
    exact one_sub_le_real_collectCopies sampler pos hpick hg hN hε hδ.1 enough
  · intro row
    have take : (fun r : Fin T => taken K s r) = α := funext fun r => by rw [taken_fin, row]
    have take' (r : Fin T) : taken K s r = α r := congrFun take r
    have n1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    have n0 : (0 : ℝ) < N := by linarith
    have enough (r : Later t) : (N : ℝ) ≤ (plan.map fun w =>
        taken K s r * (menu w).brings (fun r => taken K s r) r).sum := by
      rw [hplan, take, take']
      have need := mix.2 r
      beta_reduce at need
      rw [ite_eq_left r.2, div_le_iff₀ (hα r).1] at need
      calc (N : ℝ) ≤ N * ((∑ w, n w * (menu w).brings α r) * α r) := by nlinarith
        _ = ∑ w, N * n w * (α r * (menu w).brings α r) := by
            rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun w _ => by ring
        _ ≤ _ := Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (Nat.le_ceil _)
            (mul_nonneg (hα r).1.le ((menu w).brings_nonneg hα' r))
    have price := lintegral_pays_collect_le (g := g) (a := a) (N := N) (plan := plan) sampler pos
      (fun w => (hc w).le) hpick hN size enough
    refine price.trans ?_
    have mixPrice : 0 ≤ ∑ w, c w * n w :=
      Finset.sum_nonneg fun w _ => mul_nonneg (hc w).le (mix.1 w)
    have up (w : ι) : (⌈N * n w⌉₊ : ℝ) ≤ N * n w + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg n0.le (mix.1 w))).le
    have cost : (plan.map c).sum ≤ N * ∑ w, c w * n w + ∑ w, c w := by
      rw [hplan, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w _ => ?_
      nlinarith [mul_le_mul_of_nonneg_right (up w) (hc w).le]
    have length : (plan.length : ℝ) ≤ N * q := by
      have h := hplan fun _ => 1
      simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one] at h
      rw [h]
      calc ∑ w, (⌈N * n w⌉₊ : ℝ) ≤ ∑ w, (N * n w + 1) := Finset.sum_le_sum fun w _ => up w
        _ = N * ∑ w, n w + Fintype.card ι := by
            simp [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ _ := by
            have : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
            simp only [q]
            nlinarith
    have root : 0 < √(N : ℝ) := Real.sqrt_pos.mpr n0
    have square : √(N : ℝ) * √N = N := Real.mul_self_sqrt n0.le
    have root1 : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.mpr n1
    have draws : (plan.length : ℝ) * l ^ 2 / (2 * √N) + √N / 2 ≤
        (q * l ^ 2 / 2 + 1 / 2) * √N := by
      have h : (plan.length : ℝ) * l ^ 2 / (2 * √N) ≤ q * l ^ 2 / 2 * √N := by
        rw [div_le_iff₀ (by positivity)]
        calc (plan.length : ℝ) * l ^ 2 ≤ N * q * l ^ 2 :=
              mul_le_mul_of_nonneg_right length (sq_nonneg _)
          _ = _ := by linear_combination (-(q * l ^ 2)) * square
      linarith
    rw [← cheapest, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) mixPrice)]
    · refine ENNReal.ofReal_le_ofReal ?_
      have all : ∑ r : Later t, c (pick r) / taken K s r *
          (plan.length * l ^ 2 / (2 * √N) + √N / 2) ≤
            (∑ r : Later t, c (pick r) / α r * (q * l ^ 2 / 2 + 1 / 2)) * √N := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun r _ => ?_
        rw [take', mul_assoc]
        exact mul_le_mul_of_nonneg_left draws (div_nonneg (hc _).le (hα r).1.le)
      have ceil : ∑ w, c w ≤ (∑ w, c w) * √N :=
        le_mul_of_one_le_right (Finset.sum_nonneg fun w _ => (hc w).le) root1
      rw [add_mul]
      linarith
    · refine mul_nonneg (add_nonneg (Finset.sum_nonneg fun w _ => (hc w).le)
        (Finset.sum_nonneg fun r _ => mul_nonneg (div_nonneg (hc _).le (hα r).1.le) ?_)) root.le
      have q0 : 0 ≤ q := add_nonneg (Finset.sum_nonneg fun w _ => mix.1 w) (Nat.cast_nonneg _)
      positivity

end WhichStep.Replay
