module

public import WhichStep.Replay.Looks
public import WhichStep.Replay.ReplayKernel

/-! # Methods that buy looks, and the price of copies of the lost noises

A method buys looks one by one and may pass over noises.

* `isRenewing_carryOut`: the rest of the supply is as good as new after every step of a method.
* `tellAtMost_carryOut`: what one step of a method tells at most about the law of the supply.
* `lintegral_iSup_fitCount`: the mean number of fitting noises that a method finds.
* `collectingPrice`, `collectingDraws`: what it costs to collect fitting noises.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory ProbabilityTheory Set
open Basic.Sampling (MeasurableFibres)
open Basic.Sequence (TokenKernel before)
open Basic.Feasibility
open Basic.Testing
open scoped ENNReal

universe u v w z

/-! ### A method that buys looks -/

section Methods

variable {V : Type u} {U : Type v} {T : ℕ} [Fintype V] [DecidableEq V] [MeasurableSpace U]
  {f : List V → U → V} {s : Fin T → V} {S : Type*} {P Q : S → Measure (Fin T → ℕ → U)}
  [∀ σ, IsProbabilityMeasure (P σ)] [∀ σ, IsProbabilityMeasure (Q σ)] {step : S → Fin T → S}
  {ι : Type w} {α : Fin T → ℝ}

local instance : MeasurableSpace (Table V T) := ⊤

local instance : MeasurableSpace (List (Table V T)) := ⊤

/-- What is known about the supply after one step of a method, which has shown the tables `l`. -/
def moveOn (step : S → Fin T → S) (σ : S) : ι ⊕ Fin T → List (Table V T) → S
  | .inl _, l => stepAll step σ l
  | .inr r, _ => step σ r

theorem measurable_carryOut (fib : ∀ h, MeasurableFibres (f h)) (menu : ι → Look T)
    (j : ι ⊕ Fin T) : Measurable (carryOut menu f s j) := by
  cases j with
  | inl w => exact measurable_read fib _
  | inr r => exact measurable_const.prodMk (measurable_useUp r)

/-- **The supply is as good as new after every step of a method**, that is, after a look and after a
noise that the method has passed over. -/
theorem isRenewing_carryOut (renew : IsRenewing P (tryNext f) fun σ r _ => step σ r)
    (fib : ∀ h, MeasurableFibres (f h)) (menu : ι → Look T) :
    IsRenewing P (carryOut menu f s) (moveOn step) where
  measurable := measurable_carryOut fib menu
  law σ j F hF := by
    cases j with
    | inl w => exact lintegral_read_eq renew fib (menu w) σ hF
    | inr r => exact renew.law σ r (fun _ ω' => F [] ω') fun _ => hF []

/-- **What one step of a method tells.** A look tells at most the sum of what its trials tell on
average. A noise that the method passes over tells nothing. -/
theorem tellAtMost_carryOut (hP : IsRenewing P (tryNext f) fun σ r _ => step σ r)
    (hQ : IsRenewing Q (tryNext f) fun σ r _ => step σ r)
    (fib : ∀ h, MeasurableFibres (f h)) (hα : ∀ r, α r ∈ Icc (0 : ℝ) 1)
    (fit : ∀ σ r, P σ {ω | f (before [] s r) (ω r 0) = s r} = ENNReal.ofReal (α r))
    {D : Fin T → ℝ≥0∞} (tell : TellAtMost P Q (tryNext f) D) (menu : ι → Look T) :
    TellAtMost P Q (carryOut menu f s)
      (Sum.elim (fun w => ∑ r, D r * ENNReal.ofReal ((menu w).brings α r)) fun _ => 0) := by
  rintro σ (w | r) Z one ⟨C, hC, bound⟩
  · exact lintegral_elog_read_le hP hQ fib hα fit tell hC (menu w) one bound σ
  · simp [carryOut]

omit [Fintype V] in
/-- The number of fitting tables of step `r`, as a sum over the tables. -/
theorem natCast_fitCount (r : Fin T) (l : List (Table V T)) :
    (fitCount s r l : ℝ≥0∞) =
      (l.map fun τ => if τ.1 = r ∧ τ.2 (recorded s τ.1) = s τ.1 then 1 else 0).sum := by
  induction l with
  | nil => simp [fitCount]
  | cons τ l ih =>
    rw [List.map_cons, List.sum_cons, ← ih, fitCount, fitCount, List.countP_cons]
    by_cases h : τ.1 = r ∧ τ.2 (recorded s τ.1) = s τ.1 <;> simp [h, add_comm]

omit [Fintype V] in
/-- The number of fitting tables of step `r` in all that a method has seen. -/
theorem natCast_fitCount_flatMap (r : Fin T) (l : List ((ι ⊕ Fin T) × List (Table V T))) :
    (fitCount s r (l.flatMap Prod.snd) : ℝ≥0∞) = total (fun _ a => (fitCount s r a : ℝ≥0∞)) l := by
  induction l with
  | nil => simp [fitCount]
  | cons p l ih =>
    rw [total_cons, ← ih, List.flatMap_cons, fitCount, List.countP_append]
    push_cast
    rfl

/-- The mean number of fitting noises of step `r` that a look finds. -/
theorem lintegral_fitCount_read (renew : IsRenewing P (tryNext f) fun σ r _ => step σ r)
    (fib : ∀ h, MeasurableFibres (f h)) (hα : ∀ r, α r ∈ Icc (0 : ℝ) 1)
    (fit : ∀ σ r, P σ {ω | f (before [] s r) (ω r 0) = s r} = ENNReal.ofReal (α r))
    (w : Look T) (r : Fin T) (σ : S) :
    ∫⁻ ω, (fitCount s r (w.read f s ω).1 : ℝ≥0∞) ∂P σ =
      ENNReal.ofReal (α r) * ENNReal.ofReal (w.brings α r) := by
  simp only [natCast_fitCount]
  rw [lintegral_sum_read renew fib hα fit (m := fun i => if i = r then ENNReal.ofReal (α r) else 0)]
  · simp
  · intro σ i
    by_cases h : i = r
    · subst h
      rw [ite_eq_left rfl, ← fit σ i, ← lintegral_indicator_one (measurableSet_fits fib i)]
      refine lintegral_congr fun ω => ?_
      simp only [tableOf, recorded, true_and, indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    · simp [tableOf, h]

variable [Fintype ι]

/-- **The mean number of fitting noises that a method finds.** -/
theorem lintegral_iSup_fitCount (renew : IsRenewing P (tryNext f) fun σ r _ => step σ r)
    (fib : ∀ h, MeasurableFibres (f h)) (hα : ∀ r, α r ∈ Icc (0 : ℝ) 1)
    (fit : ∀ σ r, P σ {ω | f (before [] s r) (ω r 0) = s r} = ENNReal.ofReal (α r))
    (menu : ι → Look T) (M : LookMethod V T ι) (r : Fin T) (σ : S) :
    ∫⁻ ω, ⨆ n, (fitCount s r ((seen (carryOut menu f s) M [] ω n).flatMap Prod.snd) : ℝ≥0∞) ∂P σ =
      ENNReal.ofReal (α r) * ∑ w, (∫⁻ ω, asked (carryOut menu f s) M (.inl w) ω ∂P σ) *
        ENNReal.ofReal ((menu w).brings α r) := by
  simp only [natCast_fitCount_flatMap]
  have mean := meanOfTotal (isRenewing_carryOut (s := s) renew fib menu)
    (φ := fun _ a => (fitCount s r a : ℝ≥0∞))
    (m := Sum.elim (fun w => ENNReal.ofReal (α r) * ENNReal.ofReal ((menu w).brings α r))
      fun _ => 0)
    (by
      rintro σ (w | i)
      · exact lintegral_fitCount_read renew fib hα fit (menu w) r σ
      · simp [carryOut, fitCount]) σ M
  refine mean.trans ?_
  rw [Fintype.sum_sum_type, Finset.mul_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr rfl fun w _ => by ring

end Methods

/-! ### The plain supply -/

section Plain

variable {V : Type u} {U : Type v} {T : ℕ} [Fintype V] [DecidableEq V] {K : TokenKernel V}
  [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ] {f : List V → U → V} {s : Fin T → V}
  {ι : Type w} [Fintype ι] {menu : ι → Look T} {c : ι → ℝ}

omit [Fintype V] [DecidableEq V] in
theorem taken_fin (K : TokenKernel V) (s : Fin T → V) (r : Fin T) :
    taken K s r = K (before [] s r) (s r) := by
  rw [taken, dite_eq_left r.2]

omit [Fintype V] [DecidableEq V] in
/-- A fresh noise of step `r` fits with the probability that step `r` gave to its token. -/
theorem supply_fits (sampler : IsSampler K T μ f) (r : Fin T) :
    supply μ T {ω | f (before [] s r) (ω r 0) = s r} = ENNReal.ofReal (taken K s r) := by
  rw [taken_fin, ← sampler.law (before [] s r) (by rw [length_before_nil]; exact r.2) (s r),
    ofReal_measureReal]
  exact (measurePreserving_next μ r).measure_preimage (sampler.fibres _ _).nullMeasurableSet

omit [Fintype V] [DecidableEq V] in
theorem taken_mem_Icc (sampler : IsSampler K T μ f) (r : Fin T) : taken K s r ∈ Icc (0 : ℝ) 1 := by
  rw [taken_fin, ← sampler.law (before [] s r) (by rw [length_before_nil]; exact r.2) (s r)]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- **The price of `N` copies, for a method without coins.** -/
theorem mul_leastPrice_le_lintegral_pays (sampler : IsSampler K T μ f)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (hc : ∀ w, 0 < c w) (S : Finset (Fin T)) (N : ℕ)
    {M : LookMethod V T ι} (enough : ∀ᵐ ω ∂supply μ T, ∃ n, ∀ r ∈ S,
      N ≤ fitCount s r ((seen (carryOut menu f s) M [] ω n).flatMap Prod.snd)) :
    N * leastPrice c (fun w => (menu w).brings fun r => taken K s r)
        (fun r => if r ∈ S then 1 / taken K s r else 0) ≤
      ∫⁻ ω, pays menu c f s M ω ∂supply μ T := by
  let _ : MeasurableSpace (Table V T) := ⊤
  let _ : MeasurableSpace (List (Table V T)) := ⊤
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have fib := sampler.fibres
  have hα := taken_mem_Icc (s := s) sampler
  have renew := isRenewing_tryNext (T := T) fib (mix := fun (_ : Unit) (z : U) => z)
    (fun _ => measurable_id) μ
  have fit (σ : Fin T → ℕ → Unit) (r : Fin T) :
      mixedSupply (fun _ z => z) μ σ {ω | f (before [] s r) (ω r 0) = s r} =
        ENNReal.ofReal (taken K s r) := by
    rw [mixedSupply_unit]
    exact supply_fits sampler r
  have count (r : Fin T) (hr : r ∈ S) : (N : ℝ≥0∞) ≤ ENNReal.ofReal (taken K s r) *
      ∑ w, (∫⁻ ω, asked (carryOut menu f s) M (.inl w) ω ∂supply μ T) *
        ENNReal.ofReal ((menu w).brings (fun r => taken K s r) r) := by
    have h := lintegral_iSup_fitCount renew fib hα fit menu M r fun _ _ => ()
    rw [mixedSupply_unit] at h
    rw [← h]
    calc (N : ℝ≥0∞) = ∫⁻ _, N ∂supply μ T := by simp
      _ ≤ _ := lintegral_mono_ae (enough.mono fun ω ⟨n, hn⟩ =>
        (Nat.cast_le.mpr (hn r hr)).trans (le_iSup (fun n => (fitCount s r
          ((seen (carryOut menu f s) M [] ω n).flatMap Prod.snd) : ℝ≥0∞)) n))
  have total : ∫⁻ ω, pays menu c f s M ω ∂supply μ T =
      ∑ w, ENNReal.ofReal (c w) * ∫⁻ ω, asked (carryOut menu f s) M (.inl w) ω ∂supply μ T := by
    have hr := measurable_carryOut (s := s) fib menu
    simp only [pays]
    rw [lintegral_finsetSum _ fun w _ => (measurable_asked_of_fixed hr _).const_mul _]
    exact Finset.sum_congr rfl fun w _ => lintegral_const_mul _ (measurable_asked_of_fixed hr _)
  have scale := leastPrice_mul (c := c) (e := fun w => (menu w).brings fun r => taken K s r)
    (ρ := fun r => if r ∈ S then 1 / taken K s r else 0) (a := N) (Nat.cast_pos.mpr hN)
  rw [ENNReal.ofReal_natCast] at scale
  rw [← scale, total]
  refine leastPrice_le_sum hc (fun w r => (menu w).brings_nonneg hα r) fun r => ?_
  by_cases hr : r ∈ S
  · have hpos : 0 < taken K s r := by
      rw [taken_fin]
      exact pos r
    rw [ite_eq_left hr, mul_one_div, ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast]
    exact ENNReal.div_le_of_le_mul' (count r hr)
  · simp [hr]

theorem collectingPrice : CollectingPrice.{u, v, w, z} := by
  intro V _ _ K T s pos U _ μ _ f sampler ι _ menu c hc S N C _ κ _ M enough
  calc _ = ∫⁻ _, N * leastPrice c (fun w => (menu w).brings fun r => taken K s r)
          (fun r => if r ∈ S then 1 / taken K s r else 0) ∂κ := by simp
    _ ≤ _ := lintegral_mono_ae (enough.mono fun x hx =>
        mul_leastPrice_le_lintegral_pays sampler pos hc S N hx)

theorem collectingDraws : CollectingDraws.{u, v} := by
  intro V _ _ K T s pos U _ μ _ f sampler S M enough
  have price := mul_leastPrice_le_lintegral_pays (menu := Look.draw) (c := fun _ => 1) sampler pos
    (fun _ => one_pos) S 1 enough
  have values : IsValues (fun _ : Fin T => (1 : ℝ))
      (fun w => (Look.draw w).brings fun r => taken K s r) fun _ => 1 :=
    ⟨fun _ => zero_le_one, fun w => by simp [Look.brings_draw]⟩
  calc _ = ENNReal.ofReal (∑ r, 1 * if r ∈ S then 1 / taken K s r else 0) := by
        simp [Finset.sum_ite_mem]
    _ ≤ leastPrice (fun _ => 1) (fun w => (Look.draw w).brings fun r => taken K s r)
          (fun r => if r ∈ S then 1 / taken K s r else 0) := values.ofReal_worth_le
    _ ≤ ∫⁻ ω, pays Look.draw (fun _ => 1) f s M ω ∂supply μ T := by simpa using price
    _ = _ := by simp [pays]

end Plain

end WhichStep.Replay
