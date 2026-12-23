module

public import WhichStep.Replay.BacktrackingSearch
public import WhichStep.Replay.LooksEnough

/-! # Sweeps and single draws

A sweep after step `t` and a draw at every later step are for sale. The linear program then has a
simple solution, and the exact price of a batch can be written down.

* `leastPrice_sweepMenu`: buy `u` sweeps and fill up with draws. Here `u` is the least number for
  which one draw at every step with a need above `u` costs together at most as much as one sweep.
* `meanShortfall`: how many of `N` fitting noises are missing on average after `n` trials.
* `lintegral_pays_sweeps_eq`: the exact mean price of a method that buys `n` sweeps at once and then
  draws at every step until `N` noises have fitted.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory ProbabilityTheory Set
open Basic.Probability (binomialMass binomialMass_eq binomialMass_nonneg sum_binomialMass)
open Basic.Sequence (TokenKernel before)
open Basic.Feasibility
open scoped ENNReal

universe u v w

section Menu

variable {T : ℕ} {t : Fin T}

/-- The menu: `none` is a sweep after step `t`, and `some r` is a draw at the later step `r`. -/
def sweepMenu (t : Fin T) : Option (Later t) → Look T
  | none => Look.sweep t
  | some r => Look.draw r

/-- The steps up to `t` need no noises, so they can be left out of the linear program. -/
theorem leastPrice_later {ι : Type w} [Fintype ι] (c : ι → ℝ) {e : ι → Fin T → ℝ}
    (he : ∀ w r, 0 ≤ e w r) (ρ : Fin T → ℝ) :
    leastPrice c e (fun r => if t < r then ρ r else 0) =
      leastPrice c (fun w (r : Later t) => e w r) fun r => ρ r := by
  unfold leastPrice
  refine iInf_congr fun n => iInf_congr_Prop
    ⟨fun mix => ⟨mix.1, fun r => ?_⟩, fun mix => ⟨mix.1, fun r => ?_⟩⟩ fun _ => rfl
  · have h := mix.2 r
    beta_reduce at h
    rwa [ite_eq_left r.2] at h
  · beta_reduce
    split_ifs with h
    · exact mix.2 ⟨r, h⟩
    · exact Finset.sum_nonneg fun w _ => mul_nonneg (mix.1 w) (he w r)

/-- **The rule for sweeps and draws.** Let every later step `r` need `ρ r` noises on average. Let
`u ≥ 0` be the least number for which one draw at every step with a need above `u` costs together at
most as much as one sweep. Then `u` sweeps, filled up with draws, are the cheapest mix. -/
theorem leastPrice_sweepMenu {α : Fin T → ℝ} (hα : ∀ r, α r ∈ Icc (0 : ℝ) 1) {c₀ : ℝ}
    {c : Later t → ℝ} (hc : ∀ r, 0 < c r) {ρ : Fin T → ℝ} {u : ℝ}
    (hu : IsLeast {u | 0 ≤ u ∧ ∑ r : Later t with u < ρ r.1, c r ≤ c₀} u) :
    leastPrice (fun w : Option (Later t) => w.elim c₀ c) (fun w => (sweepMenu t w).brings α)
        (fun r => if t < r then ρ r else 0) =
      ENNReal.ofReal (filledPrice c₀ c (fun r : Later t => ρ r) u) := by
  rw [leastPrice_later _ fun w r => (sweepMenu t w).brings_nonneg hα r,
    ← leastPrice_sweep_and_draws hc hu]
  congr 1
  funext w r
  cases w with
  | none =>
    change (Look.sweep t).brings α r = 1
    rw [Look.brings_sweep, ite_eq_left r.2]
  | some i =>
    change (Look.draw i.1).brings α r = if i = r then 1 else 0
    rw [Look.brings_draw]
    simp only [Subtype.val_inj, eq_comm]

end Menu

/-! ### How many noises are missing after `n` trials -/

section Shortfall

/-- The mean number of fitting noises that are missing for `N`, if each of `n` noises fits with
probability `p`: the mean of `N - B`, or zero if `B` is larger, for a binomial number `B`. -/
noncomputable def meanShortfall (n N : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), binomialMass n k p * ((N - k : ℕ) : ℝ)

theorem meanShortfall_zero (N : ℕ) (p : ℝ) : meanShortfall 0 N p = N := by
  simp [meanShortfall, binomialMass_eq]

theorem meanShortfall_succ (n N : ℕ) (p : ℝ) :
    meanShortfall (n + 1) N p =
      p * meanShortfall n (N - 1) p + (1 - p) * meanShortfall n N p := by
  rw [meanShortfall, sum_binomialMass_succ_mul (fun k => ((N - k : ℕ) : ℝ)) n p, add_comm]
  simp only [meanShortfall, Nat.sub_sub, Nat.add_comm 1]

variable {p : ℝ}

theorem meanShortfall_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) (n N : ℕ) : 0 ≤ meanShortfall n N p :=
  Finset.sum_nonneg fun k _ => mul_nonneg (binomialMass_nonneg h0 h1 n k) (Nat.cast_nonneg _)

theorem meanShortfall_le (h0 : 0 ≤ p) (h1 : p ≤ 1) (n N : ℕ) : meanShortfall n N p ≤ N := by
  calc meanShortfall n N p ≤ ∑ k ∈ Finset.range (n + 1), binomialMass n k p * N :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (Nat.sub_le N k)) (binomialMass_nonneg h0 h1 n k)
    _ = N := by rw [← Finset.sum_mul, sum_binomialMass, one_mul]

end Shortfall

/-! ### The exact price of sweeps and then draws -/

section Price

variable {V : Type u} {U : Type v} {T : ℕ} [DecidableEq V] {f : List V → U → V} {s : Fin T → V}

/-- At most as many noises of a step fit as the list has trials of this step. -/
theorem fitCount_each_le (l : List (Fin T)) (r : Fin T) (ω : Fin T → ℕ → U) :
    fitCount s r ((Look.each l).read f s ω).1 ≤ l.count r := by
  induction l generalizing ω with
  | nil => simp [Look.each, Look.read, fitCount]
  | cons i l ih =>
    have h := ih (useUp i ω)
    simp only [fitCount] at h ⊢
    simp only [Look.each, Look.read, List.countP_cons, List.count_cons]
    by_cases e : i = r
    · simp only [e, beq_self_eq_true, ite_true] at h ⊢
      split_ifs <;> omega
    · have miss : ¬ ((tableOf f i (ω i 0)).1 = r ∧ (tableOf f i (ω i 0)).2
          (recorded s (tableOf f i (ω i 0)).1) = s (tableOf f i (ω i 0)).1) := fun h => e h.1
      simp only [miss, decide_false, beq_eq_false_iff_ne.mpr e, Bool.false_eq_true, ite_false]
      omega

theorem fitCount_sweep_le_one (t r : Fin T) (ω : Fin T → ℕ → U) :
    fitCount s r ((Look.sweep t).read f s ω).1 ≤ 1 :=
  (fitCount_each_le _ r ω).trans
    (List.nodup_iff_count_le_one.mp ((List.nodup_finRange T).filter _) r)

variable [Fintype V] [MeasurableSpace U] {K : TokenKernel V} {μ : Measure U}
  [IsProbabilityMeasure μ] {t : Fin T} {g : List V → ℝ} {a : V}

/-- The mean of a number that depends on how many noises of a later step fit in one sweep. -/
theorem integral_fitCount_sweep (sampler : IsSampler K T μ f) {r : Fin T} (hr : t < r) (φ : ℕ → ℝ) :
    ∫ ω, φ (fitCount s r ((Look.sweep t).read f s ω).1) ∂supply μ T =
      taken K s r * φ 1 + (1 - taken K s r) * φ 0 := by
  have linear (ω : Fin T → ℕ → U) : φ (fitCount s r ((Look.sweep t).read f s ω).1) =
      φ 0 + (φ 1 - φ 0) * fitCount s r ((Look.sweep t).read f s ω).1 := by
    have h := fitCount_sweep_le_one (f := f) (s := s) t r ω
    interval_cases fitCount s r ((Look.sweep t).read f s ω).1 <;> simp
  simp only [linear]
  rw [integral_add (integrable_const _) ((integrable_read sampler.fibres (Look.sweep t) fun l =>
      (fitCount s r l : ℝ)).const_mul _), integral_const, integral_const_mul,
    integral_fitCount_read sampler, Look.brings_sweep, ite_eq_left hr]
  simp
  ring

/-- **The exact price of `n` sweeps and then draws.** The method buys `n` sweeps at once. Then it
draws at every later step until `N` noises have fitted there. On average it pays `n` sweeps and, for
every later step `r`, `1 / α r` draws for every noise that is still missing after the sweeps. -/
theorem lintegral_pays_sweeps_eq (sampler : IsSampler K T μ f)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) {c₀ : ℝ} {c : Later t → ℝ} (h₀ : 0 ≤ c₀)
    (hc : ∀ r, 0 ≤ c r) (n N : ℕ) :
    ∫⁻ ω, pays (sweepMenu t) (fun w => w.elim c₀ c) f s
        (collectCopies (List.replicate n none) some g s a N) ω ∂supply μ T =
      ENNReal.ofReal (n * c₀ +
        ∑ r : Later t, c r / taken K s r * meanShortfall n N (taken K s r)) := by
  have hα := taken_mem_Icc (s := s) sampler
  have prices (w : Option (Later t)) : 0 ≤ w.elim c₀ c := by
    cases w with
    | none => exact h₀
    | some r => exact hc r
  have key := lintegral_pays_collect_eq (menu := sweepMenu t) (c := fun w => w.elim c₀ c)
    (g := g) (a := a) (N := N) (plan := List.replicate n none) (pick := some)
    (need := fun past r =>
      meanShortfall (n - past.length) (N - fitCount s r (shown past)) (taken K s r))
    sampler pos prices (fun _ => rfl) (fun _ r => meanShortfall_nonneg (hα r).1 (hα r).2 _ _)
    (l := N) (fun _ r => (meanShortfall_le (hα r).1 (hα r).2 _ _).trans
      (Nat.cast_le.mpr (Nat.sub_le _ _)))
    (fun past long r => by
      rw [List.length_replicate] at long
      rw [Nat.sub_eq_zero_of_le long, meanShortfall_zero])
    (fun past w hw r => by
      obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hw
      rw [List.length_replicate] at hlt
      rw [List.getElem_replicate] at hget
      subst hget
      obtain ⟨m, hm⟩ : ∃ m, n - past.length = m + 1 := ⟨n - past.length - 1, by omega⟩
      have left (l : List (Table V T)) :
          n - (((.inl none, l) : (Option (Later t) ⊕ Fin T) × List (Table V T)) :: past).length =
            m := by
        rw [List.length_cons]
        omega
      simp only [left, shown_cons, fitCount_append, hm, meanShortfall_succ, ← Nat.sub_sub]
      exact integral_fitCount_sweep sampler r.2 fun k =>
        meanShortfall m (N - fitCount s r (shown past) - k) (taken K s r))
  rw [key]
  congr 2
  simp [List.map_replicate, List.sum_replicate]

end Price

end WhichStep.Replay
