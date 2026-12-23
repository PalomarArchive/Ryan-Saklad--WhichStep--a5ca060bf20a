module

public import WhichStep.Parents.ParentSignals

/-! # The waiting time to discover the parents

A disagreement certifies one more input. The binomial lower tail is the failure probability
for independent attempts with the least allowed success probability. Its one-step recurrence
also bounds the adaptive procedure because having more certificates can only help.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset Basic.Probability

universe u v w

private theorem pascal (t k : ℕ) (p : ℝ) :
    binomialMass (t + 1) (k + 1) p =
      p * binomialMass t k p + (1 - p) * binomialMass t (k + 1) p := by
  by_cases lt : k < t
  · simp only [binomialMass_eq, Nat.choose_succ_succ, Nat.cast_add,
      Nat.succ_sub_succ_eq_sub, show t - k = t - (k + 1) + 1 by omega, pow_succ]
    ring
  · rcases lt_or_eq_of_le (Nat.le_of_not_lt lt) with gt | rfl
    · rw [binomialMass_of_lt (by omega), binomialMass_of_lt gt, binomialMass_of_lt (by omega)]
      ring
    · simp [binomialMass_eq, pow_succ, mul_comm]

/-- An additional independent trial removes exactly the mass at the boundary times its
success probability from the probability of fewer than `k+1` successes. -/
theorem binomial_shortfall_succ (t k : ℕ) (p : ℝ) :
    ∑ j ∈ range (k + 1), binomialMass (t + 1) j p =
      (∑ j ∈ range (k + 1), binomialMass t j p) - p * binomialMass t k p := by
  induction k with
  | zero =>
    simp [binomialMass_eq, pow_succ]
    ring
  | succ k ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun j => binomialMass t j p) (k + 1),
      pascal]
    ring

private theorem weighted_le {A : Type*} [Fintype A] {q : A → ℝ} {u v : ℝ}
    {f : A → ℝ} (law : IsProbVec q) (g : A → ℝ)
    (bound : ∀ a, 0 < q a → f a ≤ u - g a * v) :
    (∑ a, q a * f a) ≤ u - (∑ a, q a * g a) * v := by
  calc
    _ ≤ ∑ a, q a * (u - g a * v) := by
      apply sum_le_sum
      intro a _
      rcases (law.1 a).eq_or_lt with zero | pos
      · simp [← zero]
      · exact mul_le_mul_of_nonneg_left (bound a pos) pos.le
    _ = _ := by
      simp_rw [mul_sub, ← mul_assoc, sum_sub_distrib, ← sum_mul, law.2, one_mul]

variable {I : Type u} {Y : Type v} {U : Type w} [Fintype I] [DecidableEq I] [DecidableEq Y]
  [Fintype U] {F : U → (I → Bool) → Y} {w : U → ℝ} {S R : Finset I}
  {γ : ℝ} {r b : ℕ}

private theorem trial_le (law : IsProbVec w) (b t : ℕ) {H D : ℝ}
    (next : ∀ u, 0 < w u → ∀ x y,
      miss (pairedPolicy b) F w S t (advance (pairedPolicy b) F R (u, x, y)) ≤
        H - (if F u y ≠ F u (R.piecewise y x) then 1 else 0) * D) :
    miss (pairedPolicy b) F w S (t+1) R ≤ H - discoveryMass F w R * D := by
  rw [miss, discoveryMass]
  apply weighted_le law
  intro u pos
  apply weighted_le isProbVec_uniformVec
  intro x _
  have hy := weighted_le (u := H) (v := D)
    (isProbVec_uniformVec (α := I → Bool))
    (fun y => if F u y ≠ F u (R.piecewise y x) then 1 else 0)
    (fun y _ => next u pos x y)
  simpa only [hitMass, mul_ite, mul_one, mul_zero] using hy

/-- Once exactly the true support has been certified there is no further risk. -/
theorem miss_full (bits : Fintype.card I ≤ 2 ^ b) (law : IsProbVec w)
    (signal : ParentSignal F w S γ) (t : ℕ) :
    miss (pairedPolicy b) F w S t S = 0 := by
  induction t with
  | zero => simp [miss]
  | succ t ih =>
    rw [miss]
    apply sum_eq_zero
    intro u _
    rcases (law.1 u).eq_or_lt with zero | pos
    · simp [← zero]
    have same (x y : I → Bool) : advance (pairedPolicy b) F S (u, x, y) = S := by
      have h := pairedPolicy_cost bits (signal.1 u pos) Subset.rfl x y
      exact Subset.antisymm h.2.1 h.1
    simp [same, ih]

/-- The adaptive search from any sound set is bounded by the binomial lower tail at the
number still missing. Only positive-mass units enter the proof. -/
theorem miss_le_binomial (bits : Fintype.card I ≤ 2 ^ b) (law : IsProbVec w)
    (signal : ParentSignal F w S γ) (pos : 0 < γ) (le : γ ≤ 1) (size : #S ≤ r)
    (t : ℕ) (known : R ⊆ S) :
    miss (pairedPolicy b) F w S t R ≤
      ∑ j ∈ range (#S - #R), binomialMass t j (γ / 2 ^ r) := by
  let p := γ / 2 ^ r
  have p0 : 0 ≤ p := by unfold p; positivity
  have p1 : p ≤ 1 := (div_le_one (by positivity)).mpr
    (le.trans (one_le_pow₀ (by norm_num)))
  induction t generalizing R with
  | zero =>
    by_cases eq : R = S
    · simp [miss, eq]
    have lt := card_lt_card (show R ⊂ S from ⟨known, fun sub => eq (Subset.antisymm known sub)⟩)
    rw [miss, ite_eq_right eq]
    have hzero : binomialMass 0 0 p = 1 := by simp [binomialMass_eq]
    exact hzero.ge.trans (single_le_sum (f := fun j => binomialMass 0 j p)
      (fun j _ => binomialMass_nonneg p0 p1 _ j) (mem_range.mpr (by omega)))
  | succ t ih =>
    by_cases eq : R = S
    · subst R
      simp [miss_full bits law signal]
    have more : ¬ S ⊆ R := fun sub => eq (Subset.antisymm known sub)
    obtain ⟨i, parent, fresh⟩ := not_subset.mp more
    have lt := card_lt_card (show R ⊂ S from ⟨known, more⟩)
    obtain ⟨k, hk⟩ : ∃ k, #S - #R = k + 1 := ⟨#S - #R - 1, by omega⟩
    have mass : p ≤ discoveryMass F w R := by
      refine le_trans ?_ (le_discoveryMass law signal known parent fresh)
      exact div_le_div_of_nonneg_left pos.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) size)
    rw [hk, binomial_shortfall_succ]
    refine le_trans ?_ (sub_le_sub_left
      (mul_le_mul_of_nonneg_right mass (binomialMass_nonneg p0 p1 t k)) _)
    apply trial_le law
    intro u hu x y
    dsimp only [advance]
    by_cases h : F u y = F u (R.piecewise y x)
    · rw [(pairedPolicy_same b R x y (F u) h).1, ite_eq_right (not_not.mpr h),
        zero_mul, sub_zero, ← hk]
      exact ih known
    · obtain ⟨⟨j, hj, pivot, out⟩, _⟩ := pairedPolicy_diff bits R x y (F u) h
      have enough := (dependsOn_iff_pivotal (F u) S).mp (signal.1 u hu) j pivot
      have step := ih (insert_subset enough known)
      rw [card_insert_of_notMem hj, show #S - (#R + 1) = k by omega] at step
      rw [out, ite_eq_left h, one_mul, sum_range_succ, add_sub_cancel_right]
      exact step

/-- **Recovery by paired trials.** The same policy works for every unit law, common
support and response table satisfying the assumptions, with a pathwise read bound. -/
theorem pairedDiscovery : PairedDiscovery.{u, v, w} := by
  intro I _ _ Y _ b bits
  refine ⟨pairedPolicy b, ?_⟩
  intro U _ F w S r γ law signal pos le size
  constructor
  · rintro R known ⟨u, x, y⟩ hu
    exact pairedPolicy_cost bits (signal.1 _ hu) known x y
  · intro t
    have h := miss_le_binomial bits law signal pos le size t (empty_subset S)
    rw [card_empty, Nat.sub_zero] at h
    have p1 : γ / 2 ^ r ≤ 1 := (div_le_one (by positivity)).mpr
      (le.trans (one_le_pow₀ (by norm_num)))
    exact h.trans (sum_le_sum_of_subset_of_nonneg (range_mono size)
      (fun j _ _ => binomialMass_nonneg (by positivity) p1 _ _))

end WhichStep.Parents
