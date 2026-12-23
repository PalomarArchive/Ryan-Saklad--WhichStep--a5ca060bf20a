module

public import WhichStep.Parents.HiddenPatternStatement
public import WhichStep.Parents.ParentDisagreement
public import WhichStep.Parents.ParentStages
public import WhichStep.Parents.ParentWaitingLaw

/-! # The waiting time of the basic search

The basic search makes attempts on fresh units. An attempt compares two random settings that agree
on the known parents, and a disagreement leads to one new parent. With `k` parents missing it
succeeds with probability at least `stageChance r γ k = 2 p (1 - 2^(-k))` for `p = γ / 2^r`.

* `stageWaiting`: the probability of missing a parent after `n` attempts is at most the probability
  that `r` independent geometric waiting times with these success probabilities add up to more than
  `n`. This is at most the binomial tail of `miss_le_binomial` (`waitingTail_le_binomial`).
* `waitingCost`: the search that stops at `r` parents is one procedure with at most `2n + rb` reads.
* `isGreatest_miss`: the bound is exact. A unit that is active with probability `γ` and then singles
  out one pattern on `r` inputs attains it for every number of attempts.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset Basic.Probability Basic.Sequence

universe u v w

/-! ### The success probability of an attempt -/

/-- The success probability of one attempt with `k` parents missing: `2 p (1 - 2^(-k))` for
`p = γ / 2^r`. -/
noncomputable def stageChance (r : ℕ) (γ : ℝ) (k : ℕ) : ℝ := 2 * (γ / 2 ^ r) * (1 - 1 / 2 ^ k)

theorem stageChance_nonneg {γ : ℝ} (h0 : 0 ≤ γ) (r k : ℕ) : 0 ≤ stageChance r γ k := by
  have : (1 : ℝ) / 2 ^ k ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  exact mul_nonneg (by positivity) (sub_nonneg.mpr this)

/-- As long as a parent is missing an attempt succeeds with probability at least `γ / 2^r`. -/
theorem le_stageChance {γ : ℝ} (h0 : 0 ≤ γ) (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    γ / 2 ^ r ≤ stageChance r γ k := by
  have half : (1 : ℝ) / 2 ^ k ≤ 1 / 2 := by
    refine one_div_le_one_div_of_le two_pos ?_
    simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) hk
  have : 0 ≤ γ / 2 ^ r := by positivity
  unfold stageChance
  nlinarith

/-- An attempt succeeds with probability at most one half in the worst case. -/
theorem stageChance_le_half {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {r k : ℕ} (hk : k ≤ r) :
    stageChance r γ k ≤ 1 / 2 := by
  have p : (0 : ℝ) < 2 ^ r := by positivity
  have less : (1 : ℝ) / 2 ^ r ≤ 1 / 2 ^ k :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hk)
  have small : γ / 2 ^ r ≤ 1 / 2 ^ r := div_le_div_of_nonneg_right h1 p.le
  have pos : 0 ≤ γ / 2 ^ r := by positivity
  have top : (1 : ℝ) / 2 ^ k ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  unfold stageChance
  nlinarith [sq_nonneg ((1 : ℝ) / 2 ^ r - 1 / 2)]

theorem stageChance_le_one {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {r k : ℕ} (hk : k ≤ r) :
    stageChance r γ k ≤ 1 :=
  (stageChance_le_half h0 h1 hk).trans (by norm_num)

variable {I : Type u} {Y : Type v} {U : Type w} [Fintype I] [DecidableEq I] [DecidableEq Y]
  [Fintype U] {F : U → (I → Bool) → Y} {w : U → ℝ} {S R : Finset I}
  {γ : ℝ} {r b : ℕ}

/-- **Success probability.** With `k = |S| - |R| > 0` parents missing, an attempt sees a
disagreement with probability at least `stageChance r γ k`. -/
theorem stageChance_le_discoveryMass (law : IsProbVec w) (signal : ParentSignal F w S γ)
    (pos : 0 < γ) (size : #S ≤ r) (known : R ⊆ S) (more : R ≠ S) :
    stageChance r γ (#S - #R) ≤ discoveryMass F w R := by
  classical
  obtain ⟨i, parent, unknown⟩ := not_subset.mp fun sub => more (Subset.antisymm known sub)
  have hv := isProbVec_uniformVec (α := I → Bool)
  have top : (1 : ℝ) / 2 ^ (#S - #R) ≤ 1 :=
    (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  set a : ℝ := 2 / 2 ^ #S * (1 - 1 / 2 ^ (#S - #R)) with ha
  have a0 : 0 ≤ a := mul_nonneg (by positivity) (sub_nonneg.mpr top)
  have first : stageChance r γ (#S - #R) ≤ γ * a := by
    have : (1 : ℝ) / 2 ^ r ≤ 1 / 2 ^ #S :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) size)
    calc _ = γ * (2 * (1 / 2 ^ r) * (1 - 1 / 2 ^ (#S - #R))) := by unfold stageChance; ring
      _ ≤ γ * (2 * (1 / 2 ^ #S) * (1 - 1 / 2 ^ (#S - #R))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr top)) pos.le
        linarith
      _ = _ := by rw [ha]; ring
  refine first.trans (le_trans (mul_le_mul_of_nonneg_right (signal.2 i parent) a0) ?_)
  rw [sum_mul]
  refine sum_le_sum fun u _ => ?_
  have nonneg : 0 ≤ ∑ x, uniformVec (I → Bool) x * hitMass (F u) R x :=
    sum_nonneg fun x _ => mul_nonneg (hv.nonneg x) (hitMass_nonneg ..)
  rcases (law.nonneg u).eq_or_lt with zero | hu
  · simp [← zero]
  split_ifs with pivot
  · exact mul_le_mul_of_nonneg_left (le_mean_hitMass (signal.1 u hu) known pivot unknown) hu.le
  · rw [zero_mul]
    exact mul_nonneg hu.le nonneg

/-! ### The recursion over the attempts -/

/-- The expected value over one attempt of a quantity that is `A` after a disagreement and `B`
otherwise. -/
theorem sum_on_disagreement (law : IsProbVec w) (F : U → (I → Bool) → Y) (R : Finset I) (A B : ℝ) :
    ∑ u, w u * ∑ x, uniformVec (I → Bool) x * ∑ y, uniformVec (I → Bool) y *
      (if F u y ≠ F u (R.piecewise y x) then A else B) =
      B - discoveryMass F w R * (B - A) := by
  have hv := isProbVec_uniformVec (α := I → Bool)
  have inner (u : U) (x : I → Bool) : ∑ y, uniformVec (I → Bool) y *
      (if F u y ≠ F u (R.piecewise y x) then A else B) = B - hitMass (F u) R x * (B - A) := by
    calc _ = ∑ y, (uniformVec (I → Bool) y * B -
          (if F u y ≠ F u (R.piecewise y x) then uniformVec (I → Bool) y else 0) * (B - A)) := by
          refine sum_congr rfl fun y _ => ?_
          split_ifs <;> ring
      _ = _ := by rw [sum_sub_distrib, ← sum_mul, ← sum_mul, hv.sum_eq_one, one_mul, hitMass]
  have middle (u : U) : ∑ x, uniformVec (I → Bool) x * (B - hitMass (F u) R x * (B - A)) =
      B - (∑ x, uniformVec (I → Bool) x * hitMass (F u) R x) * (B - A) := by
    simp only [mul_sub (uniformVec (I → Bool) _), sum_sub_distrib, ← mul_assoc, ← sum_mul,
      hv.sum_eq_one, one_mul]
  simp only [inner, middle, mul_sub (w _), sum_sub_distrib, ← mul_assoc, ← sum_mul, law.sum_eq_one,
    one_mul, discoveryMass]

/-- One attempt, if the later risk is at most `A` after a disagreement and `B` otherwise. -/
private theorem miss_succ_le {P : Policy I Y} (law : IsProbVec w) {t : ℕ} {A B : ℝ}
    (next : ∀ u, 0 < w u → ∀ x y, miss P F w S t (advance P F R (u, x, y)) ≤
      if F u y ≠ F u (R.piecewise y x) then A else B) :
    miss P F w S (t + 1) R ≤ B - discoveryMass F w R * (B - A) := by
  have hv := isProbVec_uniformVec (α := I → Bool)
  rw [miss, ← sum_on_disagreement law]
  refine sum_le_sum fun u _ => ?_
  rcases (law.nonneg u).eq_or_lt with zero | hu
  · simp [← zero]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (next u hu x y) (hv.nonneg y))
    (hv.nonneg x)) hu.le

/-- One attempt, if the later risk is exactly `A` after a disagreement and `B` otherwise. -/
private theorem miss_succ_eq {P : Policy I Y} (law : IsProbVec w) {t : ℕ} {A B : ℝ}
    (next : ∀ u, 0 < w u → ∀ x y, miss P F w S t (advance P F R (u, x, y)) =
      if F u y ≠ F u (R.piecewise y x) then A else B) :
    miss P F w S (t + 1) R = B - discoveryMass F w R * (B - A) := by
  rw [miss, ← sum_on_disagreement law]
  refine sum_congr rfl fun u _ => ?_
  rcases (law.nonneg u).eq_or_lt with zero | hu
  · simp [← zero]
  exact congrArg _ (sum_congr rfl fun x _ => congrArg _
    (sum_congr rfl fun y _ => by rw [next u hu x y]))

/-- **The sharper bound from any known set.** After `n` attempts the probability of missing a parent
is at most the shortfall probability for the parents that are missing at the start. -/
theorem miss_le_shortfall (bits : Fintype.card I ≤ 2 ^ b) (law : IsProbVec w)
    (signal : ParentSignal F w S γ) (pos : 0 < γ) (le : γ ≤ 1) (size : #S ≤ r)
    (n : ℕ) (known : R ⊆ S) :
    miss (pairedPolicy b) F w S n R ≤ shortfall (stageChance r γ) n (#S - #R) := by
  have p0 (j : ℕ) (_ : 1 ≤ j) (_ : j ≤ r) := stageChance_nonneg pos.le r j
  have p1 (j : ℕ) (_ : 1 ≤ j) (h : j ≤ r) := stageChance_le_one pos.le le h
  induction n generalizing R with
  | zero =>
    by_cases eq : R = S
    · simp [miss, eq]
    · have lt := card_lt_card (known.ssubset_of_ne eq)
      obtain ⟨k, hk⟩ : ∃ k, #S - #R = k + 1 := ⟨#S - #R - 1, by omega⟩
      rw [miss, ite_eq_right eq, hk, shortfall_start]
  | succ n ih =>
    by_cases eq : R = S
    · subst R
      simp [miss_full bits law signal]
    have lt := card_lt_card (known.ssubset_of_ne eq)
    obtain ⟨k, hk⟩ : ∃ k, #S - #R = k + 1 := ⟨#S - #R - 1, by omega⟩
    have chance := stageChance_le_discoveryMass law signal pos size known eq
    have mono := shortfall_le_succ p0 p1 (k := k) (by omega) n
    rw [hk] at chance ⊢
    refine (miss_succ_le (A := shortfall (stageChance r γ) n k)
      (B := shortfall (stageChance r γ) n (k + 1)) law fun u hu x y => ?_).trans ?_
    · dsimp only [advance]
      by_cases h : F u y = F u (R.piecewise y x)
      · rw [(pairedPolicy_same b R x y (F u) h).1, ite_eq_right (not_not.mpr h), ← hk]
        exact ih known
      · obtain ⟨⟨j, hj, pivot, out⟩, _⟩ := pairedPolicy_diff bits R x y (F u) h
        have inside := (dependsOn_iff_pivotal (F u) S).mp (signal.1 u hu) j pivot
        have step := ih (insert_subset inside known)
        rw [card_insert_of_notMem hj, show #S - (#R + 1) = k by omega] at step
        rw [out, ite_eq_left h]
        exact step
    · rw [shortfall_step]
      nlinarith [mul_le_mul_of_nonneg_right chance (sub_nonneg.mpr mono)]

section Tail

omit [Fintype I] [DecidableEq I] [DecidableEq Y] [Fintype U] in
/-- The success probabilities are probabilities. -/
theorem exists_chance (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (r : ℕ) : ∃ chance : Fin r → unitInterval,
    ∀ k : Fin r, (chance k : ℝ) = 2 * (γ / 2 ^ r) * (1 - 1 / 2 ^ ((k : ℕ) + 1)) :=
  ⟨fun k => ⟨stageChance r γ (k + 1), stageChance_nonneg h0 r _, stageChance_le_one h0 h1 k.2⟩,
    fun _ => rfl⟩

variable {chance : Fin r → unitInterval}

/-- The waiting-time tail for these success probabilities is computed by the recursion. -/
theorem waitingTail_eq (pos : 0 < γ)
    (same : ∀ k : Fin r, (chance k : ℝ) = 2 * (γ / 2 ^ r) * (1 - 1 / 2 ^ ((k : ℕ) + 1))) (n : ℕ) :
    waitingTail chance n = shortfall (stageChance r γ) n r := by
  refine waitingRecursion (stageChance r γ) chance same (fun k => ?_) n
  rw [same k]
  exact lt_of_lt_of_le (by positivity) (le_stageChance pos.le r (k := (k : ℕ) + 1) (by omega))

/-- **The new bound is at least as sharp.** The waiting-time tail is at most the probability of
fewer than `r` successes in `n` independent attempts with success probability `γ / 2^r`. -/
theorem waitingTail_le_binomial (pos : 0 < γ) (le : γ ≤ 1)
    (same : ∀ k : Fin r, (chance k : ℝ) = 2 * (γ / 2 ^ r) * (1 - 1 / 2 ^ ((k : ℕ) + 1))) (n : ℕ) :
    waitingTail chance n ≤ ∑ j ∈ range r, binomialMass n j (γ / 2 ^ r) := by
  rw [waitingTail_eq pos same, ← shortfall_const]
  exact shortfall_anti (fun j _ _ => stageChance_nonneg pos.le r j)
    (fun j _ h => stageChance_le_one pos.le le h) (fun j h _ => le_stageChance pos.le r h)
    (fun _ _ _ => by positivity) le_rfl n

end Tail

/-- **The sharper waiting time.** -/
theorem stageWaiting : StageWaiting.{u, v, w} := by
  intro I _ _ Y _ b bits
  refine ⟨pairedPolicy b, ?_⟩
  intro U _ F w S r γ law signal pos le size chance same n
  rw [waitingTail_eq pos same]
  have h := miss_le_shortfall bits law signal pos le size n (empty_subset S)
  rw [card_empty, Nat.sub_zero] at h
  exact h.trans (shortfall_mono (fun j _ _ => stageChance_nonneg pos.le r j)
    (fun j _ h => stageChance_le_one pos.le le h) size le_rfl n)

/-! ### One procedure and its total cost -/

/-- One attempt of the search that stops at `r` parents. The seed consists of two independent
uniform settings, and all reads are on one fresh unit. -/
noncomputable def attempt (I : Type u) [Fintype I] [DecidableEq I] (Y : Type v) [DecidableEq Y]
    (r b : ℕ) : Stage I Y :=
  Stage.single (K := (I → Bool) × (I → Bool))
    (fun k => uniformVec (I → Bool) k.1 * uniformVec (I → Bool) k.2)
    (isProbVec_mul_prod isProbVec_uniformVec isProbVec_uniformVec)
    fun k R => if #R < r then pairedPolicy b R k.1 k.2 else .done R

/-- Two reads, and at most `b` more if they lead to a new parent. This holds for all answers. -/
theorem costs_attempt (bits : Fintype.card I ≤ 2 ^ b) : (attempt I Y r b).Costs r b 2 := by
  refine Stage.costs_single fun k R f hR => ?_
  by_cases lt : #R < r
  · rw [ite_eq_left lt]
    by_cases eq : f k.2 = f (R.piecewise k.2 k.1)
    · obtain ⟨out, cost⟩ := pairedPolicy_same b R k.1 k.2 f eq
      rw [out, cost]
      exact ⟨Subset.rfl, hR, Nat.le_add_right ..⟩
    · obtain ⟨⟨i, fresh, _, out⟩, cost⟩ := pairedPolicy_diff bits R k.1 k.2 f eq
      rw [out, card_insert_of_notMem fresh, Nat.add_sub_cancel_left, Nat.mul_one]
      exact ⟨subset_insert .., lt, cost⟩
  · rw [ite_eq_right lt]
    exact ⟨Subset.rfl, hR, Nat.zero_le _⟩

/-- The expected value of an attempt in the order unit, first setting, second setting. -/
theorem mean_attempt (φ : Finset I → ℝ) (R : Finset I) : (attempt I Y r b).mean F w φ R =
    ∑ u, w u * ∑ x, uniformVec (I → Bool) x * ∑ y, uniformVec (I → Bool) y *
      φ (QueryTree.run (F u) (if #R < r then pairedPolicy b R x y else .done R)) := by
  rw [attempt, Stage.mean_single, Fintype.sum_prod_type]
  simp only [mul_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun u _ => by ring

/-- The search certifies only true parents. -/
theorem keeps_attempt (bits : Fintype.card I ≤ 2 ^ b) (signal : ParentSignal F w S γ) :
    (attempt I Y r b).Keeps F w (· ⊆ S) := by
  refine Stage.keeps_single fun k R u hR hu => ?_
  by_cases lt : #R < r
  · rw [ite_eq_left lt]
    exact (pairedPolicy_cost bits (signal.1 u hu) hR k.1 k.2).2.1
  · rwa [ite_eq_right lt]

/-- Stopping at `r` parents does not change the probability of a miss. -/
theorem mean_iterate_attempt (bits : Fintype.card I ≤ 2 ^ b) (law : IsProbVec w)
    (signal : ParentSignal F w S γ) (size : #S ≤ r) (n : ℕ) (known : R ⊆ S) :
    ((attempt I Y r b).iterate n).mean F w (fun R => if R = S then 0 else 1) R =
      miss (pairedPolicy b) F w S n R := by
  have one (m : ℕ) {R : Finset I} (hR : R ⊆ S) :
      (attempt I Y r b).mean F w (miss (pairedPolicy b) F w S m) R =
        miss (pairedPolicy b) F w S (m + 1) R := by
    rw [mean_attempt]
    by_cases lt : #R < r
    · simp only [ite_eq_left lt]
      rfl
    · have full : R = S := eq_of_subset_of_card_le hR (size.trans (not_lt.mp lt))
      subst full
      simp [lt, miss_full bits law signal]
  have all (m : ℕ) : ((attempt I Y r b).iterate n).mean F w (miss (pairedPolicy b) F w S m) R =
      miss (pairedPolicy b) F w S (n + m) R := by
    induction n generalizing m with
    | zero => rw [Stage.iterate, Stage.mean_skip, Nat.zero_add]
    | succ n ih =>
      rw [Stage.iterate, Stage.mean_comp, show n + 1 + m = n + (m + 1) by omega, ← ih (m + 1)]
      have reach (k) (z : ((attempt I Y r b).iterate n).J → U) (pos : ∀ j, 0 < w (z j)) :=
        one m ((keeps_attempt bits signal).iterate n k R z known pos)
      exact le_antisymm (Stage.mean_mono _ law fun k z pos => (reach k z pos).le)
        (Stage.mean_mono _ law fun k z pos => (reach k z pos).ge)
  exact all 0

/-- **The cost of the basic search.** -/
theorem waitingCost : WaitingCost.{u, v} := by
  classical
  intro I _ _ Y b r n γ δ chance bits pos le same small
  rw [show 2 * n + r * b = n * 2 + b * r by ring]
  refine Stage.recovers ((attempt I Y r b).iterate n) ((costs_attempt bits).iterate n) ?_
  intro U _ F w S law signal size
  rw [mean_iterate_attempt bits law signal size n (empty_subset S)]
  refine (miss_le_shortfall bits law signal pos le size n (empty_subset S)).trans ?_
  rw [card_empty, Nat.sub_zero]
  refine (shortfall_mono (fun j _ _ => stageChance_nonneg pos.le r j)
    (fun j _ h => stageChance_le_one pos.le le h) size le_rfl n).trans ?_
  rwa [← waitingTail_eq pos same]

/-! ### The bound is exact -/

omit [Fintype I] in
/-- The answer is `true` when the unit is active and the setting agrees with `c` on `S`. The unit is
active with probability `γ`. This population is admissible with the set of parents `S`. -/
theorem parentSignal_pattern (S : Finset I) (c : I → Bool) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    ParentSignal (fun on => patternAnswer (view S) (fun _ => on) (view S c)) (bernoulliVec γ) S
      γ := by
  classical
  refine ⟨fun on _ x y eq => ?_, fun i hi => ?_⟩
  · have : view S x = view S y := funext fun j => eq j.1 j.2
    simp [patternAnswer, this]
  · have active : Pivotal (patternAnswer (view S) (fun _ => true) (view S c)) i := by
      rw [pivotal_iff_essential]
      refine ⟨c, !c i, ?_⟩
      have ne : view S (Function.update c i (!c i)) ≠ view S c := fun h => by
        have := congrFun h ⟨i, hi⟩
        simp at this
      simp [patternAnswer, ne]
    have rest : 0 ≤ if Pivotal (patternAnswer (view S) (fun _ => false) (view S c)) i
        then bernoulliVec γ false else 0 := by
      split_ifs
      · exact (isProbVec_bernoulliVec h0 h1).nonneg _
      · exact le_rfl
    rw [Fintype.sum_bool, ite_eq_left active, bernoulliVec_apply_true]
    linarith

/-- The success probability of an attempt is exactly `stageChance` if the parents are the `r` inputs
of the pattern. -/
theorem discoveryMass_pattern (c : I → Bool) (known : R ⊆ S) :
    discoveryMass (fun on => patternAnswer (view S) (fun _ => on) (view S c)) (bernoulliVec γ) R =
      stageChance #S γ (#S - #R) := by
  have quiet (x : I → Bool) :
      hitMass (patternAnswer (view S) (fun _ => false) (view S c)) R x = 0 := by
    simp [hitMass, patternAnswer]
  have loud := mean_hitMass_pattern (f := patternAnswer (view S) (fun _ => true) (view S c))
    known c Bool.true_eq_false.mp fun x => by
      simp only [patternAnswer, Bool.true_and, view, funext_iff, Subtype.forall]
      split_ifs with h <;> simpa using h
  rw [discoveryMass, Fintype.sum_bool, loud]
  simp only [quiet, mul_zero, sum_const_zero, add_zero, bernoulliVec_apply_true, stageChance]
  ring

/-- **One pattern attains the bound.** The search misses a parent of this population with exactly
the shortfall probability, from every known set and after every number of attempts. -/
theorem miss_pattern (bits : Fintype.card I ≤ 2 ^ b) (c : I → Bool) (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (n : ℕ) (known : R ⊆ S) :
    miss (pairedPolicy b) (fun on => patternAnswer (view S) (fun _ => on) (view S c))
      (bernoulliVec γ) S n R = shortfall (stageChance #S γ) n (#S - #R) := by
  have law := isProbVec_bernoulliVec h0 h1
  have signal := parentSignal_pattern S c h0 h1
  induction n generalizing R with
  | zero =>
    by_cases eq : R = S
    · simp [miss, eq]
    · have lt := card_lt_card (known.ssubset_of_ne eq)
      obtain ⟨k, hk⟩ : ∃ k, #S - #R = k + 1 := ⟨#S - #R - 1, by omega⟩
      rw [miss, ite_eq_right eq, hk, shortfall_start]
  | succ n ih =>
    by_cases eq : R = S
    · subst R
      simp [miss_full bits law signal]
    have lt := card_lt_card (known.ssubset_of_ne eq)
    obtain ⟨k, hk⟩ : ∃ k, #S - #R = k + 1 := ⟨#S - #R - 1, by omega⟩
    rw [miss_succ_eq (A := shortfall (stageChance #S γ) n k)
      (B := shortfall (stageChance #S γ) n (k + 1)) law fun u hu x y => ?_,
      discoveryMass_pattern c known, hk, shortfall_step]
    · ring
    · dsimp only [advance]
      set f := patternAnswer (view S) (fun _ => u) (view S c)
      by_cases h : f y = f (R.piecewise y x)
      · rw [(pairedPolicy_same b R x y f h).1, ite_eq_right (not_not.mpr h), ← hk]
        exact ih known
      · obtain ⟨⟨j, hj, pivot, out⟩, _⟩ := pairedPolicy_diff bits R x y f h
        have inside := (dependsOn_iff_pivotal f S).mp (signal.1 u hu) j pivot
        have step := ih (insert_subset inside known)
        rw [card_insert_of_notMem hj, show #S - (#R + 1) = k by omega] at step
        rw [out, ite_eq_left h]
        exact step

/-- **The waiting-time tail is the exact worst case of the basic search.** Among all admissible
populations with binary answers the largest probability of missing a parent after `n` attempts is
the probability that the independent geometric waiting times add up to more than `n`. -/
theorem isGreatest_miss (bits : Fintype.card I ≤ 2 ^ b) (hr : r ≤ Fintype.card I) (pos : 0 < γ)
    (le : γ ≤ 1) {chance : Fin r → unitInterval}
    (same : ∀ k : Fin r, (chance k : ℝ) = 2 * (γ / 2 ^ r) * (1 - 1 / 2 ^ ((k : ℕ) + 1))) (n : ℕ) :
    IsGreatest {e | ∃ (U : Type) (_ : Fintype U) (F : U → (I → Bool) → Bool) (w : U → ℝ)
      (S : Finset I), IsProbVec w ∧ ParentSignal F w S γ ∧ #S ≤ r ∧
        miss (pairedPolicy b) F w S n ∅ = e} (waitingTail chance n) := by
  constructor
  · obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset I)) (n := r) (by simpa using hr)
    refine ⟨Bool, inferInstance, fun on => patternAnswer (view S) (fun _ => on)
      (view S fun _ => true), bernoulliVec γ, S, isProbVec_bernoulliVec pos.le le,
      parentSignal_pattern S _ pos.le le, hS.le, ?_⟩
    rw [miss_pattern bits _ pos.le le n (empty_subset S), hS, card_empty, Nat.sub_zero,
      waitingTail_eq pos same]
  · rintro e ⟨U, _, F, w, S, law, signal, size, rfl⟩
    rw [waitingTail_eq pos same]
    have h := miss_le_shortfall bits law signal pos le size n (empty_subset S)
    rw [card_empty, Nat.sub_zero] at h
    exact h.trans (shortfall_mono (fun j _ _ => stageChance_nonneg pos.le r j)
      (fun j _ h => stageChance_le_one pos.le le h) size le_rfl n)

end WhichStep.Parents
