module

public import WhichStep.Parents.ParentCostStatement
public import WhichStep.Parents.ParentDiscovery

/-! # The law of a sum of independent waiting times

A search has `r` stages. With `k` stages left, an attempt finishes one with probability `p k`. The
recursion `shortfall p n k` gives the probability that some of `k` stages are still open after `n`
attempts.

* `wait_sum_eq_shortfall` and `waitingRecursion`: this is the probability that independent geometric
  waiting times with success probabilities `p 1, …, p k` add up to more than `n`.
* `sum_openStages`: it is also the mass above zero if one starts with mass one at `r` and moves in
  every attempt the fraction `p k` of the mass at `k` to `k - 1`, for all `k` at once.
* `shortfall_const`: for equal success probabilities it is a lower tail of the binomial law.
* `shortfall_anti`: larger success probabilities make it smaller.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset Basic.Probability MeasureTheory ProbabilityTheory

variable {p q : ℕ → ℝ}

@[simp] theorem shortfall_none (p : ℕ → ℝ) (n : ℕ) : shortfall p n 0 = 0 := by
  cases n <;> rfl

@[simp] theorem shortfall_start (p : ℕ → ℝ) (k : ℕ) : shortfall p 0 (k + 1) = 1 := rfl

theorem shortfall_step (p : ℕ → ℝ) (n k : ℕ) :
    shortfall p (n + 1) (k + 1) =
      p (k + 1) * shortfall p n k + (1 - p (k + 1)) * shortfall p n (k + 1) := rfl

section Bounds

variable {r : ℕ} (nonneg : ∀ j, 1 ≤ j → j ≤ r → 0 ≤ p j) (le_one : ∀ j, 1 ≤ j → j ≤ r → p j ≤ 1)
include nonneg le_one

theorem shortfall_nonneg {k : ℕ} (hk : k ≤ r) (n : ℕ) : 0 ≤ shortfall p n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [shortfall_step]
      exact add_nonneg (mul_nonneg (nonneg _ (by omega) hk) (ih (by omega)))
        (mul_nonneg (sub_nonneg.mpr (le_one _ (by omega) hk)) (ih hk))

/-- One more open stage can only take longer. -/
theorem shortfall_le_succ {k : ℕ} (hk : k + 1 ≤ r) (n : ℕ) :
    shortfall p n k ≤ shortfall p n (k + 1) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [shortfall_none]
      exact shortfall_nonneg nonneg le_one hk (n + 1)
    | succ k =>
      have h0 := nonneg (k + 1) (by omega) (by omega)
      have h1 := le_one (k + 2) (by omega) hk
      have a := ih (k := k) (by omega)
      have b := ih (k := k + 1) hk
      rw [shortfall_step, shortfall_step p n (k + 1)]
      nlinarith [mul_nonneg h0 (sub_nonneg.mpr a),
        mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr b)]

theorem shortfall_mono {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ r) (n : ℕ) :
    shortfall p n k ≤ shortfall p n l := by
  induction l, hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih => exact (ih (by omega)).trans (shortfall_le_succ nonneg le_one hl n)

/-- More attempts make a shortfall less likely. -/
theorem shortfall_antitone {k : ℕ} (hk : k ≤ r) : Antitone fun n => shortfall p n k := by
  refine antitone_nat_of_succ_le fun n => ?_
  cases k with
  | zero => simp
  | succ k =>
    have mono := shortfall_le_succ nonneg le_one hk n
    have h0 := nonneg (k + 1) (by omega) hk
    rw [shortfall_step]
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr mono)]

/-- Smaller success probabilities make a shortfall more likely. -/
theorem shortfall_anti (less : ∀ j, 1 ≤ j → j ≤ r → q j ≤ p j) (q0 : ∀ j, 1 ≤ j → j ≤ r → 0 ≤ q j)
    {k : ℕ} (hk : k ≤ r) (n : ℕ) : shortfall p n k ≤ shortfall q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have mono := shortfall_le_succ nonneg le_one hk n
      have a := ih (k := k) (by omega)
      have b := ih hk
      have hq := less (k + 1) (by omega) hk
      have h0 := q0 (k + 1) (by omega) hk
      have h1 := le_one (k + 1) (by omega) hk
      rw [shortfall_step, shortfall_step q]
      nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr mono),
        mul_nonneg h0 (sub_nonneg.mpr a), mul_nonneg (sub_nonneg.mpr (hq.trans h1))
          (sub_nonneg.mpr b)]

end Bounds

/-- With equal success probabilities a shortfall means fewer than `k` successes in `n`
independent attempts. -/
theorem shortfall_const (p : ℝ) (n k : ℕ) :
    shortfall (fun _ => p) n k = ∑ j ∈ range k, binomialMass n j p := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [shortfall_start, sum_eq_single_of_mem 0 (mem_range.mpr k.succ_pos)
        fun j _ hj => binomialMass_of_lt (Nat.pos_of_ne_zero hj) p]
      simp [binomialMass_eq]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [shortfall_step, ih, ih, binomial_shortfall_succ, sum_range_succ]
      ring

/-! ### The same number as moving mass -/

/-- The mass at `k` after `n` attempts. It starts as mass one at `r`. In every attempt the fraction
`p k` of the mass at `k` moves to `k - 1`, for all `k` at once. With `p 0 = 0` nothing leaves `0`,
and the mass at `k` is the probability that exactly `k` stages are still open. -/
noncomputable def openStages (p : ℕ → ℝ) (r : ℕ) : ℕ → ℕ → ℝ
  | 0, k => if k = r then 1 else 0
  | n + 1, k => (1 - p k) * openStages p r n k + p (k + 1) * openStages p r n (k + 1)

theorem openStages_eq_zero (p : ℕ → ℝ) (r n : ℕ) {k : ℕ} (hk : r < k) :
    openStages p r n k = 0 := by
  induction n generalizing k with
  | zero => exact ite_eq_right hk.ne'
  | succ n ih => rw [openStages, ih hk, ih (hk.trans k.lt_succ_self), mul_zero, mul_zero, add_zero]

/-- Forward and backward recursion give the same probability at every intermediate time. -/
theorem sum_openStages_mul (p : ℕ → ℝ) (r n m : ℕ) :
    ∑ k ∈ range (r + 1), openStages p r n k * shortfall p m k = shortfall p (n + m) r := by
  induction n generalizing m with
  | zero =>
    rw [sum_eq_single_of_mem r (self_mem_range_succ r) fun k _ hk => by simp [openStages, hk]]
    simp [openStages]
  | succ n ih =>
    rw [show n + 1 + m = n + (m + 1) by omega, ← ih (m + 1)]
    have left : ∑ k ∈ range (r + 1), openStages p r (n + 1) k * shortfall p m k =
        ∑ k ∈ range (r + 1), (1 - p k) * openStages p r n k * shortfall p m k +
          ∑ k ∈ range (r + 1), p (k + 1) * openStages p r n (k + 1) * shortfall p m k := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun k _ => by rw [openStages, add_mul]
    have shift : ∑ k ∈ range (r + 1), p (k + 1) * openStages p r n (k + 1) * shortfall p m k =
        ∑ k ∈ range r, p (k + 1) * openStages p r n (k + 1) * shortfall p m k := by
      rw [sum_range_succ, openStages_eq_zero p r n r.lt_succ_self]
      ring
    rw [left, shift, sum_range_succ', sum_range_succ', shortfall_none, shortfall_none, mul_zero,
      mul_zero, add_zero, add_zero, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [shortfall_step]
    ring

/-- **Moving mass.** The mass above zero after `n` attempts is the probability of a shortfall. -/
theorem sum_openStages (p : ℕ → ℝ) (r n : ℕ) :
    ∑ k ∈ Icc 1 r, openStages p r n k = shortfall p n r := by
  have h : ∑ k ∈ range (r + 1), openStages p r n k * shortfall p 0 k = shortfall p n r :=
    sum_openStages_mul p r n 0
  rw [sum_range_succ', shortfall_none, mul_zero, add_zero] at h
  rw [← h, show Icc 1 r = Ico 1 (r + 1) from rfl, sum_Ico_eq_sum_range]
  exact sum_congr rfl fun k _ => by rw [Nat.add_comm 1 k, shortfall_start, mul_one]

/-! ### Geometric waiting times -/

/-- The number of failures before the first success is at least `n` with probability
`(1 - c) ^ n`. -/
theorem geometricMeasure_le {c : unitInterval} (pos : 0 < (c : ℝ)) (n : ℕ) :
    (geometricMeasure c).real {v | n ≤ v} = (1 - c : ℝ) ^ n := by
  have ne : c ≠ 0 := fun h => pos.ne' (congrArg Subtype.val h)
  induction n with
  | zero => simp
  | succ n ih =>
    have split : ({v | n ≤ v} : Set ℕ) = {n} ∪ {v | n + 1 ≤ v} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
      omega
    rw [split, measureReal_union (by simp) (MeasurableSet.of_discrete),
      geometricMeasure_real_singleton ne] at ih
    rw [pow_succ]
    linarith

section Independent

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Add one independent waiting time to a random time. -/
private theorem add_wait {X V : Ω → ℕ} (hX : Measurable X) (hV : Measurable V)
    (indep : IndepFun X V P) {c : ℝ} (wait : ∀ n, P.real {ω | n < V ω} = (1 - c) ^ n) (n : ℕ) :
    P.real {ω | n < X ω + V ω} = P.real {ω | n < X ω} +
      ∑ s ∈ range (n + 1), P.real {ω | X ω = s} * (1 - c) ^ (n - s) := by
  have split : {ω | n < X ω + V ω} = {ω | n < X ω} ∪
      ⋃ s ∈ range (n + 1), {ω | X ω = s} ∩ {ω | n - s < V ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, mem_range,
      exists_prop]
    constructor
    · intro h
      by_cases hn : n < X ω
      · exact Or.inl hn
      · exact Or.inr ⟨X ω, by omega, rfl, by omega⟩
    · rintro (h | ⟨s, hs, rfl, h⟩) <;> omega
  have mX (s : ℕ) : MeasurableSet {ω | X ω = s} := hX (measurableSet_singleton s)
  have mV (s : ℕ) : MeasurableSet {ω | n - s < V ω} := hV measurableSet_Ioi
  rw [split, measureReal_union (h₁ := measure_ne_top _ _) (h₂ := measure_ne_top _ _),
    measureReal_biUnion_finset]
  · refine congrArg _ (sum_congr rfl fun s _ => ?_)
    rw [← wait (n - s)]
    have h := indep.measure_inter_preimage_eq_mul {s} (Set.Ioi (n - s)) (measurableSet_singleton s)
      measurableSet_Ioi
    simp only [measureReal_def, ← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal h
  · intro s _ t _ ne
    refine Set.disjoint_left.mpr fun ω hs ht => ne ?_
    exact hs.1.symm.trans ht.1
  · exact fun s _ => (mX s).inter (mV s)
  · refine Set.disjoint_left.mpr fun ω h hω => ?_
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_range, exists_prop] at h hω
    obtain ⟨s, hs, rfl, -⟩ := hω
    omega
  · exact Finset.measurableSet_biUnion _ fun s _ => (mX s).inter (mV s)

/-- **Independent waiting times.** Let `W k` wait for the first success in independent trials with
success probability `p (k + 1)`, so `W k > n` has probability `(1 - p (k + 1)) ^ n`. If the waiting
times are independent, the recursion gives the tail of their sum. -/
theorem wait_sum_eq_shortfall {r : ℕ} {W : Fin r → Ω → ℕ} (meas : ∀ k, Measurable (W k))
    (indep : iIndepFun W P) (wait : ∀ k n, P.real {ω | n < W k ω} = (1 - p ((k : ℕ) + 1)) ^ n)
    (n : ℕ) : P.real {ω | n < ∑ k, W k ω} = shortfall p n r := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    let X : Ω → ℕ := fun ω => ∑ k : Fin r, W k.castSucc ω
    let V : Ω → ℕ := W (Fin.last r)
    have mX : Measurable X := Finset.measurable_sum _ fun k _ => meas k.castSucc
    have mV : Measurable V := meas _
    have hX (n : ℕ) : P.real {ω | n < X ω} = shortfall p n r :=
      ih (fun k => meas k.castSucc) (indep.precomp (Fin.castSucc_injective r))
        (fun k => wait k.castSucc) n
    have free : IndepFun X V P := by
      have h := indep.indepFun_finsetSum_of_notMem meas (s := univ.map Fin.castSuccEmb)
        (i := Fin.last r) (by simp [Fin.castSucc_ne_last])
      have e : (∑ k ∈ univ.map Fin.castSuccEmb, W k) = X := by
        funext ω
        simp [X, Finset.sum_apply]
      rwa [e] at h
    have add := add_wait mX mV free (c := p (r + 1)) (wait (Fin.last r))
    have sum (ω : Ω) : ∑ k, W k ω = X ω + V ω := Fin.sum_univ_castSucc _
    simp_rw [sum]
    induction n with
    | zero =>
      have all : P.real {ω | 0 < X ω} + P.real {ω | X ω = 0} = 1 := by
        rw [← measureReal_union, ← probReal_univ (μ := P)]
        · congr 1
          ext ω
          simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          omega
        · refine Set.disjoint_left.mpr fun ω h h' => ?_
          simp only [Set.mem_ofPred_eq] at h h'
          omega
        · exact mX (measurableSet_singleton 0)
      rw [add, shortfall_start, sum_range_one, Nat.sub_self, pow_zero, mul_one, all]
    | succ n ihn =>
      have next : P.real {ω | n < X ω} =
          P.real {ω | n + 1 < X ω} + P.real {ω | X ω = (n + 1 : ℕ)} := by
        rw [← measureReal_union]
        · congr 1
          ext ω
          simp only [Set.mem_union, Set.mem_ofPred_eq]
          omega
        · refine Set.disjoint_left.mpr fun ω h h' => ?_
          simp only [Set.mem_ofPred_eq] at h h'
          omega
        · exact mX (measurableSet_singleton (n + 1))
      have factor : ∑ s ∈ range (n + 1), P.real {ω | X ω = s} * (1 - p (r + 1)) ^ (n + 1 - s) =
          (1 - p (r + 1)) *
            ∑ s ∈ range (n + 1), P.real {ω | X ω = s} * (1 - p (r + 1)) ^ (n - s) := by
        rw [mul_sum]
        refine sum_congr rfl fun s hs => ?_
        rw [show n + 1 - s = n - s + 1 by have := mem_range.mp hs; omega, pow_succ]
        ring
      rw [shortfall_step, ← ihn, ← hX n, add (n + 1), add n, sum_range_succ, factor, Nat.sub_self,
        pow_zero, mul_one, next]
      ring

end Independent

/-- **The recursion is the law of the sum.** -/
theorem waitingRecursion : WaitingRecursion := by
  intro r p chance same pos n
  refine wait_sum_eq_shortfall (W := fun k (V : Fin r → ℕ) => V k + 1)
    (fun k => (measurable_pi_apply k).add_const 1)
    (iIndepFun_pi (X := fun _ (v : ℕ) => v + 1) fun k => (measurable_id.add_const 1).aemeasurable)
    (fun k n => ?_) n
  rw [← same k, ← geometricMeasure_le (pos k) n]
  have h := (measurePreserving_eval (fun k => geometricMeasure (chance k)) k).measureReal_preimage
    (s := {v | n ≤ v}) MeasurableSet.of_discrete.nullMeasurableSet
  rw [← h]
  congr 1
  ext V
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.eval]
  omega

end WhichStep.Parents
