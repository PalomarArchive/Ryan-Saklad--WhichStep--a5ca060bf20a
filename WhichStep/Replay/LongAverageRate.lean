module

public import WhichStep.Replay.LongAverageRateStatement
public import WhichStep.Replay.LongAveragesCoins

/-! # How far a long average can be from its limit

Divide the tosses of a fair coin into `k` blocks. With probability at least `(3/32)^k`, in
every block heads outnumber tails by at least half the square root of the length of the block.
Taking `k` to be the integer logarithm to base sixteen gives more than `1 / T` probability
and a departure of order `√(log T / T)` for a single sampler using the same coin in all states.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open Basic.Choice (boolSign boolSign_not)
open Basic.Probability (eventMass eventMass_def eventMass_mono fairCoin fairCoin_apply
  isProbVec_fairCoin toMeasure toMeasure_real toMeasure_real_singleton)
open Basic.Sampling (IsCalibrated)
open Basic.Sequence (sum_cons traceMass traceMass_append traceMass_cons traceMass_nonneg
  traceMass_prod)

/-- The chance that heads outnumber tails by at least `x`. -/
private noncomputable def tailMass (n : ℕ) (x : ℝ) : ℝ :=
  eventMass (traceMass (fun _ => fairCoin) [] n) {y | x ≤ ∑ i, (boolSign (y i) : ℝ)}

private theorem coins_mass_eq {n : ℕ} (h : List Bool) (x y : Fin n → Bool) :
    traceMass (fun _ => fairCoin) h n x = traceMass (fun _ => fairCoin) [] n y := by
  simp [traceMass_prod]

/-- Pairing each run with its complement gives a one-sided bound. -/
private theorem tailMass_one {n : ℕ} (hn : 0 < n) :
    3 / 32 ≤ tailMass n (√(n : ℝ) / 2) := by
  classical
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    ⟨fun x i => !x i, fun x i => !x i, by intro x; simp, by intro x; simp⟩
  suffices 3 / 16 ≤ tailMass n (√(n : ℝ) / 2) + tailMass n (√(n : ℝ) / 2) by linarith
  refine (signs_spread [] hn).trans ?_
  unfold tailMass
  rw [eventMass_def, eventMass_def]
  conv => rhs; rhs; rw [← flip.sum_comp]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have neg : ∑ i, (boolSign (flip x i) : ℝ) = -∑ i, (boolSign (x i) : ℝ) := by
    simp [flip, boolSign_not]
  have hp := traceMass_nonneg (fun _ : List Bool => fairCoin)
    (fun _ => isProbVec_fairCoin.nonneg) [] n x
  simp only [Set.mem_ofPred_eq, neg, coins_mass_eq [] (flip x) x]
  split_ifs with far pos negated <;> try linarith
  rename_i negated
  have small := mul_pos (sub_pos.mpr (not_le.mp pos)) (sub_pos.mpr (not_le.mp negated))
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]

/-- Two disjoint blocks that reach their targets also reach the sum of the targets. -/
private theorem tailMass_add (n m : ℕ) (a b : ℝ) :
    tailMass n a * tailMass m b ≤ tailMass (n + m) (a + b) := by
  classical
  unfold tailMass
  rw [eventMass_def, eventMass_def, eventMass_def, ← (Fin.appendEquiv n m).sum_comp,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [show (Fin.appendEquiv n m) (x, y) = Fin.append x y from rfl, traceMass_append,
    coins_mass_eq ([] ++ List.ofFn x) y y]
  simp only [Set.mem_ofPred_eq, Fin.sum_univ_add (a := n) (b := m), Fin.append_left,
    Fin.append_right]
  have hx := traceMass_nonneg (fun _ : List Bool => fairCoin)
    (fun _ => isProbVec_fairCoin.nonneg) [] n x
  have hy := traceMass_nonneg (fun _ : List Bool => fairCoin)
    (fun _ => isProbVec_fairCoin.nonneg) [] m y
  split_ifs <;> simp <;> first | positivity | linarith

private theorem tailMass_blocks {n k T : ℕ} (hn : 0 < n) (hk : 0 < k) (fit : k * n ≤ T) :
    (3 / 32) ^ k ≤ tailMass T (k * (√(n : ℝ) / 2)) := by
  induction k, hk using Nat.le_induction generalizing T with
  | base =>
    change 1 * n ≤ T at fit
    rw [one_mul] at fit
    change (3 / 32) ^ (1 : ℕ) ≤ tailMass T ((↑(1 : ℕ) : ℝ) * (√(n : ℝ) / 2))
    rw [pow_one, Nat.cast_one, one_mul]
    refine (tailMass_one (hn.trans_le fit)).trans (eventMass_mono
      (traceMass_nonneg _ (fun _ => isProbVec_fairCoin.nonneg) [] _) ?_)
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact le_trans (by gcongr) hx
  | succ k hk ih =>
    rw [Nat.succ_mul] at fit
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ T by omega)
    rw [pow_succ', Nat.cast_succ, add_mul, one_mul, add_comm (_ * _)]
    exact (mul_le_mul (tailMass_one hn) (ih (T := m) (by omega)) (by positivity)
      (le_trans (by norm_num) (tailMass_one hn))).trans (tailMass_add _ _ _ _)

/-- The block lower bound puts strictly more than `1 / T` mass above this threshold. -/
private theorem coins_large {T : ℕ} (hT : 16 ≤ T) :
    1 / T < tailMass T (√(Real.log T / T) * T / 16) := by
  let k := Nat.log 16 T
  let n := T / k
  have hk : 0 < k := Nat.log_pos (by decide) hT
  have hn : 0 < n := Nat.div_pos (Nat.log_le_self _ _) hk
  have fit : k * n ≤ T := Nat.mul_div_le _ _
  have lo : (16 : ℝ) ^ k ≤ T := by exact_mod_cast Nat.pow_log_le_self 16 (by omega : T ≠ 0)
  have hi : (T : ℝ) < 16 ^ (k + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 16) T
  have pos : (0 : ℝ) < T := by positivity
  have logT : Real.log T ≤ 30 * k := by
    have loghi := Real.log_le_log pos hi.le
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at loghi
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)]
  have scale : (T : ℝ) ≤ 2 * k * n := by
    have cut : k ≤ k * n := Nat.le_mul_of_pos_right _ hn
    have eq : k * n + T % k = T := Nat.div_add_mod T k
    have rem := Nat.mod_lt T hk
    exact_mod_cast (show T ≤ 2 * k * n by nlinarith)
  have large : 1 / (T : ℝ) < (3 / 32) ^ k := by
    refine lt_of_le_of_lt ?_ (pow_lt_pow_left₀ (by norm_num : (1 : ℝ) / 16 < 3 / 32)
      (by norm_num) hk.ne')
    rw [div_pow, one_pow]
    exact one_div_le_one_div_of_le (by positivity) lo
  refine large.trans_le ((tailMass_blocks hn hk fit).trans (eventMass_mono
    (traceMass_nonneg _ (fun _ => isProbVec_fairCoin.nonneg) [] _) ?_))
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx ⊢
  refine le_trans ?_ hx
  have logpos := Real.log_nonneg (show (1 : ℝ) ≤ T by exact_mod_cast (by omega : 1 ≤ T))
  have key := mul_le_mul logT scale pos.le (by positivity)
  have sq : (√(Real.log T / T) * T / 16) ^ 2 ≤ (k * (√(n : ℝ) / 2)) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), mul_pow, div_pow,
      Real.sq_sqrt (by positivity), div_mul_eq_mul_div,
      show Real.log T * T ^ 2 / (T : ℝ) = Real.log T * T by field_simp]
    nlinarith [show 0 ≤ (k : ℝ) ^ 2 * n by positivity]
  exact le_of_sq_le_sq sq (by positivity)

/-- The leading token is independent of the number of heads in the following tosses. -/
private theorem later_coins (T : ℕ) (x : ℝ) :
    tailMass T x = eventMass (traceMass (fun _ => fairCoin) [] (T + 1))
      {s | x ≤ 2 * (headCount s : ℝ) - T} := by
  classical
  have step (a : Bool) :
      (∑ y : Fin T → Bool, if x ≤ 2 * (headCount (Fin.cons a y) : ℝ) - T then
        traceMass (fun _ => fairCoin) [] (T + 1) (Fin.cons a y) else 0) = 1 / 2 * tailMass T x := by
    rw [tailMass, eventMass_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← sum_boolSign_eq, traceMass_cons, fairCoin_apply, coins_mass_eq ([] ++ [a]) y y]
    simp [mul_ite]
  rw [eventMass_def, sum_cons, Fintype.sum_bool]
  simp only [Set.mem_ofPred_eq, step]
  ring

/-- A fixed sampler attains the logarithmic order at failure probability `1 / T`. -/
theorem longAverageRate : LongAverageRate := by
  classical
  have calibrated : IsCalibrated (toMeasure fairCoin isProbVec_fairCoin) (fun x => x) fairCoin :=
    fun b => toMeasure_real_singleton isProbVec_fairCoin b
  refine ⟨Bool, inferInstance, toMeasure fairCoin isProbVec_fairCoin, inferInstance, fun _ x => x,
    fun _ _ => MeasurableSet.of_discrete, fun _ => calibrated, fun T a hT => ?_⟩
  have large := coins_large hT
  rw [later_coins] at large
  refine large.trans_le (eventMass_mono
    (traceMass_nonneg _ (fun _ => isProbVec_fairCoin.nonneg) [] _) ?_)
  intro s hs
  simp only [Set.mem_ofPred_eq] at hs ⊢
  have same : blame (toMeasure fairCoin isProbVec_fairCoin) (fun _ x => x)
      (averageScore coinState headsScore 2 T) s 0 a = headCount s / T := by
    rw [blame_coin (G := fun _ _ x => x)
      ⟨fun _ _ => MeasurableSet.of_discrete, fun _ _ => calibrated⟩ (fun _ => rfl) s, headCount_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [toMeasure_real, eventMass_def, Fintype.sum_bool]
    cases s i.succ <;> simp
  rw [same, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  linarith

end WhichStep.Replay
