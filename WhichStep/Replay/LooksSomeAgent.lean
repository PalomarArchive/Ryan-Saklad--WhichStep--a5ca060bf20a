module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import WhichStep.Replay.LooksLeaning

/-! # An agent whose blame needs the full price

An agent has two tokens. Its failed run has the token `false` at every step. At the histories of
this run step `r` gives the token `false` the probability `α r`, and at all other histories both
tokens have the probability `1 / 2`. So after a change of the first token the later tokens are fair
signs. A run succeeds if the sum of these signs with the weights `q r` is positive. Ties are broken
by the first of the later signs.

If the coin of `LooksLeaning` leans by `tanh (z * q r)` at every later step `r`, the law of the
signs is tilted by `exp (z * Q)`, where `Q` is the weighted sum. The success rate grows at least by
`z * exp (-(z ^ 2 / 2)) / (2 * √2)`, because the mean of `|Q|` is at least `1 / √2`. The weights
`q r` are chosen so that no look tells more about the leaning than its price.

* `tilted_gain`: how much the tilt raises the success rate.
* `neededForSomeAgent`: the price of this blame, with the constant `21`.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory ProbabilityTheory Set
open Basic.Architecture (tanh_le_self tanh_nonneg)
open Basic.Choice (abs_boolSign boolSign boolSign_false boolSign_not boolSign_true)
open Basic.Decision (expectation_uniformVec)
open Basic.Probability (IsRowStochastic sqrt_half_le_expectation_abs_sign_sum)
open Basic.Sequence (TokenKernel before traceMass traceMass_prod)
open Basic.Feasibility
open Basic.Testing
open scoped ENNReal

universe w z

/-! ### Tilted signs -/

section Tilt

variable {m : ℕ}

/-- The law of signs in which the sign number `i` leans by `tanh (z * q i)`: the mass of `y` is
`exp (z * Q y)` divided by a constant, where `Q y` is the weighted sum of the signs. -/
theorem prod_lean_eq (q : Fin m → ℝ) (z : ℝ) (y : Fin m → Bool) :
    ∏ i, 1 / 2 * (1 + Real.tanh (z * q i) * boolSign (y i)) =
      (1 / 2) ^ m * Real.exp (z * ∑ i, q i * boolSign (y i)) / ∏ i, Real.cosh (z * q i) := by
  have one (i : Fin m) : 1 / 2 * (1 + Real.tanh (z * q i) * boolSign (y i)) =
      1 / 2 * (Real.exp (z * (q i * boolSign (y i))) / Real.cosh (z * q i)) := by
    have hc := (Real.cosh_pos (z * q i)).ne'
    congr 1
    rw [Real.tanh_eq_sinh_div_cosh, eq_div_iff hc]
    cases y i with
    | true =>
      rw [boolSign_true, mul_one, mul_one, ← Real.cosh_add_sinh]
      field_simp
    | false =>
      rw [boolSign_false, mul_neg_one, mul_neg_one, mul_neg, ← Real.cosh_sub_sinh]
      field_simp
      ring
  simp only [one, Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, ← Finset.mul_sum]
  rw [div_pow, mul_div_assoc]

/-- The constant of the tilted law is at most `exp (z ^ 2 / 2)` if the squares of the weights add up
to one. -/
theorem prod_cosh_le {q : Fin m → ℝ} (one : ∑ i, q i ^ 2 = 1) (z : ℝ) :
    ∏ i, Real.cosh (z * q i) ≤ Real.exp (z ^ 2 / 2) :=
  calc _ ≤ ∏ i, Real.exp ((z * q i) ^ 2 / 2) :=
        Finset.prod_le_prod₀ (fun i _ => (Real.cosh_pos _).le) fun i _ => Real.cosh_le_exp_half_sq _
    _ = _ := by
        rw [← Real.exp_sum]
        congr 1
        rw [← Finset.sum_div]
        simp only [mul_pow, ← Finset.mul_sum, one, mul_one]

/-- **How much the tilt raises the success rate.** A run succeeds if the weighted sum `Q` of fair
signs is positive, and it fails if `Q` is negative. In a tie exactly one of two opposite runs
succeeds. If every sign leans by `tanh (z * q i)`, the success rate grows at least by
`z * exp (-(z ^ 2 / 2)) / (2 * √2)`. -/
theorem tilted_gain {q : Fin m → ℝ} (one : ∑ i, q i ^ 2 = 1) {z : ℝ} (hz : 0 ≤ z)
    {G : (Fin m → Bool) → ℝ} (win : ∀ y, 0 < ∑ i, q i * boolSign (y i) → G y = 1)
    (lose : ∀ y, ∑ i, q i * boolSign (y i) < 0 → G y = 0)
    (tie : ∀ y, ∑ i, q i * boolSign (y i) = 0 → G y + G (fun i => !y i) = 1) :
    z * Real.exp (-(z ^ 2 / 2)) / (2 * √2) ≤
      ∑ y, (∏ i, 1 / 2 * (1 + Real.tanh (z * q i) * boolSign (y i))) * G y -
        ∑ y : Fin m → Bool, (1 / 2) ^ m * G y := by
  let Q (y : Fin m → Bool) : ℝ := ∑ i, q i * boolSign (y i)
  let c := ∏ i, Real.cosh (z * q i)
  let P (y : Fin m → Bool) : ℝ := (1 / 2) ^ m * Real.exp (z * Q y) / c
  let opp (y : Fin m → Bool) : Fin m → Bool := fun i => !y i
  have hc : 0 < c := Finset.prod_pos fun i _ => Real.cosh_pos _
  have flip (F : (Fin m → Bool) → ℝ) : ∑ y, F (opp y) = ∑ y, F y :=
    Equiv.sum_comp (Function.Involutive.toPerm opp fun y => by simp [opp]) F
  have Q_opp (y : Fin m → Bool) : Q (opp y) = -Q y := by
    simp only [Q, opp, boolSign_not, mul_neg, Finset.sum_neg_distrib]
  have G_opp (y : Fin m → Bool) : G (opp y) = 1 - G y := by
    rcases lt_trichotomy (Q y) 0 with h | h | h
    · rw [lose y h, win (opp y) (by change 0 < Q (opp y); rw [Q_opp]; linarith)]
      ring
    · linarith [tie y h]
    · rw [win y h, lose (opp y) (by change Q (opp y) < 0; rw [Q_opp]; linarith)]
      ring
  have total : ∑ y, P y = 1 := by
    have law : ∑ y, P y =
        ∑ y : Fin m → Bool, ∏ i, 1 / 2 * (1 + Real.tanh (z * q i) * boolSign (y i)) :=
      Finset.sum_congr rfl fun y _ => (prod_lean_eq q z y).symm
    have h := Fintype.prod_sum fun (i : Fin m) (b : Bool) =>
      1 / 2 * (1 + Real.tanh (z * q i) * boolSign b)
    rw [law, ← h]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Fintype.sum_bool, boolSign_true, boolSign_false]
    ring
  have half : ∑ y : Fin m → Bool, (1 / 2 : ℝ) ^ m = 1 := by
    simp [Finset.card_univ]
  have twice (F : (Fin m → Bool) → ℝ) :
      2 * ∑ y, F y * G y = ∑ y, F y + ∑ y, (F y - F (opp y)) * (G y - 1 / 2) := by
    have h := flip fun y => F y * G y
    have h' := flip F
    simp only [G_opp] at h
    have split : ∑ y, (F y - F (opp y)) * (G y - 1 / 2) = ∑ y, F y * G y +
        ∑ y, F (opp y) * (1 - G y) - 1 / 2 * ∑ y, F y - 1 / 2 * ∑ y, F (opp y) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [split, h, h']
    ring
  have plain := twice fun _ => (1 / 2) ^ m
  have tilted := twice P
  simp only [sub_self, zero_mul, Finset.sum_const_zero, add_zero, half] at plain
  rw [total] at tilted
  have each (y : Fin m → Bool) :
      z / c * ((1 / 2) ^ m * |Q y|) ≤ (P y - P (opp y)) * (G y - 1 / 2) := by
    have diff : P y - P (opp y) = (1 / 2) ^ m / c * (2 * Real.sinh (z * Q y)) := by
      simp only [P, Q_opp, mul_neg, Real.sinh_eq]
      ring
    rw [diff]
    have key : z * |Q y| ≤ 2 * Real.sinh (z * Q y) * (G y - 1 / 2) := by
      rcases lt_trichotomy (Q y) 0 with h | h | h
      · rw [lose y h, abs_of_neg h]
        have : z * -Q y ≤ Real.sinh (z * -Q y) :=
          Real.self_le_sinh_iff.mpr (mul_nonneg hz (by linarith))
        rw [mul_neg, Real.sinh_neg] at this
        linarith
      · rw [h]
        simp
      · rw [win y h, abs_of_pos h]
        have : z * Q y ≤ Real.sinh (z * Q y) :=
          Real.self_le_sinh_iff.mpr (mul_nonneg hz h.le)
        linarith
    calc z / c * ((1 / 2) ^ m * |Q y|) = (1 / 2) ^ m / c * (z * |Q y|) := by ring
      _ ≤ (1 / 2) ^ m / c * (2 * Real.sinh (z * Q y) * (G y - 1 / 2)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = _ := by ring
  have mean : 1 / √2 ≤ ∑ y : Fin m → Bool, (1 / 2) ^ m * |Q y| := by
    have h := sqrt_half_le_expectation_abs_sign_sum q
    have card : (Fintype.card (Fin m → Bool) : ℝ) = 2 ^ m := by simp
    rw [one, expectation_uniformVec, card] at h
    calc 1 / √2 = √(1 / 2) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      _ ≤ _ := h
      _ = _ := by
          rw [← Finset.mul_sum, one_div, inv_pow]
          exact div_eq_inv_mul _ _
  have gain : z / c * (1 / √2) ≤ ∑ y, (P y - P (opp y)) * (G y - 1 / 2) :=
    calc _ ≤ z / c * ∑ y : Fin m → Bool, (1 / 2) ^ m * |Q y| :=
          mul_le_mul_of_nonneg_left mean (div_nonneg hz hc.le)
      _ = ∑ y, z / c * ((1 / 2) ^ m * |Q y|) := Finset.mul_sum _ _ _
      _ ≤ _ := Finset.sum_le_sum fun y _ => each y
  have small : Real.exp (-(z ^ 2 / 2)) ≤ 1 / c := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hc (prod_cosh_le one z)
  have root : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr two_pos
  have goal : z * Real.exp (-(z ^ 2 / 2)) / (2 * √2) ≤ z / c * (1 / √2) / 2 :=
    calc _ = z / (2 * √2) * Real.exp (-(z ^ 2 / 2)) := by ring
      _ ≤ z / (2 * √2) * (1 / c) := mul_le_mul_of_nonneg_left small (by positivity)
      _ = _ := by field_simp
  have eq : ∑ y, (∏ i, 1 / 2 * (1 + Real.tanh (z * q i) * boolSign (y i))) * G y =
      ∑ y, P y * G y := by
    simp only [prod_lean_eq]
    rfl
  rw [eq]
  linarith

end Tilt

/-! ### The agent -/

section Agent

variable {m : ℕ} (α q : Fin (m + 1) → ℝ)

open scoped Classical in
/-- The agent. Before a token `true` the step `r` gives the token `false` the probability `α r`.
After a token `true` both tokens have the probability `1 / 2`. -/
noncomputable def coinAgent : TokenKernel Bool := fun h b =>
  if hr : true ∉ h ∧ h.length < m + 1 then
    if b then 1 - α ⟨h.length, hr.2⟩ else α ⟨h.length, hr.2⟩
  else 1 / 2

/-- The direction in which the later tokens move: after a token `true` the token `true` gains and
the token `false` loses. -/
def towardsTrue (h : List Bool) (b : Bool) : ℝ := if true ∈ h then boolSign b else 0

/-- The sum of the signs of a run with the weights `q r`. -/
def weighted (h : List Bool) : ℝ := ∑ r, q r * boolSign (h.getD r false)

open scoped Classical in
/-- A run succeeds if its weighted sum is positive. If the sum is zero, the token of step `1`
decides. -/
noncomputable def signWins (h : List Bool) : ℝ :=
  if 0 < weighted q h ∨ weighted q h = 0 ∧ h.getD 1 false = true then 1 else 0

variable {α q}

theorem isRowStochastic_coinAgent (hα : ∀ r, α r ∈ Ioo (0 : ℝ) 1) :
    IsRowStochastic (coinAgent α) := by
  intro h
  constructor
  · intro b
    unfold coinAgent
    split_ifs
    · linarith [(hα ⟨h.length, by tauto⟩).2]
    · exact (hα _).1.le
    · norm_num
  · rw [Fintype.sum_bool]
    by_cases hr : true ∉ h ∧ h.length < m + 1
    · simp only [coinAgent, dite_eq_left hr, ite_true, Bool.false_eq_true, ite_false,
        sub_add_cancel]
    · simp only [coinAgent, dite_eq_right hr]
      norm_num

theorem isDirection_towardsTrue : IsDirection (coinAgent α) towardsTrue := by
  constructor
  · intro h b
    unfold towardsTrue
    split_ifs
    · exact (abs_boolSign b).le
    · simp
  · intro h
    rw [Fintype.sum_bool]
    unfold towardsTrue
    by_cases mem : true ∈ h
    · simp [coinAgent, mem]
    · simp [mem]

/-- The failed run: the token `false` at every step. -/
def failedRun (m : ℕ) : Fin (m + 1) → Bool := fun _ => false

theorem not_mem_failedRun (r : Fin (m + 1)) : true ∉ before [] (failedRun m) r := by
  intro h
  have : before [] (failedRun m) r = (List.replicate (m + 1) false).take r := by
    rw [before, List.nil_append, ← List.ofFn_const]
    rfl
  rw [this, List.take_replicate] at h
  exact Bool.noConfusion (List.eq_of_mem_replicate h)

theorem coinAgent_failedRun (r : Fin (m + 1)) :
    coinAgent α (before [] (failedRun m) r) (failedRun m r) = α r := by
  have len := length_before_nil (failedRun m) r
  have cond : true ∉ before [] (failedRun m) r ∧ (before [] (failedRun m) r).length < m + 1 :=
    ⟨not_mem_failedRun r, by rw [len]; exact r.2⟩
  rw [coinAgent, dite_eq_left cond]
  simp only [failedRun, Bool.false_eq_true, ite_false]
  exact congrArg α (Fin.ext len)

/-- The mass of the later tokens `y` after the change, if the coin leans. -/
theorem traceMass_leanRows (lam : ℕ → ℝ) (y : Fin m → Bool) :
    traceMass (leanRows (coinAgent α) towardsTrue lam) [true] m y =
      ∏ i : Fin m, 1 / 2 * (1 + lam (i + 1) * boolSign (y i)) := by
  rw [traceMass_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have mem : true ∈ before [true] y i := by simp [before]
  have len : (before [true] y i).length = i + 1 := by
    rw [before, List.length_append, List.length_take, List.length_ofFn, min_eq_left i.2.le,
      List.length_singleton, add_comm]
  simp [leanRows, coinAgent, towardsTrue, mem, len]

theorem weighted_ofFn (x : Fin (m + 1) → Bool) :
    weighted q (List.ofFn x) = ∑ r, q r * boolSign (x r) := by
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact r.2), List.getElem_ofFn]

/-- The blame of the first step if the coin leans by `lam`. -/
theorem value_leanRows_coinAgent (lam : ℕ → ℝ) (G : List Bool → ℝ) :
    value (leanRows (coinAgent α) towardsTrue lam) G m [true] =
      ∑ y : Fin m → Bool, (∏ i : Fin m, 1 / 2 * (1 + lam (i + 1) * boolSign (y i))) *
        G (List.ofFn (Fin.cons true y : Fin (m + 1) → Bool)) := by
  rw [value, Basic.Decision.expectation]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [traceMass_leanRows, List.ofFn_cons]
  rfl

end Agent

/-- **Needed for some agent.** -/
theorem neededForSomeAgent : NeededForSomeAgent.{w, z} := by
  intro m α hα ι _ menu c hc fin
  set ρ : Fin (m + 1) → ℝ := fun r => if 0 < r then (1 - α r) / α r else 0 with hρ
  obtain ⟨y, val, eq⟩ := exists_isValues_eq_leastPrice hc fin
  set L := ∑ r, y r * ρ r with hL
  have ratio (r : Fin (m + 1)) : 0 < (1 - α r) / α r :=
    div_pos (by linarith [(hα r).2]) (hα r).1
  have hρ0 (r : Fin (m + 1)) : 0 ≤ ρ r := by
    simp only [hρ]
    split_ifs
    · exact (ratio r).le
    · exact le_rfl
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun r _ => mul_nonneg (val.1 r) (hρ0 r)
  let q (r : Fin (m + 1)) : ℝ := √(y r * ρ r / L)
  have q_nonneg (r : Fin (m + 1)) : 0 ≤ q r := Real.sqrt_nonneg _
  have q_zero : q 0 = 0 := by simp [q, hρ]
  have q_sq (r : Fin (m + 1)) : q r ^ 2 = y r * ρ r / L :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (val.1 r) (hρ0 r)) hL0)
  have hK := isRowStochastic_coinAgent hα
  have row (r : Fin (m + 1)) := coinAgent_failedRun (α := α) r
  have pos (r : Fin (m + 1)) : 0 < coinAgent α (before [] (failedRun m) r) (failedRun m r) := by
    rw [row]
    exact (hα r).1
  have take (r : Fin (m + 1)) : taken (coinAgent α) (failedRun m) r = α r := by
    rw [taken_fin, row]
  have dir := isDirection_towardsTrue (α := α)
  have start : before [] (failedRun m) 0 ++ [true] = [true] := by simp [before]
  have hm (h : ∑ i : Fin m, q i.succ ^ 2 = 1) : 0 < m := by
    by_contra none
    obtain rfl : m = 0 := by omega
    simp at h
  have lost : signWins q (List.ofFn (failedRun m)) = 0 := by
    rw [signWins, ite_eq_right]
    rw [weighted_ofFn]
    simp only [failedRun, boolSign_false, mul_neg_one, Finset.sum_neg_distrib]
    rintro (h | ⟨_, h⟩)
    · linarith [Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) => q_nonneg r]
    · rcases lt_or_ge 1 (List.ofFn (failedRun m)).length with short | long
      · rw [List.getD_eq_getElem _ _ short, List.getElem_ofFn] at h
        exact Bool.noConfusion h
      · rw [List.getD_eq_default _ _ long] at h
        exact Bool.noConfusion h
  refine ⟨coinAgent α, signWins q, failedRun m, true, KnownPart Bool × HiddenPart Bool (m + 1),
    inferInstance, leanLaw hK dir (isLean_zero hK _), twoPart (failedRun m), hK, row, fun h => ?_,
    lost, by simp [failedRun], inferInstance, isSampler_leanLaw hK dir _,
    blame_leanLaw_zero hK dir pos _ (by simp [failedRun]), ?_⟩
  · unfold signWins
    split_ifs
    · exact .inr rfl
    · exact .inl rfl
  intro ε δ hε small room hδ C _ κ _ M hM right
  rcases hL0.eq_or_lt with zero | hLpos
  · rw [← eq, ← zero]
    simp
  set z : ℝ := 146 / 25 * ε with hz
  have z0 : 0 ≤ z := by positivity
  let lam (k : ℕ) : ℝ := if hk : k < m + 1 then Real.tanh (z * q ⟨k, hk⟩) else 0
  have lam_eq (r : Fin (m + 1)) : lam r = Real.tanh (z * q r) := by
    simp only [lam, dite_eq_left r.2]
  have unit : ∑ i : Fin m, q i.succ ^ 2 = 1 := by
    have h : ∑ r, q r ^ 2 = 1 := by
      simp only [q_sq]
      rw [← Finset.sum_div, ← hL, div_self hLpos.ne']
    rwa [Fin.sum_univ_succ, q_zero, zero_pow two_ne_zero, zero_add] at h
  have q_le (r : Fin (m + 1)) : q r ≤ 1 := by
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨i, rfl⟩
    · rw [q_zero]
      exact zero_le_one
    · have h := Finset.single_le_sum (f := fun i : Fin m => q i.succ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      rw [unit] at h
      exact (sq_le_one_iff₀ (q_nonneg _)).mp h
  have lam_nonneg (r : Fin (m + 1)) : 0 ≤ lam r := by
    rw [lam_eq]
    exact tanh_nonneg (mul_nonneg z0 (q_nonneg r))
  have lam_le (r : Fin (m + 1)) : lam r ≤ z * q r := by
    rw [lam_eq]
    exact tanh_le_self (mul_nonneg z0 (q_nonneg r))
  have lean : IsLean (coinAgent α) (failedRun m) lam := by
    refine ⟨lam_nonneg, fun r => ?_, fun r => ?_⟩
    · calc lam r ≤ z * q r := lam_le r
        _ ≤ z * 1 := mul_le_mul_of_nonneg_left (q_le r) z0
        _ ≤ 1 / 4 := by linarith
    · rw [take]
      rcases eq_or_ne r 0 with rfl | ne
      · rw [lam_eq, q_zero]
        simp only [mul_zero, Real.tanh_zero, zero_mul]
        linarith [(hα 0).2]
      · have h := (le_div_iff₀ (hα r).1).mp (room r (Fin.pos_iff_ne_zero.mpr ne))
        calc lam r * α r ≤ z * 1 * α r := mul_le_mul_of_nonneg_right
              ((lam_le r).trans (mul_le_mul_of_nonneg_left (q_le r) z0)) (hα r).1.le
          _ ≤ _ := by
              rw [hz]
              nlinarith [mul_pos hε (hα r).1]
  -- the two blames
  have score (x : Fin m → Bool) : weighted q (List.ofFn (Fin.cons true x : Fin (m + 1) → Bool)) =
      ∑ i : Fin m, q i.succ * boolSign (x i) := by
    rw [weighted_ofFn, Fin.sum_univ_succ, q_zero, zero_mul, zero_add]
    simp only [Fin.cons_succ]
  have plain : rerunBlame (coinAgent α) (signWins q) (failedRun m) 0 true = ∑ x : Fin m → Bool,
      (1 / 2) ^ m * signWins q (List.ofFn (Fin.cons true x : Fin (m + 1) → Bool)) := by
    have h := value_leanRows_coinAgent (α := α) 0 (signWins q)
    rw [leanRows_zero] at h
    rw [rerunBlame, start]
    refine h.trans (Finset.sum_congr rfl fun x _ => ?_)
    simp
  have leaning : blame (leanLaw hK dir lean) (twoPart (failedRun m)) (signWins q) (failedRun m) 0
      true = ∑ x : Fin m → Bool,
        (∏ i : Fin m, 1 / 2 * (1 + Real.tanh (z * q i.succ) * boolSign (x i))) *
          signWins q (List.ofFn (Fin.cons true x : Fin (m + 1) → Bool)) := by
    rw [blame_leanLaw hK dir lean pos _ (by simp [failedRun]), start]
    refine (value_leanRows_coinAgent (α := α) lam (signWins q)).trans
      (Finset.sum_congr rfl fun x _ => ?_)
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [show lam (i + 1) = Real.tanh (z * q i.succ) from lam_eq i.succ]
  have gain := tilted_gain unit z0
    (G := fun x => signWins q (List.ofFn (Fin.cons true x : Fin (m + 1) → Bool)))
    (fun x h => by
      rw [signWins, ite_eq_left]
      rw [score]
      exact .inl h)
    (fun x h => by
      rw [signWins, ite_eq_right]
      rw [score]
      rintro (h' | ⟨h', _⟩) <;> linarith)
    (fun x h => by
      have opposite : ∑ i : Fin m, q i.succ * boolSign (!x i) = 0 := by
        simp only [boolSign_not, mul_neg, Finset.sum_neg_distrib, h, neg_zero]
      simp only [signWins, score, h, opposite, lt_irrefl, false_or, true_and]
      have second (x : Fin m → Bool) :
          (List.ofFn (Fin.cons true x : Fin (m + 1) → Bool)).getD 1 false = x ⟨0, hm unit⟩ := by
        rw [List.ofFn_cons, List.getD_cons_succ, List.getD_eq_getElem _ _ (by simpa using hm unit),
          List.getElem_ofFn]
      simp only [second]
      cases x ⟨0, hm unit⟩ <;> simp)
  rw [← plain, ← leaning] at gain
  have far : 2 * ε < |rerunBlame (coinAgent α) (signWins q) (failedRun m) 0 true -
      blame (leanLaw hK dir lean) (twoPart (failedRun m)) (signWins q) (failedRun m) 0 true| := by
    have root : √(2 : ℝ) < 141422 / 100000 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have root0 : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr two_pos
    have hz1 : z ≤ 146 / 600 := by
      rw [hz]
      linarith
    have exp : 97039 / 100000 ≤ Real.exp (-(z ^ 2 / 2)) := by
      have h := Real.add_one_le_exp (-(z ^ 2 / 2))
      nlinarith
    have big : 2 * ε < z * Real.exp (-(z ^ 2 / 2)) / (2 * √2) := by
      rw [lt_div_iff₀ (by positivity)]
      calc 2 * ε * (2 * √2) < 2 * ε * (2 * (141422 / 100000)) := by gcongr
        _ ≤ z * (97039 / 100000) := by
            rw [hz]
            linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left exp z0
    rw [abs_sub_comm]
    exact big.trans_le (gain.trans (le_abs_self _))
  have good := right (isSampler_leanLaw hK dir (isLean_zero hK (failedRun m)))
  rw [blame_leanLaw_zero hK dir pos _ (by simp [failedRun])] at good
  let _ : MeasurableSpace ι := ⊤
  have : DiscreteMeasurableSpace ι := ⟨fun _ => trivial⟩
  have told := ofReal_testingCost_le_lean hK dir lean far hδ hM good
    (right (isSampler_leanLaw hK dir lean))
  have factor : 0 ≤ L / (21 * ε ^ 2) := by positivity
  simp only [take] at told
  calc ENNReal.ofReal (testingCost δ / (21 * ε ^ 2)) * leastPrice c (fun w => (menu w).brings α) ρ
      = ENNReal.ofReal (L / (21 * ε ^ 2)) * ENNReal.ofReal (testingCost δ) := by
        rw [← eq, ← ENNReal.ofReal_mul (div_nonneg (testingCost_pos hδ).le (by positivity)),
          ← ENNReal.ofReal_mul factor]
        congr 1
        ring
    _ ≤ _ := mul_le_mul_right told _
    _ ≤ _ := (lintegral_const_mul_le _ _).trans
        (lintegral_mono fun x => lintegral_const_mul_le _ _)
    _ ≤ _ := lintegral_mono fun x => lintegral_mono fun ω => by
        rw [pays, Finset.mul_sum]
        refine Finset.sum_le_sum fun w _ => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul factor]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have mean (r : Fin (m + 1)) := (menu w).brings_nonneg (α := α)
          (fun r => ⟨(hα r).1.le, (hα r).2.le⟩) r
        have each (r : Fin (m + 1)) :
            61 / 100 * (lam r ^ 2 * (α r / (1 - α r))) * (menu w).brings α r ≤
              61 / 100 * z ^ 2 / L * (y r * (menu w).brings α r) := by
          have h : lam r ^ 2 * (α r / (1 - α r)) ≤ z ^ 2 / L * y r := by
            have odds : 0 ≤ α r / (1 - α r) :=
              div_nonneg (hα r).1.le (by linarith [(hα r).2])
            calc lam r ^ 2 * (α r / (1 - α r)) ≤ (z * q r) ^ 2 * (α r / (1 - α r)) :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (lam_nonneg r) (lam_le r) 2) odds
              _ = z ^ 2 / L * (y r * (ρ r * (α r / (1 - α r)))) := by
                  rw [mul_pow, q_sq]
                  ring
              _ ≤ z ^ 2 / L * (y r * 1) := by
                  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (val.1 r))
                    (by positivity)
                  simp only [hρ]
                  split_ifs
                  · have h1 : 1 - α r ≠ 0 := by linarith [(hα r).2]
                    have h2 := (hα r).1.ne'
                    refine le_of_eq ?_
                    field_simp
                  · simp
              _ = _ := by ring
          calc _ ≤ 61 / 100 * (z ^ 2 / L * y r) * (menu w).brings α r :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) (mean r)
            _ = _ := by ring
        have sum : ∑ r : Fin (m + 1), 61 / 100 * (lam r ^ 2 * (α r / (1 - α r))) *
            (menu w).brings α r ≤ 61 / 100 * z ^ 2 / L * c w :=
          calc _ ≤ ∑ r, 61 / 100 * z ^ 2 / L * (y r * (menu w).brings α r) :=
                Finset.sum_le_sum fun r _ => each r
            _ = 61 / 100 * z ^ 2 / L * ∑ r, y r * (menu w).brings α r := (Finset.mul_sum _ _ _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_left (val.2 w) (by positivity)
        calc _ ≤ L / (21 * ε ^ 2) * (61 / 100 * z ^ 2 / L * c w) :=
              mul_le_mul_of_nonneg_left sum factor
          _ = 61 / 100 * (146 / 25) ^ 2 / 21 * c w := by
              rw [hz]
              field_simp
          _ ≤ 1 * c w := mul_le_mul_of_nonneg_right (by norm_num) (hc w).le
          _ = c w := one_mul _

end WhichStep.Replay
