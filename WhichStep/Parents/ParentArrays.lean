module

public import WhichStep.Parents.ParentArrayReduction
public import WhichStep.Parents.ParentArrayStage
public import WhichStep.Parents.ParentRates

/-! # Grouped arrays give the least number of reads for all parameters

`groupedArrays`: for `δ ≤ 1/4` the least number of reads that finds all functional parents is
`C + r log d` up to universal constants. Here `C = arrayCost I r γ δ` is the least number of rows in
a list of arrays that shows most patterns on most sets of `r` columns.

The lower half is `grouped_lower`. For the upper half write `D = log(1/δ)`.

* If `C ≥ 2^r D / (16 γ)`, then the search with exploration is good enough (`grouped_upper`).
* Otherwise `γ > 1/2`, and a list with `C` rows misses a given parent with probability at most
  `δ^(1/4)` (`list_bound`). If `r ≤ δ^(-12)`, then 64 lists find all parents (`recovers_few`).
* If `r > δ^(-12)`, a union bound over the parents would be too expensive. The search first makes
  `4 · 2^r` attempts with exploration. Then only few units have `δ^(-12)` or more exceptions
  (`first_attempts`). It reads 12 lists and explores each open pair of rows from both ends. Then
  fewer than `δ^(-12)` parents are missing (`middle_lists`), and 64 more lists find them
  (`last_lists`). The error adds up to at most `δ` (`recovers_many`).
-/

@[expose] public section

namespace WhichStep.Parents

open Finset Basic.Probability

universe u v w

/-! ### Constants -/

section Constants

variable {δ : ℝ}

private theorem root_pow_four (hδ : 0 ≤ δ) : (δ ^ (1 / 4 : ℝ)) ^ 4 = δ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hδ]
  norm_num

/-- `δ log(1/δ)² ≤ 1`. -/
private theorem mul_sq_log_le (hδ : 0 < δ) (h1 : δ ≤ 1) : δ * Real.log (1 / δ) ^ 2 ≤ 1 := by
  set D := Real.log (1 / δ) with hD
  have D0 : 0 ≤ D := Real.log_nonneg ((one_le_div hδ).mpr h1)
  have e : Real.exp (D / 2) ^ 2 = 1 / δ := by
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (D / 2) = D by push_cast; ring,
      Real.exp_log (by positivity)]
  have root : D ≤ Real.exp (D / 2) := by
    have h := Real.exp_one_mul_le_exp (x := D / 2)
    nlinarith [Real.exp_one_gt_d9]
  have sq : D ^ 2 ≤ 1 / δ := e ▸ pow_le_pow_left₀ D0 root 2
  calc δ * D ^ 2 ≤ δ * (1 / δ) := mul_le_mul_of_nonneg_left sq hδ.le
    _ = 1 := mul_one_div_cancel hδ.ne'

end Constants

section Hard

variable {I : Type u} [Fintype I] [DecidableEq I] {Y : Type v} [DecidableEq Y] [Nonempty Y]
  {U : Type w} [Fintype U] {F : U → (I → Bool) → Y} {w : U → ℝ} {S R : Finset I}
  {r b L n : ℕ} {γ δ : ℝ} {M : Fin n → Finset (I → Bool)}

omit [DecidableEq I] in
/-- **A short list misses a given parent with probability at most `δ^(1/4)`.** By `mean_missing_le`
the square of this probability is at most the left side. If the list has at most
`2^r log(1/δ) / (16 γ)` rows, then the factor for small arrays is at most `δ^(-1/4)`. -/
theorem list_bound (h0 : 0 < γ) (hδ : 0 < δ) (h4 : δ ≤ 1 / 4)
    (miss : arrayMiss r γ M ≤ δ / (1 - δ))
    (few : 16 * ((∑ j, #(M j) : ℕ) : ℝ) ≤ 2 ^ r * Real.log (1 / δ) / γ) :
    arrayMiss r γ M * Real.exp (4 * γ * (∑ j, #(M j) : ℕ) / 2 ^ r) ≤ (δ ^ (1 / 4 : ℝ)) ^ 2 := by
  set D := Real.log (1 / δ) with hD
  have two := Real.log_two_gt_d9
  have l := two_log_two_le hδ h4
  have e : Real.exp (-D) = δ := by
    rw [hD, one_div, Real.log_inv, neg_neg, Real.exp_log hδ]
  have small : 4 * γ * (∑ j, #(M j) : ℕ) / 2 ^ r ≤ D / 4 := by
    rw [le_div_iff₀ h0] at few
    rw [div_le_iff₀ (by positivity)]
    linarith
  have quarter : 4 / 3 ≤ Real.exp (D / 4) := by
    have := Real.add_one_le_exp (D / 4)
    linarith
  calc _ ≤ 4 / 3 * δ * Real.exp (D / 4) :=
        mul_le_mul (miss.trans (odds_le hδ h4)) (Real.exp_le_exp.mpr small)
          (Real.exp_pos _).le (by positivity)
    _ ≤ Real.exp (D / 4) * Real.exp (-D) * Real.exp (D / 4) := by
        rw [e]
        gcongr
    _ = _ := by
        rw [Real.rpow_def_of_pos hδ, ← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]
        congr 1
        rw [hD, one_div, Real.log_inv]
        push_cast
        ring

/-- **The last lists.** After 64 lists some parent is missing with probability at most `δ^16` for
each parent that was missing before. -/
theorem last_lists (bits : Fintype.card I ≤ 2 ^ b) (law : IsProbVec w)
    (signal : ParentSignal F w S γ) (h0 : 0 < γ) (h1 : γ ≤ 1) (hδ : 0 < δ) (h4 : δ ≤ 1 / 4)
    (size : #S ≤ r) (hd : r ≤ Fintype.card I) (miss : arrayMiss r γ M ≤ δ / (1 - δ))
    (few : 16 * ((∑ j, #(M j) : ℕ) : ℝ) ≤ 2 ^ r * Real.log (1 / δ) / γ) (known : R ⊆ S) :
    ((arrayStage Y r b 0 M).iterate 64).mean F w (fun R' => if R' = S then 0 else 1) R ≤
      δ ^ 16 * #(S \ R) := by
  have keep := keeps_arrayStage (b := b) (L := 0) (M := M) bits signal size
  have q0 : 0 ≤ δ ^ (1 / 4 : ℝ) := Real.rpow_nonneg hδ.le _
  have rounds := Stage.iterate_mean_le law keep (φ := fun R' => (#(S \ R') : ℝ)) q0
    (fun R known => mean_missing_le (L := 0) bits law signal h0.le h1 size hd q0
      (list_bound h0 hδ h4 miss few) known) 64 known
  have power : (δ ^ (1 / 4 : ℝ)) ^ 64 = δ ^ 16 := by
    rw [show 64 = 4 * 16 by norm_num, pow_mul, root_pow_four hδ.le]
  rw [power] at rounds
  refine (Stage.mean_mono _ law fun k z pos => ?_).trans rounds
  have sub := keep.iterate 64 k R z known pos
  split_ifs with h
  · exact Nat.cast_nonneg _
  · have : 0 < #(S \ (((arrayStage Y r b 0 M).iterate 64).tree k R).run (unitAnswers F z)) :=
      card_pos.mpr (sdiff_nonempty.mpr fun h' => h (sub.antisymm h'))
    exact_mod_cast this

/-- The level of exceptions in the proof: `δ^(-12)` of the `2^|S|` settings of the inputs in `S`. -/
noncomputable def exceptionLevel (δ : ℝ) (S : Finset I) : ℝ := (1 / δ) ^ 12 / 2 ^ #S

omit [Fintype I] [DecidableEq I] in
theorem exceptionLevel_mul (δ : ℝ) (S : Finset I) : exceptionLevel δ S * 2 ^ #S = (1 / δ) ^ 12 :=
  div_mul_cancel₀ _ (by positivity)

/-- **Twelve lists with probes.** Suppose the mass of units with at least `δ^(-12)` exceptions is
at most `3 log(1/δ) δ^6`, and each list has at least `e r log(192 r/δ)` probes. Then after 12 lists
at least `δ^(-12)` parents are missing with probability at most `δ/4`. -/
theorem middle_lists (bits : Fintype.card I ≤ 2 ^ b) (law : IsProbVec w)
    (signal : ParentSignal F w S γ) (h0 : 1 / 2 ≤ γ) (h1 : γ ≤ 1) (hδ : 0 < δ) (h4 : δ ≤ 1 / 4)
    (size : #S ≤ r) (hd : r ≤ Fintype.card I) (miss : arrayMiss r γ M ≤ δ / (1 - δ))
    (few : 16 * ((∑ j, #(M j) : ℕ) : ℝ) ≤ 2 ^ r * Real.log (1 / δ) / γ)
    (enough : Real.exp 1 * r * Real.log (r / (δ / 192)) ≤ L) (known : R ⊆ S)
    (rare : unsettledMass F w (exceptionLevel δ S) R ≤ 3 * Real.log (1 / δ) * δ ^ 6) :
    ((arrayStage Y r b L M).iterate 12).mean F w (crowded ((1 / δ) ^ 12) S) R ≤ δ / 4 := by
  set D := Real.log (1 / δ) with hD
  set β := exceptionLevel δ S with hβ
  have β0 : 0 < β := div_pos (by positivity) (by positivity)
  have γ0 : 0 < γ := by linarith
  have q0 : 0 ≤ δ ^ (1 / 4 : ℝ) := Real.rpow_nonneg hδ.le _
  have q1 : δ ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hδ.le (by linarith) (by norm_num)
  have D0 : 0 ≤ D := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  have p : (0 : ℝ) < 2 ^ r := by positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 4 / 3 * (∑ j, #(M j) : ℕ) / 2 ^ r := ⟨_, rfl⟩
  have c0 : 0 ≤ c := hc ▸ div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) p.le
  have cD : c ≤ D / 6 := by
    rw [hc, div_le_iff₀ p]
    have : 2 ^ r * D / γ ≤ 2 * (2 ^ r * D) := by
      rw [div_le_iff₀ γ0]
      nlinarith [mul_nonneg p.le D0]
    linarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 3 * D * δ ^ 6 := ⟨_, rfl⟩
  have ε0 : 0 ≤ ε := hε ▸ mul_nonneg (mul_nonneg (by norm_num) D0) (pow_nonneg hδ.le 6)
  rw [← hε] at rare
  have keepS := keeps_arrayStage (b := b) (L := L) (M := M) bits signal size
  have keep : (arrayStage Y r b L M).Keeps F w fun R => R ⊆ S ∧ unsettledMass F w β R ≤ ε := by
    refine fun k R z hR pos => ⟨keepS k R z hR.1 pos, (unsettledMass_anti law ?_).trans hR.2⟩
    exact (costs_arrayStage (M := M) (L := L) bits k R (unitAnswers F z)
      ((card_le_card hR.1).trans size)).1
  have drop (R : Finset I) (hR : R ⊆ S ∧ unsettledMass F w β R ≤ ε) :
      (arrayStage Y r b L M).mean F w (crowded ((1 / δ) ^ 12) S) R ≤
        δ ^ (1 / 4 : ℝ) * crowded ((1 / δ) ^ 12) S R + (c * ε + δ / 192) := by
    have h := mean_crowded_le (L := L) (M := M) (β := β) (Y := Y) bits law signal γ0.le h1 size hd
      q0 (list_bound γ0 hδ h4 miss few) (show 0 < δ / 192 by positivity) enough β0 hR.1
    rw [hβ, exceptionLevel_mul, ← hc] at h
    refine h.trans (add_le_add_right (add_le_add_left ?_ _) _)
    exact mul_le_mul_of_nonneg_left hR.2 c0
  have rounds := Stage.iterate_mean_le_add law keep q0 q1
    (add_nonneg (mul_nonneg c0 ε0) (div_nonneg hδ.le (by norm_num))) drop 12 ⟨known, rare⟩
  have power : (δ ^ (1 / 4 : ℝ)) ^ 12 = δ ^ 3 := by
    rw [show 12 = 4 * 3 by norm_num, pow_mul, root_pow_four hδ.le]
  rw [power] at rounds
  refine rounds.trans ?_
  have top : crowded ((1 / δ) ^ 12) S R ≤ 1 := by
    unfold crowded
    split_ifs <;> norm_num
  have cube : δ ^ 3 ≤ δ / 16 := by nlinarith [sq_nonneg δ, mul_pos hδ hδ]
  have fifth : c * ε ≤ δ / 512 := by
    have sq := mul_sq_log_le hδ (by linarith)
    rw [← hD] at sq
    have four : δ ^ 4 ≤ 1 / 256 := by
      calc δ ^ 4 ≤ (1 / 4) ^ 4 := pow_le_pow_left₀ hδ.le h4 4
        _ = 1 / 256 := by norm_num
    calc c * ε ≤ D / 6 * ε := mul_le_mul_of_nonneg_right cD ε0
      _ = 1 / 2 * δ * (δ * D ^ 2) * δ ^ 4 := by rw [hε]; ring
      _ ≤ 1 / 2 * δ * 1 * (1 / 256) := by gcongr
      _ = δ / 512 := by ring
  have first : δ ^ 3 * crowded ((1 / δ) ^ 12) S R ≤ δ / 16 :=
    (mul_le_of_le_one_right (by positivity) top).trans cube
  push_cast
  linarith

open Classical in
/-- The indicator that the mass of units with at least `δ^(-12)` exceptions is larger than
`3 log(1/δ) δ^6`. -/
noncomputable def frequent (F : U → (I → Bool) → Y) (w : U → ℝ) (δ : ℝ) (S R : Finset I) : ℝ :=
  if 3 * Real.log (1 / δ) * δ ^ 6 < unsettledMass F w (exceptionLevel δ S) R then 1 else 0

omit [Nonempty Y] in
/-- **The attempts.** Let `(3/4) log(1/δ) ≤ 2^r`. After `4 · 2^r` attempts with exploration the mass
of units with at least `δ^(-12)` exceptions is larger than `3 log(1/δ) δ^6` with probability at
most `δ/4`. -/
theorem first_attempts (bits : Fintype.card I ≤ 2 ^ b) (law : IsProbVec w)
    (signal : ParentSignal F w S γ) (hδ : 0 < δ) (h4 : δ ≤ 1 / 4) (size : #S ≤ r)
    (enough : EnoughProbes r L (1 / 4)) (large : 3 / 4 * Real.log (1 / δ) ≤ 2 ^ r) :
    ((exploreStage I Y r b L).iterate (4 * 2 ^ r)).mean F w (frequent F w δ S) ∅ ≤ δ / 4 := by
  set D := Real.log (1 / δ) with hD
  have D0 : 0 ≤ D := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  have p : (0 : ℝ) < 2 ^ r := by positivity
  let c : ℝ := 3 / 4 * D / 2 ^ r
  have c1 : c ≤ 1 := (div_le_one p).mpr large
  have root : √(exceptionLevel δ S / 2 ^ #S) = (1 / δ) ^ 6 / 2 ^ #S := by
    rw [exceptionLevel, div_div, ← sq, show (1 / δ) ^ 12 = ((1 / δ) ^ 6) ^ 2 by ring, ← div_pow]
    exact Real.sqrt_sq (by positivity)
  have step : c ≤ 1 / 4 * √(exceptionLevel δ S / 2 ^ #S) * (3 * D * δ ^ 6) := by
    rw [root]
    have one : (1 / δ) ^ 6 * δ ^ 6 = 1 := by rw [← mul_pow, one_div_mul_cancel hδ.ne', one_pow]
    calc c ≤ 3 / 4 * D / 2 ^ #S := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by norm_num) size)
      _ = 3 / 4 * D / 2 ^ #S * ((1 / δ) ^ 6 * δ ^ 6) := by rw [one, mul_one]
      _ = _ := by ring
  have h := mean_unsettled_le (L := L) (Y := Y) bits law signal size enough
    (show 0 < exceptionLevel δ S from div_pos (by positivity) (by positivity))
    (show 0 ≤ 3 * D * δ ^ 6 by positivity) c1 step (4 * 2 ^ r)
  refine h.trans ?_
  have e : Real.exp (-D) = δ := by
    rw [hD, one_div, Real.log_inv, neg_neg, Real.exp_log hδ]
  have small : (1 - c) ^ (4 * 2 ^ r) ≤ δ ^ 3 := by
    calc (1 - c) ^ (4 * 2 ^ r) ≤ Real.exp (-c) ^ (4 * 2 ^ r) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-c)]) _
      _ = Real.exp (-D) ^ 3 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
          congr 1
          simp only [c]
          push_cast
          field_simp
      _ = δ ^ 3 := by rw [e]
  nlinarith [sq_nonneg δ, mul_pos hδ hδ]

/-- After the last lists some parent is missing with probability at most `δ^4`, unless at least
`δ^(-12)` parents were missing before. -/
theorem last_lists_crowded (bits : Fintype.card I ≤ 2 ^ b) (law : IsProbVec w)
    (signal : ParentSignal F w S γ) (h0 : 0 < γ) (h1 : γ ≤ 1) (hδ : 0 < δ) (h4 : δ ≤ 1 / 4)
    (size : #S ≤ r) (hd : r ≤ Fintype.card I) (miss : arrayMiss r γ M ≤ δ / (1 - δ))
    (few : 16 * ((∑ j, #(M j) : ℕ) : ℝ) ≤ 2 ^ r * Real.log (1 / δ) / γ) (known : R ⊆ S) :
    ((arrayStage Y r b 0 M).iterate 64).mean F w (fun R' => if R' = S then 0 else 1) R ≤
      crowded ((1 / δ) ^ 12) S R + δ ^ 4 := by
  by_cases many : (1 / δ) ^ 12 ≤ (#(S \ R) : ℝ)
  · rw [show crowded ((1 / δ) ^ 12) S R = 1 from ite_eq_left many]
    refine le_trans (Stage.mean_mono (ψ := fun _ => 1) _ law fun k z _ => ?_)
      ((Stage.mean_const _ law 1 R).trans_le (le_add_of_nonneg_right (pow_nonneg hδ.le 4)))
    split_ifs <;> norm_num
  · rw [show crowded ((1 / δ) ^ 12) S R = 0 from ite_eq_right many, zero_add]
    have one : δ ^ 12 * (1 / δ) ^ 12 = 1 := by
      rw [← mul_pow, mul_one_div_cancel hδ.ne', one_pow]
    calc _ ≤ δ ^ 16 * (#(S \ R) : ℝ) :=
          last_lists bits law signal h0 h1 hδ h4 size hd miss few known
      _ ≤ δ ^ 16 * (1 / δ) ^ 12 :=
          mul_le_mul_of_nonneg_left (not_le.mp many).le (pow_nonneg hδ.le 16)
      _ = δ ^ 4 * (δ ^ 12 * (1 / δ) ^ 12) := by ring
      _ = δ ^ 4 := by rw [one, mul_one]

/-- Twelve lists with probes and 64 lists without probes find all parents except with probability
`δ/4 + δ^4`, if units with many exceptions are rare at the start. -/
theorem all_lists (bits : Fintype.card I ≤ 2 ^ b) (law : IsProbVec w)
    (signal : ParentSignal F w S γ) (h0 : 1 / 2 ≤ γ) (h1 : γ ≤ 1) (hδ : 0 < δ) (h4 : δ ≤ 1 / 4)
    (size : #S ≤ r) (hd : r ≤ Fintype.card I) (miss : arrayMiss r γ M ≤ δ / (1 - δ))
    (few : 16 * ((∑ j, #(M j) : ℕ) : ℝ) ≤ 2 ^ r * Real.log (1 / δ) / γ)
    (enough : Real.exp 1 * r * Real.log (r / (δ / 192)) ≤ L) (known : R ⊆ S) :
    (((arrayStage Y r b L M).iterate 12).comp ((arrayStage Y r b 0 M).iterate 64)).mean F w
      (fun R' => if R' = S then 0 else 1) R ≤ frequent F w δ S R + (δ / 4 + δ ^ 4) := by
  have keep := (keeps_arrayStage (b := b) (L := L) (M := M) bits signal size).iterate 12
  have h := Stage.mean_comp_le law keep (fun R known => last_lists_crowded (Y := Y) bits law signal
    (by linarith) h1 hδ h4 size hd miss few known) known
  refine h.trans ?_
  by_cases rare : 3 * Real.log (1 / δ) * δ ^ 6 < unsettledMass F w (exceptionLevel δ S) R
  · rw [show frequent F w δ S R = 1 from ite_eq_left rare]
    refine add_le_add (le_trans (Stage.mean_mono (ψ := fun _ => 1) _ law fun k z _ => ?_)
      (Stage.mean_const _ law 1 R).le) (le_add_of_nonneg_left (div_nonneg hδ.le (by norm_num)))
    unfold crowded
    split_ifs <;> norm_num
  · rw [show frequent F w δ S R = 0 from ite_eq_right rare, zero_add]
    exact add_le_add_left (middle_lists bits law signal h0 h1 hδ h4 size hd miss few enough known
      (not_lt.mp rare)) _

end Hard

/-! ### Two procedures -/

section Procedures

variable {I : Type u} [Fintype I] [DecidableEq I] {Y : Type v} [Nonempty Y] {r b L n : ℕ}
  {γ δ : ℝ} {M : Fin n → Finset (I → Bool)}

/-- **Few parents.** If `r ≤ δ^(-12)`, then 64 lists find all parents with error at most `δ`. -/
theorem recovers_few (bits : Fintype.card I ≤ 2 ^ b) (h0 : 0 < γ) (h1 : γ ≤ 1) (hδ : 0 < δ)
    (h4 : δ ≤ 1 / 4) (hd : r ≤ Fintype.card I) (miss : arrayMiss r γ M ≤ δ / (1 - δ))
    (few : 16 * ((∑ j, #(M j) : ℕ) : ℝ) ≤ 2 ^ r * Real.log (1 / δ) / γ)
    (small : (r : ℝ) ≤ (1 / δ) ^ 12) :
    Recovers I Y r γ δ (64 * ∑ j, #(M j) + b * r) := by
  classical
  refine Stage.recovers ((arrayStage Y r b 0 M).iterate 64)
    ((costs_arrayStage (L := 0) (M := M) bits).iterate 64) fun {U} _ F w S law signal size => ?_
  refine (last_lists bits law signal h0 h1 hδ h4 size hd miss few (empty_subset S)).trans ?_
  have one : δ ^ 12 * (1 / δ) ^ 12 = 1 := by rw [← mul_pow, mul_one_div_cancel hδ.ne', one_pow]
  have card : (#(S \ ∅) : ℝ) ≤ (1 / δ) ^ 12 := by
    rw [sdiff_empty]
    exact (Nat.cast_le.mpr size).trans small
  calc δ ^ 16 * (#(S \ ∅) : ℝ) ≤ δ ^ 16 * (1 / δ) ^ 12 :=
        mul_le_mul_of_nonneg_left card (by positivity)
    _ = δ ^ 4 * (δ ^ 12 * (1 / δ) ^ 12) := by ring
    _ = δ * δ ^ 3 := by rw [one]; ring
    _ ≤ δ := mul_le_of_le_one_right hδ.le (pow_le_one₀ hδ.le (by linarith))

/-- **Many parents.** The search makes `4 · 2^r` attempts with exploration, then reads 12 lists and
explores every open pair from both ends with `L` probes, and then reads 64 lists without probes. If
each list has `C` rows, it makes at most `8 · 2^r + 76 C + (b + 2 L) r` reads. -/
theorem recovers_many (bits : Fintype.card I ≤ 2 ^ b) (h0 : 1 / 2 ≤ γ) (h1 : γ ≤ 1) (hδ : 0 < δ)
    (h4 : δ ≤ 1 / 4) (hd : r ≤ Fintype.card I) (miss : arrayMiss r γ M ≤ δ / (1 - δ))
    (few : 16 * ((∑ j, #(M j) : ℕ) : ℝ) ≤ 2 ^ r * Real.log (1 / δ) / γ)
    (large : 3 / 4 * Real.log (1 / δ) ≤ 2 ^ r) (enough : EnoughProbes r L (1 / 4))
    (enough' : Real.exp 1 * r * Real.log (r / (δ / 192)) ≤ L) :
    Recovers I Y r γ δ (8 * 2 ^ r + 76 * ∑ j, #(M j) + (b + 2 * L) * r) := by
  classical
  have costA : ((exploreStage I Y r b L).iterate (4 * 2 ^ r)).Costs r (b + 2 * L)
      (4 * 2 ^ r * 2) := ((costs_exploreStage bits L).mono (by omega) le_rfl).iterate _
  have costB : ((arrayStage Y r b L M).iterate 12).Costs r (b + 2 * L) (12 * ∑ j, #(M j)) :=
    (costs_arrayStage bits).iterate _
  have costC : ((arrayStage Y r b 0 M).iterate 64).Costs r (b + 2 * L) (64 * ∑ j, #(M j)) :=
    ((costs_arrayStage bits).mono (by omega) le_rfl).iterate _
  have h := Stage.recovers _ (γ := γ) (δ := δ) (costA.comp (costB.comp costC))
    fun {U} _ F w S law signal size => by
      have keep := (keeps_exploreStage (F := F) (w := w) (b := b) bits signal size L).iterate
        (4 * 2 ^ r)
      have start := first_attempts (Y := Y) bits law signal hδ h4 size enough large
      have rest := Stage.mean_comp_le law keep (fun R known => all_lists (Y := Y) bits law signal
        h0 h1 hδ h4 size hd miss few enough' known) (empty_subset S)
      have fourth : δ ^ 4 ≤ δ / 64 := by
        calc δ ^ 4 = δ * δ ^ 3 := by ring
          _ ≤ δ * (1 / 4) ^ 3 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le h4 3) hδ.le
          _ = δ / 64 := by ring
      refine rest.trans ((add_le_add_left start _).trans ?_)
      linarith
  have eq : 4 * 2 ^ r * 2 + (12 * ∑ j, #(M j) + 64 * ∑ j, #(M j)) + (b + 2 * L) * r =
      8 * 2 ^ r + 76 * ∑ j, #(M j) + (b + 2 * L) * r := by ring
  rwa [eq] at h

end Procedures

/-! ### The theorem -/

private theorem clog_two_le {d : ℕ} (hd : 1 ≤ d) : (Nat.clog 2 d : ℝ) ≤ 3 / 2 * Real.log d + 1 := by
  have l : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have two := Real.log_two_gt_d9
  have pos : 0 ≤ Real.logb (2 : ℕ) d := div_nonneg l (by push_cast; linarith)
  rw [← Real.natCeil_logb_natCast]
  refine (Nat.ceil_lt_add_one pos).le.trans (add_le_add_left ?_ 1)
  rw [Real.logb, div_le_iff₀ (by push_cast; linarith)]
  push_cast
  nlinarith

variable {I : Type u} [Fintype I] [DecidableEq I] {Y : Type v} {r : ℕ} {γ δ : ℝ}

/-- **The upper half for grouped arrays.** The least number of reads is at most
`340 (arrayCost + r log d)`. -/
theorem grouped_upper_all [Nontrivial Y] (hr : 1 ≤ r) (hd : r ≤ Fintype.card I) (h0 : 0 < γ)
    (h1 : γ ≤ 1) (hδ : 0 < δ) (h4 : δ ≤ 1 / 4) :
    leastReads I Y r γ δ ≤ 340 * (arrayCost I r γ δ + r * Real.log (Fintype.card I)) := by
  have d1 : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast hr.trans hd
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have rlog : 0 ≤ r * Real.log (Fintype.card I) :=
    mul_nonneg (by linarith) (Real.log_nonneg d1)
  have C0 : (0 : ℝ) ≤ arrayCost I r γ δ := Nat.cast_nonneg _
  by_cases many : 2 ^ r * Real.log (1 / δ) / γ ≤ 16 * arrayCost I r γ δ
  · have := grouped_upper (Y := Y) (by norm_num) hr hd h0 h1 hδ h4 many
    linarith
  have half : 1 / 2 ≤ γ := by
    by_contra small
    have := rate_le_arrayCost hd h0 (not_le.mp small).le hδ h4
    linarith
  obtain ⟨n, M, total, miss⟩ := exists_arrays (I := I) hd h0 hδ (by linarith)
  have few : 16 * ((∑ j, #(M j) : ℕ) : ℝ) ≤ 2 ^ r * Real.log (1 / δ) / γ := by
    rw [total]
    exact (not_le.mp many).le
  let b := Nat.clog 2 (Fintype.card I)
  have bits : Fintype.card I ≤ 2 ^ b := Nat.le_pow_clog Nat.one_lt_two _
  have hb : (b : ℝ) ≤ 3 / 2 * Real.log (Fintype.card I) + 1 := clog_two_le (hr.trans hd)
  have cube2 : (2 : ℝ) ^ r ≤ 3 / 2 * arrayCost I r γ δ := by
    have low := (le_arrayCost (I := I) hd h0 h1 hδ (by linarith)).1
    have p : (0 : ℝ) < 2 ^ r := by positivity
    rw [div_le_iff₀ h0] at low
    have ρ := odds_le hδ h4
    nlinarith [mul_le_mul_of_nonneg_left h1 C0]
  have lin : (r : ℝ) ≤ 2 ^ r := by exact_mod_cast Nat.lt_two_pow_self.le
  have hbr := mul_le_mul_of_nonneg_right hb (show (0 : ℝ) ≤ r by linarith)
  by_cases small : (r : ℝ) ≤ (1 / δ) ^ 12
  · have h := leastReads_le (recovers_few (Y := Y) bits h0 h1 hδ h4 hd miss few small)
    rw [total] at h
    have h' : (leastReads I Y r γ δ : ℝ) ≤ 64 * arrayCost I r γ δ + b * r := by exact_mod_cast h
    linarith
  · have big := not_le.mp small
    have four : 4 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
    have inv : 1 / δ ≤ r := (le_self_pow₀ (by linarith) (by norm_num)).trans big.le
    have r192 : (192 : ℝ) ≤ r := by
      calc (192 : ℝ) ≤ 4 ^ 12 := by norm_num
        _ ≤ (1 / δ) ^ 12 := pow_le_pow_left₀ (by norm_num) four 12
        _ ≤ r := big.le
    let L := ⌈Real.exp 1 * r * Real.log (r / (δ / 192))⌉₊
    have e0 := Real.exp_pos 1
    have r0 : (0 : ℝ) < r := by linarith
    have enough' : Real.exp 1 * r * Real.log (r / (δ / 192)) ≤ L := Nat.le_ceil _
    have enough : EnoughProbes r L (1 / 4) := by
      refine Or.inr (le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_)
        (by positivity)) enough')
      exact div_le_div_of_nonneg_left r0.le (by positivity) (by linarith)
    have large : 3 / 4 * Real.log (1 / δ) ≤ 2 ^ r := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 / δ by positivity)
      linarith
    have hL : (L : ℝ) ≤ 3 * r ^ 2 + 1 := by
      have x : r / (δ / 192) ≤ (r : ℝ) ^ 3 := by
        calc r / (δ / 192) = 192 * (1 / δ) * r := by field_simp
          _ ≤ r * r * r := by gcongr
          _ = (r : ℝ) ^ 3 := by ring
      have log : Real.log (r / (δ / 192)) ≤ 3 * Real.log r := by
        refine (Real.log_le_log (by positivity) x).trans_eq ?_
        rw [Real.log_pow]
        norm_num
      have elog : Real.exp 1 * Real.log r ≤ r := by
        have h := Real.exp_one_mul_le_exp (x := Real.log r)
        rwa [Real.exp_log r0] at h
      have pos : 0 ≤ Real.log (r / (δ / 192)) := Real.log_nonneg (by
        rw [le_div_iff₀ (by positivity)]
        linarith)
      refine (Nat.ceil_lt_add_one (by positivity)).le.trans (add_le_add_left ?_ 1)
      calc Real.exp 1 * r * Real.log (r / (δ / 192))
          ≤ Real.exp 1 * r * (3 * Real.log r) := by gcongr
        _ = 3 * r * (Real.exp 1 * Real.log r) := by ring
        _ ≤ 3 * r * r := by gcongr
        _ = 3 * r ^ 2 := by ring
    have cube : (r : ℝ) ^ 3 ≤ 27 * 2 ^ r := by
      have three : 3 ≤ r := by
        have : (3 : ℝ) ≤ r := by linarith
        exact_mod_cast this
      have h : r ^ 3 ≤ 27 * 2 ^ r := (pow_le_pow_mul_choose three).trans
        (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow r 3))
      exact_mod_cast h
    have h := leastReads_le (recovers_many (Y := Y) bits half h1 hδ h4 hd miss few large enough
      enough')
    rw [total] at h
    have h' : (leastReads I Y r γ δ : ℝ) ≤
        8 * 2 ^ r + 76 * arrayCost I r γ δ + (b + 2 * L) * r := by exact_mod_cast h
    have hLr := mul_le_mul_of_nonneg_right hL r0.le
    calc (leastReads I Y r γ δ : ℝ) ≤ 8 * 2 ^ r + 76 * arrayCost I r γ δ + (b + 2 * L) * r := h'
      _ = 8 * 2 ^ r + 76 * arrayCost I r γ δ + b * r + 2 * (L * r) := by ring
      _ ≤ 8 * 2 ^ r + 76 * arrayCost I r γ δ +
          (3 / 2 * Real.log (Fintype.card I) + 1) * r + 2 * ((3 * r ^ 2 + 1) * r) := by linarith
      _ = 8 * 2 ^ r + 76 * arrayCost I r γ δ + 3 / 2 * (r * Real.log (Fintype.card I)) +
          3 * r + 6 * r ^ 3 := by ring
      _ ≤ _ := by linarith

/-- **Grouped arrays.** The least number of reads lies between `1/3` and `340` times
`arrayCost + r log d`. -/
theorem groupedArrays : GroupedArrays.{u, v} := by
  refine ⟨1 / 3, 340, by norm_num, by norm_num, fun I _ _ Y _ r γ δ hr hd h0 h1 hδ h4 => ⟨?_, ?_⟩⟩
  · have := grouped_lower (I := I) (Y := Y) hr hd h0 h1 hδ h4
    linarith
  · exact grouped_upper_all hr hd h0 h1 hδ h4

end WhichStep.Parents
