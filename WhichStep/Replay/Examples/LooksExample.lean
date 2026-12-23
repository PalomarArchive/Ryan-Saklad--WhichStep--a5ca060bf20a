module

public import WhichStep.Replay.LooksSweeps
public import WhichStep.Replay.RevivalCount

/-! # The cheapest mix of looks in a run with one rare token

After the change at step zero, fifty recorded tokens have probability `1 / 2` and one has
probability `1 / 100`. A sweep costs `5` and a single draw costs `1`.

* `cheapestMix` proves that the linear program charges `108` per copy, with two sweeps and
  `98` draws at the rare step. Sweeps alone cost `500` and draws alone cost `200` per copy
  in the same program (`sweepsOnly`, `drawsOnly`).
* `sweepsThenDraws` uses `370` sweeps and then enough draws for `185` copies. For outcomes
  in `[0, 1]` the estimate is within `0.1` of the blame with probability at least `0.95`.
  The mean cost lies between `20363.4` and `20363.5`.
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open MeasureTheory ProbabilityTheory Set
open Basic.Probability (binomialMass binomialMass_eq binomialMass_half binomialMass_nonneg
  sum_binomialMass sum_binomialMass_mul)
open Basic.Sequence (TokenKernel before)
open Basic.Feasibility
open Basic.Testing
open scoped ENNReal

universe u v

/-! ### The linear program -/

section Program

/-- The probabilities of the tokens in the example. After step `0` there is one step `rare` with
probability `1 / 100`, and all others have probability `1 / 2`. -/
structure IsLooksExample (α : Fin 52 → ℝ) (rare : Fin 52) : Prop where
  later : 0 < rare
  at_rare : α rare = 1 / 100
  common : ∀ r, 0 < r → r ≠ rare → α r = 1 / 2

/-- A sweep costs `5`, and a draw costs `1`. -/
def examplePrice : Option (Later (0 : Fin 52)) → ℝ := fun w => w.elim 5 fun _ => 1

/-- Per copy, every later step `r` needs `1 / α r` noises on average. -/
noncomputable def exampleNeed (α : Fin 52 → ℝ) : Fin 52 → ℝ := fun r => if 0 < r then 1 / α r else 0

/-- Two sweeps, and `98` draws at the rare step. -/
def exampleMix (rare : Fin 52) : Option (Later (0 : Fin 52)) → ℝ :=
  fun w => w.elim 2 fun r => if r.1 = rare then 98 else 0

/-- A noise is worth `4 / 50` at each of the fifty steps and `1` at the rare one. -/
noncomputable def exampleValue (rare : Fin 52) : Fin 52 → ℝ :=
  fun r => if r = rare then 1 else if 0 < r then 4 / 50 else 0

variable {α : Fin 52 → ℝ} {rare : Fin 52}

/-- A sum over the steps of the example. -/
theorem sum_example (later : 0 < rare) {φ : Fin 52 → ℝ} {x y : ℝ} (first : φ 0 = 0)
    (at_rare : φ rare = x) (common : ∀ r, 0 < r → r ≠ rare → φ r = y) :
    ∑ r, φ r = x + 50 * y := by
  have zero : (0 : Fin 52) ∈ Finset.univ.erase rare :=
    Finset.mem_erase.mpr ⟨later.ne, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rare), ← Finset.add_sum_erase _ _ zero, first,
    at_rare, zero_add, Finset.sum_congr rfl fun r hr => common r
      (Fin.pos_iff_ne_zero.mpr (Finset.ne_of_mem_erase hr))
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)), Finset.sum_const,
    Finset.card_erase_of_mem zero, Finset.card_erase_of_mem (Finset.mem_univ rare),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- A sum over the later steps. -/
theorem sum_later_example (later : 0 < rare) {φ : Fin 52 → ℝ} {x y : ℝ} (at_rare : φ rare = x)
    (common : ∀ r, 0 < r → r ≠ rare → φ r = y) :
    ∑ r : Later (0 : Fin 52), φ r = x + 50 * y := by
  have all : ∑ r : Later (0 : Fin 52), φ r = ∑ r, if 0 < r then φ r else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp) φ).symm
  rw [all]
  exact sum_example later (by simp) (by rw [ite_eq_left later, at_rare]) fun r h h' => by
    rw [ite_eq_left h, common r h h']

theorem exampleNeed_rare (h : IsLooksExample α rare) : exampleNeed α rare = 100 := by
  rw [exampleNeed, ite_eq_left h.later, h.at_rare]
  norm_num

theorem exampleNeed_common (h : IsLooksExample α rare) {r : Fin 52} (later : 0 < r)
    (ne : r ≠ rare) : exampleNeed α r = 2 := by
  rw [exampleNeed, ite_eq_left later, h.common r later ne]
  norm_num

/-- **108 instead of 200.** Two sweeps and `98` draws at the rare step bring enough for one copy.
They cost `2 * 5 + 98 = 108`. At the values `exampleValue` no look is worth more than its price, and
the noises for a copy are worth `108`. So no mix is cheaper. -/
theorem cheapestMix (h : IsLooksExample α rare) :
    IsMix (fun w => (sweepMenu 0 w).brings α) (exampleNeed α) (exampleMix rare) ∧
    ∑ w, examplePrice w * exampleMix rare w = 108 ∧
    IsValues examplePrice (fun w => (sweepMenu 0 w).brings α) (exampleValue rare) ∧
    ∑ r, exampleValue rare r * exampleNeed α r = 108 ∧
    leastPrice examplePrice (fun w => (sweepMenu 0 w).brings α) (exampleNeed α) = 108 := by
  have sweep (r : Fin 52) : (sweepMenu (0 : Fin 52) none).brings α r = if 0 < r then 1 else 0 :=
    Look.brings_sweep α 0 r
  have draw (i : Later (0 : Fin 52)) (r : Fin 52) :
      (sweepMenu (0 : Fin 52) (some i)).brings α r = if r = i then 1 else 0 :=
    Look.brings_draw α i r
  have mix : IsMix (fun w => (sweepMenu 0 w).brings α) (exampleNeed α) (exampleMix rare) := by
    refine ⟨fun w => ?_, fun r => ?_⟩
    · cases w with
      | none => exact zero_le_two
      | some r =>
        change (0 : ℝ) ≤ if r.1 = rare then 98 else 0
        split_ifs <;> norm_num
    · rw [Fintype.sum_option]
      simp only [sweep, draw, exampleMix, Option.elim_none, Option.elim_some]
      rcases (Fin.zero_le r).eq_or_lt with rfl | later
      · rw [exampleNeed, ite_eq_right (lt_irrefl _)]
        refine add_nonneg (by simp) (Finset.sum_nonneg fun i _ => ?_)
        split_ifs <;> norm_num
      · have single : ∑ i : Later (0 : Fin 52), (if i.1 = rare then (98 : ℝ) else 0) *
            (if r = i.1 then 1 else 0) = if r = rare then 98 else 0 := by
          rw [Finset.sum_eq_single (⟨r, later⟩ : Later (0 : Fin 52))
            (fun i _ ne => by
              have far : ¬ r = i.1 := fun e => ne (Subtype.ext e.symm)
              rw [ite_eq_right far, mul_zero]) (by simp)]
          simp
        rw [single, ite_eq_left later]
        by_cases e : r = rare
        · rw [e, exampleNeed_rare h, ite_eq_left rfl]
          norm_num
        · rw [exampleNeed_common h later e, ite_eq_right e]
          norm_num
  have price : ∑ w, examplePrice w * exampleMix rare w = 108 := by
    rw [Fintype.sum_option]
    simp only [examplePrice, exampleMix, Option.elim_none, Option.elim_some, one_mul]
    rw [sum_later_example (φ := fun r => if r = rare then 98 else 0) h.later (ite_eq_left rfl)
      fun r _ ne => ite_eq_right ne]
    norm_num
  have at_rare : exampleValue rare rare = 1 := ite_eq_left rfl
  have common (r : Fin 52) (later : 0 < r) (ne : r ≠ rare) : exampleValue rare r = 4 / 50 := by
    rw [exampleValue, ite_eq_right ne, ite_eq_left later]
  have at_zero : exampleValue rare 0 = 0 := by
    rw [exampleValue, ite_eq_right h.later.ne, ite_eq_right (lt_irrefl _)]
  have values : IsValues examplePrice (fun w => (sweepMenu 0 w).brings α) (exampleValue rare) := by
    refine ⟨fun r => ?_, fun w => ?_⟩
    · rw [exampleValue]
      split_ifs <;> norm_num
    · cases w with
      | none =>
        simp only [sweep]
        rw [sum_example (y := 4 / 50) h.later (by simp) (by rw [at_rare, ite_eq_left h.later])
          fun r later ne => by rw [common r later ne, ite_eq_left later, mul_one]]
        change _ ≤ (5 : ℝ)
        norm_num
      | some i =>
        simp only [draw, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        change exampleValue rare i ≤ (1 : ℝ)
        rw [exampleValue]
        split_ifs <;> norm_num
  have worth : ∑ r, exampleValue rare r * exampleNeed α r = 108 := by
    rw [sum_example (x := 100) (y := 4 / 50 * 2) h.later (by rw [at_zero, zero_mul])
      (by rw [at_rare, exampleNeed_rare h, one_mul])
      fun r later ne => by rw [common r later ne, exampleNeed_common h later ne]]
    norm_num
  refine ⟨mix, price, values, worth, ?_⟩
  rw [leastPrice_eq_of_values values mix (price.trans worth.symm), price, ENNReal.ofReal_ofNat]

/-- **Sweeps only.** Then one copy needs `100` sweeps, because of the rare step. They cost `500`. -/
theorem sweepsOnly (h : IsLooksExample α rare) :
    leastPrice (fun _ : Unit => (5 : ℝ)) (fun _ => (Look.sweep (0 : Fin 52)).brings α)
      (exampleNeed α) = 500 := by
  have mix : IsMix (fun _ : Unit => (Look.sweep (0 : Fin 52)).brings α) (exampleNeed α)
      fun _ => 100 := by
    refine ⟨fun _ => by norm_num, fun r => ?_⟩
    simp only [Finset.univ_unique, Finset.sum_singleton, Look.brings_sweep]
    rcases (Fin.zero_le r).eq_or_lt with rfl | later
    · simp [exampleNeed]
    · rw [ite_eq_left later, mul_one]
      by_cases e : r = rare
      · rw [e, exampleNeed_rare h]
      · rw [exampleNeed_common h later e]
        norm_num
  have values : IsValues (fun _ : Unit => (5 : ℝ)) (fun _ => (Look.sweep (0 : Fin 52)).brings α)
      (Pi.single rare 5) := by
    refine ⟨fun r => ?_, fun _ => ?_⟩
    · by_cases e : r = rare
      · subst e
        simp
      · simp [e]
    · rw [Finset.sum_eq_single rare (fun r _ ne => by simp [ne]) (by simp)]
      simp [Look.brings_sweep, h.later]
  rw [leastPrice_eq_of_values values mix]
  · simp only [Finset.univ_unique, Finset.sum_singleton]
    norm_num
  · rw [Finset.sum_eq_single rare (fun r _ ne => by simp [ne]) (by simp), exampleNeed_rare h]
    simp only [Finset.univ_unique, Finset.sum_singleton, Pi.single_eq_same]

/-- **Draws only.** Then one copy needs two draws at each of the fifty steps and `100` draws at the
rare one. They cost `200`. -/
theorem drawsOnly (h : IsLooksExample α rare) :
    leastPrice (fun _ : Later (0 : Fin 52) => (1 : ℝ)) (fun r => (Look.draw r.1).brings α)
      (exampleNeed α) = 200 := by
  have need0 (r : Fin 52) : 0 ≤ exampleNeed α r := by
    rcases (Fin.zero_le r).eq_or_lt with rfl | later
    · simp [exampleNeed]
    · by_cases e : r = rare
      · rw [e, exampleNeed_rare h]
        norm_num
      · rw [exampleNeed_common h later e]
        norm_num
  have mix : IsMix (fun r : Later (0 : Fin 52) => (Look.draw r.1).brings α) (exampleNeed α)
      fun r => exampleNeed α r := by
    refine ⟨fun r => need0 r, fun r => ?_⟩
    simp only [Look.brings_draw]
    rcases (Fin.zero_le r).eq_or_lt with rfl | later
    · rw [show exampleNeed α 0 = 0 by simp [exampleNeed]]
      refine Finset.sum_nonneg fun i _ => mul_nonneg (need0 i) ?_
      split_ifs <;> norm_num
    · rw [Finset.sum_eq_single (⟨r, later⟩ : Later (0 : Fin 52))
        (fun i _ ne => by rw [ite_eq_right fun e => ne (Subtype.ext e.symm), mul_zero]) (by simp)]
      simp
  have values : IsValues (fun _ : Later (0 : Fin 52) => (1 : ℝ))
      (fun r => (Look.draw r.1).brings α) fun r => if 0 < r then 1 else 0 := by
    refine ⟨fun r => by beta_reduce; split_ifs <;> norm_num, fun i => ?_⟩
    simp only [Look.brings_draw, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    split_ifs <;> norm_num
  have price : ∑ r : Later (0 : Fin 52), 1 * exampleNeed α r = 200 := by
    simp only [one_mul]
    rw [sum_later_example h.later (exampleNeed_rare h) fun r => exampleNeed_common h]
    norm_num
  rw [leastPrice_eq_of_values values mix, price, ENNReal.ofReal_ofNat]
  rw [price, sum_example (x := 100) (y := 2) h.later (by simp)
    (by rw [ite_eq_left h.later, exampleNeed_rare h, one_mul])
    fun r later ne => by rw [ite_eq_left later, exampleNeed_common h later ne, one_mul]]
  norm_num

end Program

/-! ### Two binomial means -/

section Numbers

/-- Among `2 * m + 2` fair trials, `m + 1` successes are missing on average by
`(m + 1) * C(2 m + 1, m) / 2 ^ (2 m + 2)`. This is de Moivre's formula. -/
theorem meanShortfall_half (m : ℕ) :
    meanShortfall (2 * m + 2) (m + 1) (1 / 2) =
      (m + 1) * (2 * m + 1).choose m / 2 ^ (2 * m + 2) := by
  have partialSum (j : ℕ) : ∑ k ∈ Finset.range (j + 1),
      ((2 * m + 2).choose k : ℝ) * ((m + 1 : ℝ) - k) = (m + 1) * (2 * m + 1).choose j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, ih]
      have pascal : ((2 * m + 2).choose (j + 1) : ℝ) =
          (2 * m + 1).choose j + (2 * m + 1).choose (j + 1) := by
        exact_mod_cast Nat.choose_succ_succ' (2 * m + 1) j
      have absorb : ((2 * m + 2 : ℝ)) * (2 * m + 1).choose j =
          (2 * m + 2).choose (j + 1) * (j + 1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq (2 * m + 1) j
      push_cast
      rw [pascal] at absorb ⊢
      linear_combination absorb
  have split : Finset.range (2 * m + 2 + 1) =
      Finset.range (m + 1) ∪ Finset.Ico (m + 1) (2 * m + 2 + 1) := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
  rw [meanShortfall, split, Finset.sum_union (by
      rw [Finset.range_eq_Ico]
      exact Finset.Ico_disjoint_Ico_consecutive _ _ _),
    Finset.sum_eq_zero (s := Finset.Ico (m + 1) (2 * m + 2 + 1)) (fun k hk => by
      rw [Nat.sub_eq_zero_of_le (Finset.mem_Ico.mp hk).1, Nat.cast_zero, mul_zero]),
    add_zero, ← partialSum m, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [binomialMass_half, Nat.cast_sub (Finset.mem_range.mp hk).le]
  push_cast
  ring

/-- If `n * p` successes are far below `N`, about `N - n * p` of them are missing. The error is at
most `(1 + p) ^ n / 2 ^ N`. -/
theorem meanShortfall_mem {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n N : ℕ) :
    meanShortfall n N p ∈ Icc (N - n * p) (N - n * p + (1 + p) ^ n / 2 ^ N) := by
  have line : ∑ k ∈ Finset.range (n + 1), binomialMass n k p * ((N : ℝ) - k) = N - n * p := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_binomialMass,
      sum_binomialMass_mul, one_mul]
  have power : ∑ k ∈ Finset.range (n + 1), binomialMass n k p * 2 ^ k = (1 + p) ^ n := by
    rw [show 1 + p = 2 * p + (1 - p) by ring, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [binomialMass_eq, mul_pow]
    ring
  constructor
  · rw [← line]
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (binomialMass_nonneg h0 h1 n k)
    rcases le_total k N with h | h
    · rw [Nat.cast_sub h]
    · have : (N : ℝ) ≤ k := Nat.cast_le.mpr h
      rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
      linarith
  · rw [← line, ← power, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_div_assoc, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (binomialMass_nonneg h0 h1 n k)
    rcases le_total k N with h | h
    · rw [Nat.cast_sub h]
      have : (0 : ℝ) ≤ 2 ^ k / 2 ^ N := by positivity
      linarith
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      have : (d : ℝ) ≤ 2 ^ d := by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
      rw [Nat.sub_eq_zero_of_le h, pow_add, mul_div_cancel_left₀ _ (by positivity)]
      push_cast
      linarith

/-- The mean price of `370` sweeps and then draws until `185` copies are ready. -/
theorem examplePrice_mem :
    1850 + 100 * meanShortfall 370 185 (1 / 2) + 100 * meanShortfall 370 185 (1 / 100) ∈
      Ioo (20363.4 : ℝ) 20363.5 := by
  have half : meanShortfall 370 185 (1 / 2) = 185 * (369 : ℕ).choose 184 / (2 ^ 185) ^ 2 := by
    have h := meanShortfall_half 184
    rw [show ((184 : ℕ) : ℝ) + 1 = 185 by norm_num,
      show (2 : ℝ) ^ (2 * 184 + 2) = (2 ^ 185) ^ 2 by rw [← pow_mul]] at h
    exact h
  have choose : ((369 : ℕ).choose 184 : ℝ) = (369 : ℕ).factorial / ((184 : ℕ).factorial *
      (185 : ℕ).factorial) := by
    have h := Nat.cast_choose ℝ (show 184 ≤ 369 by norm_num)
    rwa [show 369 - 184 = 185 from rfl] at h
  have low : (3.8343 : ℝ) < meanShortfall 370 185 (1 / 2) := by
    rw [half, choose]
    norm_num
  have high : meanShortfall 370 185 (1 / 2) < (3.8344 : ℝ) := by
    rw [half, choose]
    norm_num
  obtain ⟨low', high'⟩ := meanShortfall_mem (p := 1 / 100) (by norm_num) (by norm_num) 370 185
  have tiny : (1 + 1 / 100 : ℝ) ^ 370 / 2 ^ 185 < 1 / 10000 := by
    rw [show (1 + 1 / 100 : ℝ) ^ 370 = ((1 + 1 / 100) ^ 185) ^ 2 by rw [← pow_mul]]
    norm_num
  replace high' := high'.trans (add_le_add_right tiny.le _)
  rw [show ((185 : ℕ) : ℝ) - ((370 : ℕ) : ℝ) * (1 / 100) = 181.3 by norm_num] at low' high'
  clear half choose tiny
  constructor <;> linarith

end Numbers

/-! ### A batch of 185 copies -/

section Batch

variable {V : Type u} {U : Type v} [Fintype V] [DecidableEq V] [MeasurableSpace U]
  {K : TokenKernel V} {μ : Measure U} [IsProbabilityMeasure μ] {f : List V → U → V}
  {s : Fin 52 → V} {g : List V → ℝ} {rare : Fin 52}

/-- **185 copies in the example.** The method buys `370` sweeps at once. Then it draws at every
later step until `185` noises have fitted there. It names the mean outcome of one replay on each of
the `185` copies. With probability at least `0.95` this is within `0.1` of the blame, whatever
sampler the agent has. On average the method pays exactly
`1850 + 100 * E (185 - B) + 100 * E (185 - B')`, where negative numbers count as zero, `B` is
binomial with `370` trials of chance `1 / 2` and `B'` with `370` trials of chance `1 / 100`. This is
between `20363.4` and `20363.5`. -/
theorem sweepsThenDraws (sampler : IsSampler K 52 μ f) (pos : ∀ r, 0 < K (before [] s r) (s r))
    (h : IsLooksExample (fun r => taken K s r) rare) (hg : ∀ h, g h ∈ Icc (0 : ℝ) 1) (a : V) :
    0.95 ≤ (supply μ 52).real {ω | NamesNear (carryOut (sweepMenu 0) f s)
      (collectCopies (List.replicate 370 none) some g s a 185) (blame μ f g s 0 a) 0.1 ω} ∧
    ∫⁻ ω, pays (sweepMenu 0) examplePrice f s
        (collectCopies (List.replicate 370 none) some g s a 185) ω ∂supply μ 52 =
      ENNReal.ofReal (1850 + 100 * meanShortfall 370 185 (1 / 2) +
        100 * meanShortfall 370 185 (1 / 100)) ∧
    1850 + 100 * meanShortfall 370 185 (1 / 2) + 100 * meanShortfall 370 185 (1 / 100) ∈
      Ioo (20363.4 : ℝ) 20363.5 := by
  refine ⟨?_, ?_, examplePrice_mem⟩
  · have number := (copyNumbers.{u, v}).2.1
    have enough : Real.log (2 / 0.05) / (2 * 0.1 ^ 2) ≤ ((185 : ℕ) : ℝ) := by
      rw [← number]
      exact Nat.le_ceil _
    have right := one_sub_le_real_collectCopies (menu := sweepMenu 0) (t := 0) (a := a) (N := 185)
      (plan := List.replicate 370 none) (pick := some) sampler pos (fun _ => rfl) hg (by norm_num)
      (ε := 0.1) (δ := 0.05) (by norm_num) (by norm_num) enough
    refine le_trans (by norm_num) right
  · have price := lintegral_pays_sweeps_eq (t := 0) (g := g) (a := a) (c₀ := 5) (c := fun _ => 1)
      sampler pos (by norm_num) (fun _ => zero_le_one) 370 185
    refine price.trans (congrArg ENNReal.ofReal ?_)
    rw [sum_later_example (φ := fun r => 1 / taken K s r * meanShortfall 370 185 (taken K s r))
      (x := 100 * meanShortfall 370 185 (1 / 100)) (y := 2 * meanShortfall 370 185 (1 / 2)) h.later
      (by
        have := h.at_rare
        beta_reduce at this
        rw [this]
        norm_num)
      fun r later ne => by
        have := h.common r later ne
        beta_reduce at this
        rw [this]
        norm_num]
    push_cast
    ring

end Batch

end WhichStep.Replay.Examples
