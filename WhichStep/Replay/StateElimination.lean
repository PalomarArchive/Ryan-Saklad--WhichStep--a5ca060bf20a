module

public import WhichStep.Replay.StateEliminationCost

/-! # Division-free feasibility of linear programs with integer data

The projected rows express the compatibility of all lower and upper bounds on
one variable. A compatible family has a real solution even if one side is empty.
Only the proof of this equivalence uses division.
-/

@[expose] public section

namespace WhichStep.Replay.StateElimination

open Basic.Feasibility

universe u v w

private theorem interval (L U : Finset ℝ) (h : ∀ l ∈ L, ∀ u ∈ U, l ≤ u) :
    ∃ t : ℝ, (∀ l ∈ L, l ≤ t) ∧ (∀ u ∈ U, t ≤ u) := by
  by_cases hl : L.Nonempty
  · exact ⟨L.max' hl, fun l hmem => L.le_max' l hmem, h _ (L.max'_mem hl)⟩
  have hempty : L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hl
  by_cases hu : U.Nonempty
  · exact ⟨U.min' hu, by simp [hempty], fun u hmem => U.min'_le u hmem⟩
  exact ⟨0, by simp [hempty], by simp [Finset.not_nonempty_iff_eq_empty.mp hu]⟩

private theorem bounds {α : Type*} (xs : List α) (f g : α → ℝ) :
    ((∀ a ∈ xs, f a = 0 → 0 ≤ g a) ∧
      (∀ a ∈ xs, ∀ b ∈ xs, 0 < f a → f b < 0 → 0 ≤ f a * g b - f b * g a)) ↔
    ∃ t : ℝ, ∀ a ∈ xs, 0 ≤ g a - f a * t := by
  classical
  constructor
  · rintro ⟨hzero, hpair⟩
    let L := (xs.toFinset.filter fun a => f a < 0).image fun a => g a / f a
    let U := (xs.toFinset.filter fun a => 0 < f a).image fun a => g a / f a
    have compat : ∀ l ∈ L, ∀ u ∈ U, l ≤ u := by
      simp only [L, U, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
      rintro _ ⟨b, ⟨hb, hn⟩, rfl⟩ _ ⟨a, ⟨ha, hp⟩, rfl⟩
      rw [div_le_iff_of_neg hn, div_mul_eq_mul_div, div_le_iff₀ hp]
      linarith only [hpair a ha b hb hp hn]
    obtain ⟨t, hl, hu⟩ := interval L U compat
    refine ⟨t, fun a ha => sub_nonneg.mpr ?_⟩
    rcases lt_trichotomy (f a) 0 with hn | hz | hp
    · exact (div_le_iff_of_neg' hn).mp (hl _
        (Finset.mem_image.mpr ⟨a, by simp [ha, hn], rfl⟩))
    · simpa [hz] using hzero a ha hz
    · exact (le_div_iff₀' hp).mp (hu _
        (Finset.mem_image.mpr ⟨a, by simp [ha, hp], rfl⟩))
  · rintro ⟨t, h⟩
    constructor
    · intro a ha hz
      simpa [hz] using h a ha
    · intro a ha b hb hp hn
      linarith only [mul_nonneg hp.le (h b hb), mul_nonpos_of_nonpos_of_nonneg hn.le (h a ha)]

variable {J : Type*} [Fintype J]

private noncomputable def slack (a : Row J) (x : J → ℝ) : ℝ :=
  (a none : ℝ) - ∑ i, (a (some i) : ℝ) * x i

private def Valid (xs : List (Row J)) (x : J → ℝ) : Prop :=
  ∀ a ∈ xs, 0 ≤ slack a x

private theorem slack_keep (j : J) (a : Row J) (x : J → ℝ) :
    0 ≤ slack (fun k => (keep j a k).value) x ↔
      (a (some j) : ℝ) = 0 → 0 ≤ slack a x := by
  by_cases h : a (some j) = 0 <;> simp [keep, slack, h]

private theorem slack_combine (j : J) (a b : Row J) (x : J → ℝ) :
    0 ≤ slack (fun k => (combine j a b k).value) x ↔
      0 < (a (some j) : ℝ) → (b (some j) : ℝ) < 0 →
        0 ≤ (a (some j) : ℝ) * slack b x - (b (some j) : ℝ) * slack a x := by
  by_cases hp : 0 < a (some j)
  · by_cases hn : b (some j) < 0
    · simp [combine, slack, hp, hn, sub_mul, mul_sub, mul_assoc,
        Finset.sum_sub_distrib, Finset.mul_sum]
      constructor <;> intro h <;> linarith only [h]
    · simp [combine, slack, hn]
  · simp [combine, slack, hp]

private theorem slack_update [DecidableEq J] (j : J) (a : Row J) (x : J → ℝ) (t : ℝ) :
    slack a (Function.update x j (x j + t)) = slack a x - (a (some j) : ℝ) * t := by
  have step (i : J) : (a (some i) : ℝ) * Function.update x j (x j + t) i =
      (a (some i) : ℝ) * x i + (if i = j then (a (some j) : ℝ) * t else 0) := by
    by_cases h : i = j <;> simp [h, mul_add]
  simp [slack, step, Finset.sum_add_distrib]
  ring

private theorem project_iff [DecidableEq J] (j : J) (xs : List (Row J)) (x : J → ℝ) :
    Valid (project j xs) x ↔ ∃ t : ℝ, Valid xs (Function.update x j (x j + t)) := by
  simp only [Valid, project, stage, List.forall_mem_map, List.forall_mem_append,
    slack_keep, slack_update]
  rw [← bounds xs (fun a => (a (some j) : ℝ)) (fun a => slack a x)]
  apply and_congr_right
  intro _
  constructor
  · intro h a ha b hb
    exact (slack_combine j a b x).mp
      (h _ (List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩))
  · intro h r hr
    obtain ⟨a, ha, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
    exact (slack_combine j a b x).mpr (h a ha b hb)

private theorem run_iff (js : List J) (xs : List (Row J)) :
    (eliminateRows js xs).value = true ↔ ∃ x : J → ℝ, (∀ j, j ∉ js → x j = 0) ∧ Valid xs x := by
  classical
  induction js generalizing xs with
  | nil =>
    simp only [eliminateRows, List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro h
      refine ⟨0, by simp, fun a ha => ?_⟩
      simpa [slack] using h a ha
    · rintro ⟨x, hx, h⟩ a ha
      have eq : x = 0 := funext fun i => hx i (by simp)
      simpa [slack, eq] using h a ha
  | cons j js ih =>
    simp only [eliminateRows, ih, project_iff j]
    constructor
    · rintro ⟨x, hx, t, ht⟩
      refine ⟨_, ?_, ht⟩
      intro i hi
      simp only [List.mem_cons, not_or] at hi
      simp [hi.1, hx i hi.2]
    · rintro ⟨x, hx, hv⟩
      refine ⟨Function.update x j 0, ?_, x j, ?_⟩
      · intro i hi
        by_cases h : i = j
        · simp [h]
        · simp [h, hx i (by simp [h, hi])]
      · simpa using hv

variable {R : Type*} [Fintype R]

/-- The integer tableau accepts exactly the feasible systems of real inequalities. -/
theorem solve_iff (A : Matrix R J ℤ) (b : R → ℤ) :
    (solve A b).value = true ↔ ∃ x : J → ℝ, ∀ i, ∑ j, (A i j : ℝ) * x j ≤ b i := by
  simp [solve, run_iff, Valid, slack, sub_nonneg]

theorem solve_steps (A : Matrix R J ℤ) (b : R → ℤ) :
    (solve A b).steps ≤ work (Fintype.card J) (Fintype.card R) := by
  unfold solve
  apply (steps_le _ _).trans
  simp [work]

theorem solve_size (A : Matrix R J ℤ) (b : R → ℤ) {C : ℤ}
    (hA : ∀ i j, |A i j| ≤ C) (hb : ∀ i, |b i| ≤ C) :
    (solve A b).largest.size ≤ (C.toNat.size + 1) * 2 ^ (Fintype.card J) := by
  have small (z : ℤ) (hz : |z| ≤ C) : z.natAbs < 2 ^ C.toNat.size := by
    rw [Int.abs_eq_natAbs] at hz
    exact lt_of_le_of_lt (by omega) (Nat.lt_size_self _)
  unfold solve
  apply (run_size _ _ (B := C.toNat.size) ?_).trans
  · simp
  · intro a ha k
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    cases k with
    | none => exact small _ (hb i)
    | some j => exact small _ (hA i j)

variable {E I : Type*} [Fintype E] [Fintype I] [DecidableEq J]

/-- Clearing a common positive denominator preserves all real feasible points. -/
theorem solvable_iff {P : LinearProgram J E I ℝ} {D : ℕ}
    {A : Matrix (E ⊕ E ⊕ I ⊕ J) J ℤ} {b : (E ⊕ E ⊕ I ⊕ J) → ℤ}
    (hD : 0 < D) (h : Presents P D A b) : P.IsSolvable ↔ (solve A b).value = true := by
  rw [LinearProgram.IsSolvable, solve_iff]
  refine exists_congr fun x => ?_
  rw [P.isFeasible_iff_inequalityRows]
  refine forall_congr' fun i => ?_
  change (∑ j, P.inequalityRows i j * x j) ≤ P.inequalityRhs i ↔ _
  rw [← h.2 i, ← mul_le_mul_iff_right₀ (show 0 < (D : ℝ) by exact_mod_cast hD),
    Finset.mul_sum]
  simp only [← mul_assoc, h.1]

/-- **The integer feasibility algorithm for linear programs.** -/
theorem solve_program : ProgramTest.{u, v, w} := by
  intro J E I _ _ _ _ P D C hD _ hrows hrhs
  choose a ha heqa using hrows
  choose b hb heqb using hrhs
  let A := Matrix.of a
  have h : Presents P D A b := ⟨heqa, heqb⟩
  exact ⟨A, b, h, solvable_iff hD h, solve_steps A b, solve_size A b ha hb⟩

end WhichStep.Replay.StateElimination
