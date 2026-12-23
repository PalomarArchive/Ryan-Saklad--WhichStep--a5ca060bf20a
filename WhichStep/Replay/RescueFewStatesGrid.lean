module

public import WhichStep.Replay.RescueFewStates

/-! # Agents with few states: tables on a grid

The values of the rescue probability under samplers that read only the step, the state and the
noise are the entries of tables with one number for every pair of states (`stateRange`). A backward
pass on tables with entries on a grid finds the two ends of the range up to a small error
(`gridTablesAreClose`, `stateRangeOnGrid`). It solves a number of small linear programs that is
given explicitly (`gridPassSize`).

*Why.* Going back by one step replaces every entry of the table by an average of entries of the
later table. So an error in the later table does not grow, and rounding to the grid adds the same
small error at every step.

* `StateAgent.gridProgram_isSolvable_iff`: what the linear program of one test decides.
* `StateAgent.exists_gridTable_near`, `StateAgent.exists_rescueTable_near`: every exact table is
  close to a kept one, and every kept table is close to an exact one.
-/

@[expose] public section

namespace WhichStep.Replay

open Set
open scoped Finset
open Basic.Probability (IsProbVec pushMass pushMass_sum)
open Basic.Feasibility (LinearProgram.isFeasible_iff)

universe u v

namespace StateAgent

section Grid

variable {V : Type u} {X : Type v} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
  {A : StateAgent V X} {N : ℕ}

/-- Every number between `0` and `1` is within `1 / (2 N)` of a point of the grid. -/
private theorem exists_grid_point (hN : 0 < N) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ i : Fin (N + 1), |u - i / N| ≤ 1 / (2 * N) := by
  have pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have nonneg : 0 ≤ u * N + 1 / 2 := by linarith [mul_nonneg hu.1 pos.le]
  have lo := Nat.floor_le nonneg
  have hi := Nat.lt_floor_add_one (u * N + 1 / 2)
  have lt : ⌊u * N + 1 / 2⌋₊ < N + 1 := by
    rw [Nat.floor_lt nonneg]
    push_cast
    linarith [mul_le_of_le_one_left pos.le hu.2]
  refine ⟨⟨_, lt⟩, ?_⟩
  have eq : u - (⌊u * N + 1 / 2⌋₊ : ℝ) / N = (u * N - ⌊u * N + 1 / 2⌋₊) / N := by
    rw [sub_div, mul_div_cancel_right₀ _ pos.ne']
  rw [eq, abs_div, abs_of_pos pos, ← div_div]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) pos.le

/-- The entries of a grid table are numbers between `0` and `1`. -/
private theorem grid_mem_Icc (hN : 0 < N) (i : Fin (N + 1)) : (i / N : ℝ) ∈ Icc (0 : ℝ) 1 := by
  have pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact ⟨by positivity, (div_le_one pos).mpr (by exact_mod_cast Nat.lt_succ_iff.mp i.isLt)⟩

/-- **What the test decides.** The program has a solution exactly when some law of the answers of
the step turns the first grid table into a table that is within `1 / (2 N)` of the second. -/
theorem gridProgram_isSolvable_iff {r : ℕ} (start : IsProbVec (A.law r A.start)) (hN : 0 < N)
    {i' i : GridTable X N} : (A.gridProgram N r i' i).IsSolvable ↔
      ∃ π ∈ A.answerLaws r, ∀ x x',
        |A.stepBack r π (fun y y' => (i' y y' : ℝ) / N) x x' - i x x' / N| ≤ 1 / (2 * N) := by
  have pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have equations (z : (X → V) → ℝ) (e : X × V) :
      ∑ φ, (A.gridProgram N r i' i).eqRow e φ * z φ = pushMass (fun φ : X → V => φ e.1) z e.2 := by
    simp [gridProgram, pushMass, ite_mul]
  have rows (z : (X → V) → ℝ) (t : X × X × Bool) :
      ∑ φ, (A.gridProgram N r i' i).leRow t φ * z φ = (if t.2.2 then 2 else -2) *
        (N * A.stepBack r z (fun y y' => (i' y y' : ℝ) / N) t.1 t.2.1) := by
    simp only [gridProgram, stepBack, Finset.mul_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    field_simp
  have test (t k : ℝ) : |t - k / N| ≤ 1 / (2 * N) ↔
      2 * (N * t) ≤ 2 * k + 1 ∧ -2 * (N * t) ≤ -2 * k + 1 := by
    have eq : t - k / N = (N * t - k) / N := by
      rw [sub_div, mul_div_cancel_left₀ _ pos.ne']
    rw [eq, abs_div, abs_of_pos pos, ← div_div, div_le_div_iff_of_pos_right pos, abs_le]
    constructor
    · rintro ⟨h, h'⟩
      constructor <;> linarith
    · rintro ⟨h, h'⟩
      constructor <;> linarith
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨nonneg, eq, le⟩ := LinearProgram.isFeasible_iff.mp hz
    have margin (x : X) : pushMass (fun φ : X → V => φ x) z = A.law r x :=
      funext fun b => (equations z (x, b)).symm.trans (eq (x, b))
    refine ⟨z, ⟨⟨nonneg, ?_⟩, margin⟩, fun x x' => (test _ _).mpr ⟨?_, ?_⟩⟩
    · rw [← pushMass_sum (fun φ : X → V => φ A.start) z, margin]
      exact start.sum_eq_one
    · have key := le (x, x', true)
      rw [rows] at key
      simpa [gridProgram] using key
    · have key := le (x, x', false)
      rw [rows] at key
      simpa [gridProgram] using key
  · rintro ⟨π, hπ, close⟩
    refine ⟨π, LinearProgram.isFeasible_iff.mpr ⟨hπ.1.nonneg, fun e => ?_, ?_⟩⟩
    · rw [equations, hπ.2]
      rfl
    · rintro ⟨x, x', s⟩
      have key := (test _ _).mp (close x x')
      rw [rows]
      cases s
      · simpa [gridProgram] using key.2
      · simpa [gridProgram] using key.1

/-- The kept tables with one more token left. -/
theorem mem_gridTables_succ (hA : ∀ r x, IsProbVec (A.law r x)) (hN : 0 < N) {n r : ℕ}
    {i : GridTable X N} : i ∈ A.gridTables N (n + 1) r ↔
      ∃ i' ∈ A.gridTables N n (r + 1), ∃ π ∈ A.answerLaws r, ∀ x x',
        |A.stepBack r π (fun y y' => (i' y y' : ℝ) / N) x x' - i x x' / N| ≤ 1 / (2 * N) := by
  classical
  simp only [gridTables, Finset.mem_filter, Finset.mem_univ, true_and,
    gridProgram_isSolvable_iff (hA r A.start) hN]

/-- At the end the kept table is the exact one. -/
private theorem last_table_close (hN : 0 < N) (r : ℕ) {w : X → X → ℝ} {i : GridTable X N}
    (hw : w ∈ A.rescueTables 0 r) (hi : i ∈ A.gridTables N 0 r) (x x' : X) :
    |w x x' - i x x' / N| ≤ (0 : ℕ) / (2 * N) := by
  have pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [mem_singleton_iff.mp hw, Finset.mem_singleton.mp hi]
  beta_reduce
  split <;> simp [pos.ne']

/-- The rounding error of one more step is added to the error of the later steps. -/
private theorem add_step_error (n : ℕ) :
    (n : ℝ) / (2 * N) + 1 / (2 * N) = (n + 1 : ℕ) / (2 * N) := by
  rw [← add_div]
  push_cast
  rfl

/-- **Every exact table is close to a kept one.** -/
theorem exists_gridTable_near (hA : ∀ r x, IsProbVec (A.law r x)) (hN : 0 < N) {n r : ℕ}
    {w : X → X → ℝ} (hw : w ∈ A.rescueTables n r) :
    ∃ i ∈ A.gridTables N n r, ∀ x x', |w x x' - i x x' / N| ≤ n / (2 * N) := by
  induction n generalizing r w with
  | zero => exact ⟨_, Finset.mem_singleton_self _, last_table_close hN r hw
      (Finset.mem_singleton_self _)⟩
  | succ n ih =>
    obtain ⟨w', hw', π, hπ, rfl⟩ := hw
    obtain ⟨i', hi', close⟩ := ih hw'
    choose i near using fun x x' => exists_grid_point hN
      (stepBack_mem_Icc hπ (w := fun y y' => (i' y y' : ℝ) / N) (fun y y' => grid_mem_Icc hN _)
        x x')
    refine ⟨i, (mem_gridTables_succ hA hN).mpr ⟨i', hi', π, hπ, near⟩, fun x x' => ?_⟩
    exact (abs_sub_le _ _ _).trans
      ((add_le_add (abs_stepBack_sub_le hπ close x x') (near x x')).trans_eq (add_step_error n))

/-- **Every kept table is close to an exact one.** -/
theorem exists_rescueTable_near (hA : ∀ r x, IsProbVec (A.law r x)) (hN : 0 < N) {n r : ℕ}
    {i : GridTable X N} (hi : i ∈ A.gridTables N n r) :
    ∃ w ∈ A.rescueTables n r, ∀ x x', |w x x' - i x x' / N| ≤ n / (2 * N) := by
  induction n generalizing r i with
  | zero => exact ⟨_, mem_singleton _, last_table_close hN r (mem_singleton _) hi⟩
  | succ n ih =>
    obtain ⟨i', hi', π, hπ, near⟩ := (mem_gridTables_succ hA hN).mp hi
    obtain ⟨w', hw', close⟩ := ih hi'
    refine ⟨_, ⟨w', hw', π, hπ, rfl⟩, fun x x' => ?_⟩
    exact (abs_sub_le _ _ _).trans
      ((add_le_add (abs_stepBack_sub_le hπ close x x') (near x x')).trans_eq (add_step_error n))

/-- The number of all grid tables. -/
theorem card_gridTable (X : Type v) [Fintype X] [DecidableEq X] (N : ℕ) :
    Fintype.card (GridTable X N) = (N + 1) ^ (Fintype.card X ^ 2) := by
  simp [GridTable, ← pow_mul, sq]

end Grid

end StateAgent

open StateAgent

/-- **The kept tables are close to the exact ones.** Every step adds at most the rounding error
`1 / (2 N)`. -/
theorem gridTablesAreClose : GridTablesAreClose.{u, v} := fun _ hA _ hN _ _ =>
  ⟨fun _ hw => exists_gridTable_near hA hN hw, fun _ hi => exists_rescueTable_near hA hN hi⟩

/-- **Few states: the range up to a small error.** On a grid with at least `m / ε` steps the least
and the greatest entry of the kept tables are within `ε / 2` of the two ends of the range. -/
theorem stateRangeOnGrid : StateRangeOnGrid.{u, v} := by
  intro V X _ _ _ _ A hA m N ε hN fine h h' len
  obtain ⟨values, low, high, -, le, -, eq⟩ := stateRange A hA m len
  refine ⟨low, high, eq, ?_⟩
  have error : (m : ℝ) / (2 * N) ≤ ε / 2 := by
    have pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [div_le_div_iff₀ (by positivity) two_pos]
    linarith
  -- every value is close to an entry of a kept table, and conversely
  have near {r : ℝ} (hr : r ∈ Icc low high) : ∃ i ∈ (fun w : GridTable X N =>
      w (A.state h) (A.state h')) '' A.gridTables N m h.length, |r - i / N| ≤ ε / 2 := by
    rw [← eq, values] at hr
    obtain ⟨w, hw, rfl⟩ := hr
    obtain ⟨i, hi, close⟩ := exists_gridTable_near hA hN hw
    exact ⟨_, ⟨i, hi, rfl⟩, (close _ _).trans error⟩
  have back {i : Fin (N + 1)} (hi : i ∈ (fun w : GridTable X N =>
      w (A.state h) (A.state h')) '' A.gridTables N m h.length) :
      ∃ r ∈ Icc low high, |r - i / N| ≤ ε / 2 := by
    obtain ⟨i, hi, rfl⟩ := hi
    obtain ⟨w, hw, close⟩ := exists_rescueTable_near hA hN hi
    exact ⟨_, by rw [← eq, values]; exact ⟨w, hw, rfl⟩, (close _ _).trans error⟩
  have scale {i j : Fin (N + 1)} (hij : i ≤ j) : (i / N : ℝ) ≤ j / N :=
    div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg _)
  obtain ⟨i₀, hi₀, near₀⟩ := near (left_mem_Icc.mpr le)
  obtain ⟨j₀, hj₀, near₁⟩ := near (right_mem_Icc.mpr le)
  obtain ⟨⟨i, least⟩, j, greatest⟩ : (∃ i, IsLeast ((fun w : GridTable X N =>
      w (A.state h) (A.state h')) '' A.gridTables N m h.length) i) ∧ ∃ j, IsGreatest
        ((fun w : GridTable X N => w (A.state h) (A.state h')) '' A.gridTables N m h.length) j := by
    rw [← Finset.coe_image] at hi₀ ⊢
    exact ⟨⟨_, Finset.isLeast_min' _ ⟨i₀, hi₀⟩⟩, _, Finset.isGreatest_max' _ ⟨i₀, hi₀⟩⟩
  obtain ⟨r, hr, close⟩ := back least.1
  obtain ⟨r', hr', close'⟩ := back greatest.1
  have below := scale (least.2 hi₀)
  have above := scale (greatest.2 hj₀)
  rw [abs_le] at near₀ near₁ close close'
  exact ⟨i, j, least, greatest, abs_le.mpr ⟨by linarith, by linarith [hr.1]⟩,
    abs_le.mpr ⟨by linarith [hr'.2], by linarith⟩⟩

/-- **The size of the pass.** The numbers of kept tables and of linear programs, the size of each
program, and its coefficients. -/
theorem gridPassSize : GridPassSize.{u, v} := by
  intro V X _ _ _ _ A N m r
  have kept (n r : ℕ) : #(A.gridTables N n r) ≤ (N + 1) ^ (Fintype.card X ^ 2) :=
    (Finset.card_le_univ _).trans_eq (card_gridTable X N)
  refine ⟨kept, ?_, by simp, Fintype.card_prod _ _, ?_, fun i' i => ⟨fun e φ => ?_, fun t φ => ?_,
    fun t => ?_⟩⟩
  · calc _ ≤ ∑ _n ∈ Finset.range m, (N + 1) ^ (2 * Fintype.card X ^ 2) :=
          Finset.sum_le_sum fun n _ => by
            rw [card_gridTable, two_mul, pow_add]
            exact Nat.mul_le_mul_right _ (kept _ _)
      _ = _ := by simp
  · simp only [Fintype.card_prod, Fintype.card_bool]
    ring
  · unfold gridProgram
    dsimp only
    split
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨0, by simp, by simp⟩
  · refine ⟨(if t.2.2 then 2 else -2) *
      (i' (A.next r t.1 (φ t.1)) (A.next r t.2.1 (φ t.2.1)) : ℕ), ?_, ?_⟩
    · have := (i' (A.next r t.1 (φ t.1)) (A.next r t.2.1 (φ t.2.1))).isLt
      rw [abs_le]
      split <;> constructor <;> omega
    · unfold gridProgram
      dsimp only
      split <;> push_cast <;> rfl
  · refine ⟨(if t.2.2 then 2 else -2) * (i t.1 t.2.1 : ℕ) + 1, ?_, ?_⟩
    · have := (i t.1 t.2.1).isLt
      rw [abs_le]
      split <;> constructor <;> omega
    · unfold gridProgram
      dsimp only
      split <;> push_cast <;> rfl

end WhichStep.Replay
