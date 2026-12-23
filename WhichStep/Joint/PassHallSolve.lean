module

public import WhichStep.Joint.PassEnvelopeThree
public import WhichStep.Joint.PassGridBits
public import WhichStep.Joint.PassHallParts
public import WhichStep.Joint.PassHallProgram
public import WhichStep.Joint.PassHallScan

/-! # An integer calculation for the additive pass estimate

The tests use only the recorded parts, the minimum available parts and the number of
squares in each envelope. The work bound covers elimination and threshold search,
starting with the projected integer coefficients.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Replay
open PassGrid

variable {A : AgentTable} {s : Fin A.steps → Fin A.tokens}

/-- Integer coverage test for all columns of an additive envelope. -/
def hallGridFits (A : AgentTable) (s : Fin A.steps → Fin A.tokens) (D : Finset (Fin A.steps))
    (r u v : Fin A.steps) (m : ℕ) (h : Fin r → Fin A.tokens) (b : Fin A.tokens)
    (e : Grid m) : Prop :=
  ∀ j : Fin m, PassGridBits.column A s D r u v h b m (j.val + 1) (e.val j).val

open Classical in
/-- Threshold `t` tests for an upper bound of `t / m²`. -/
noncomputable def hallGridTest (A : AgentTable) (s : Fin A.steps → Fin A.tokens)
    (D : Finset (Fin A.steps)) (r u v : Fin A.steps) (m t : ℕ) : Counted Bool :=
  hallSolve (A.parts (before [] s r) (s r)) (hallParts A s r (hallGridFits A s D r u v m))
    gridAreaNumerator t

variable (run : IsFailedRun A s) (c : Fin A.tokens) [Inhabited (Fin A.tokens)]
  (D : Finset (Fin A.steps)) (r u v : Fin A.steps)

local notation "K" => completed A.kernel A.steps c

variable (last : ∀ i, u < i → Varies (completed A.kernel A.steps c) s D i → i = v)

include run last

/-- The threshold test accepts exactly when the grid program has a feasible solution
with cost at most the given threshold. -/
theorem hallGridTest_iff {m : ℕ} (pos : 0 < m) (t : ℕ) (ht : t ≤ m ^ 2) :
    let d := Fintype.card (Grid m)
    let f := passProfile K s A.success D r u
    let test := hallGridTest A s D r u v m t
    (test.value = true ↔ ∃ (w : Grid m → ℝ) (x : _), EnvelopeLP K s r (PassGrid.fits f) w x ∧
      (∑ e, w e * area e) ≤ (t : ℝ) / ↑(m ^ 2 : ℕ)) ∧
    test.steps ≤ StateElimination.work d (3 + 2 ^ d + d) ∧
    test.largest.size ≤ ((max A.denominator (m ^ 2)).size + 1) * 2 ^ d := by
  classical
  let f := passProfile K s A.success D r u
  let a := A.parts (before [] s r) (s r)
  let C := max A.denominator (m ^ 2)
  have hc : 0 < C := lt_of_lt_of_le (by positivity : 0 < m ^ 2) (le_max_right _ _)
  have small : a ≤ C := (PassGridBits.parts_le run
    (by rw [length_before_nil]; exact r.isLt) _).trans (le_max_left _ _)
  have bound (S : Finset (Grid m)) : hallParts A s r (hallGridFits A s D r u v m) S ≤ C := by
    unfold hallParts
    refine (Finset.inf'_le _ (Finset.mem_univ (past s r))).trans ?_
    exact (PassGridBits.sum_le run (by rw [List.length_ofFn]; exact r.isLt) _).trans
      (le_max_left _ _)
  obtain ⟨test, work, bits⟩ := hallProgramTest a _ (gridAreaNumerator (m := m)) t hc small bound
    (fun e => (passGridCosts.1 e).1.trans (le_max_right _ _)) (ht.trans (le_max_right _ _))
  refine ⟨test.trans ?_, work, bits⟩
  have fit : hallGridFits A s D r u v m = (PassGrid.fits f : _ → _ → Grid m → Prop) :=
    funext fun h => funext fun b => funext fun e =>
      propext (PassGridBits.additive_iff run c D r u v last h b e).symm
  rw [fit]
  refine exists_congr fun w => ?_
  have cost : (∑ e, w e * area e) ≤ (t : ℝ) / ↑(m ^ 2 : ℕ) ↔
      (∑ e, w e * gridAreaNumerator e) ≤ t := by
    rw [le_div_iff₀ (by positivity), Finset.sum_mul]
    have each (e : Grid m) : w e * area e * ↑(m ^ 2 : ℕ) = w e * gridAreaNumerator e := by
      rw [mul_assoc, (passGridCosts.1 e).2, div_mul_cancel₀ _ (by positivity)]
    simp only [each]
  rw [← and_assoc, ← passHall_parts run c r (PassGrid.fits f), ← cost, exists_and_right]

/-- For a positive target resolution `m`, one extra column absorbs the error from
rounding the LP objective to a whole number of grid squares. -/
theorem passHallSolve (lt : r < u) (out : u ∉ D)
    (fixed : ∀ i < r, ¬ Varies K s D i)
    (between : ∀ i : Fin A.steps, r < i → i < u → ¬ Varies K s D i)
    {m : ℕ} (hm : 0 < m) :
    let n := m + 1
    let d := Fintype.card (Grid n)
    let M := n ^ 2
    let result := hallScan M (hallGridTest A s D r u v n)
    let bits := ((max A.denominator M).size + 1) * 2 ^ d
    (∃ L : ℝ, IsLeast (attainable A.kernel s (Pass A.success D)) L ∧
      L ≤ (result.value : ℝ) / M ∧ (result.value : ℝ) / M ≤ L + 2 / (m : ℝ)) ∧
    result.steps ≤ (M + 1) * (StateElimination.work d (3 + 2 ^ d + d) + 2) ∧
    result.largest.size ≤ max (M + 1).size bits := by
  classical
  let n := m + 1
  let M := n ^ 2
  let test := hallGridTest A s D r u v n
  have hn : 0 < n := Nat.succ_pos _
  have hM : 0 < M := pow_pos hn 2
  obtain ⟨_, ⟨L, U, least, opt, le, gap⟩, _⟩ := passEnvelopeThree
    (isRowStochastic_completed c run.rows) (PassGridBits.observed run c) run.failed D r u
    lt out fixed between (fun i j hi hj vi vj => (last i hi vi).trans (last j hj vj).symm) hn
  rw [attainable_completed c s] at least
  refine ⟨⟨L, least, ?_⟩, hallScan_count M test (fun i hi =>
    (hallGridTest_iff run c D r u v last hn i hi).2)⟩
  have ok (t : ℕ) (ht : t ≤ M) : (test t).value = true ↔ U ≤ (t : ℝ) / M := by
    refine (hallGridTest_iff run c D r u v last hn t ht).1.trans ⟨?_, ?_⟩
    · rintro ⟨w, x, lp, cost⟩
      exact (opt.2 ⟨w, x, lp, rfl⟩).trans cost
    · intro good
      obtain ⟨w, x, lp, eq⟩ := opt.1
      exact ⟨w, x, lp, eq.trans_le good⟩
  have nn : 0 ≤ U := by
    obtain ⟨Ω, inst, μ, a, prob, sampler, eq⟩ := least.1
    exact (MeasureTheory.measureReal_nonneg.trans_eq eq).trans le
  have hi : U ≤ 1 := by
    obtain ⟨w, x, lp, eq⟩ := opt.1
    rw [← eq, ← lp.law.sum_eq_one]
    refine Finset.sum_le_sum fun e _ => mul_le_of_le_one_right (lp.law.nonneg e) ?_
    rw [(passGridCosts.1 e).2]
    exact (div_le_one (Nat.cast_pos.mpr hM)).mpr (Nat.cast_le.mpr (passGridCosts.1 e).1)
  obtain ⟨low, high⟩ := hallScan_estimate hM nn hi ok
  refine ⟨le.trans low, high.trans ((add_le_add_left gap _).trans ?_)⟩
  rw [add_assoc]
  refine add_le_add_right ?_ _
  simp only [M, n, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  have pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  field_simp
  linarith

end WhichStep.Joint
