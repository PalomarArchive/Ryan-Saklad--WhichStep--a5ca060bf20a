module

public import WhichStep.Joint.Certainty
public import WhichStep.Joint.CommonHoldsStatement

/-! # Two tables that need different holds -/

@[expose] public section

namespace WhichStep.Joint.CommonHolds

open Basic.Sequence Basic.Probability Structural

theorem rows : IsRowStochastic kernel := by
  refine IsRowStochastic.mk (fun h b => ?_) (fun h => ?_)
  · unfold kernel
    split_ifs <;> norm_num
  · unfold kernel
    split_ifs <;> simp [Fin.sum_univ_three]
    norm_num

/-- Away from the changed histories the answer is zero. -/
theorem support_zero {h : List (Fin 3)} (h1 : h ≠ [1]) (h2 : ¬ (h = [1, 1] ∨ h = [1, 2]))
    (b : Fin 3) : 0 < kernel h b ↔ b = 0 := by
  unfold kernel
  rw [ite_eq_right h1, ite_eq_right h2]
  split <;> simp_all

theorem observed : Observed kernel record := by
  intro i
  refine (support_zero ?_ ?_ _).mpr rfl <;> fin_cases i <;> decide

theorem failed : success (List.ofFn record) = false := by decide

/-- The successful transcripts. -/
theorem accept {x : Fin 3 → Fin 3} (win : success (List.ofFn x) = true) :
    x 0 = 1 ∧ ((x 1 = 1 ∧ x 2 = 0) ∨ (x 1 = 2 ∧ x 2 = 1)) := by
  have eq : List.ofFn x = [x 0, x 1, x 2] := by simp [List.ofFn_succ]
  unfold success at win
  rw [decide_eq_true_eq, eq] at win
  simp only [List.cons.injEq, and_true] at win
  rcases win with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact ⟨a, .inl ⟨b, c⟩⟩
  · exact ⟨a, .inr ⟨b, c⟩⟩

theorem past (x : Fin 3 → Fin 3) :
    before [] x 0 = [] ∧ before [] x 1 = [x 0] ∧ before [] x 2 = [x 0, x 1] := by
  simp [← prior_history, List.ofFn_succ]

variable {u : List (Fin 3) → Fin 3}

/-- At every table that fits the record the first step passes. -/
theorem passes (valid : Legal kernel record u) :
    Pass success ({0} : Finset (Fin 3)) u := by
  have second : u [1] = 1 ∨ u [1] = 2 := by
    have pos := (valid.1 [1] (by decide)).1
    have ne : u [1] ≠ 0 := by
      intro eq
      rw [eq] at pos
      unfold kernel at pos
      rw [ite_eq_left rfl, ite_eq_left rfl] at pos
      exact lt_irrefl _ pos
    generalize u [1] = b at ne ⊢
    revert ne
    revert b
    decide
  have third : u [1, 2] = 1 := by
    have pos := (valid.1 [1, 2] (by decide)).1
    by_contra ne
    unfold kernel at pos
    rw [ite_eq_right (by decide), ite_eq_left (.inr rfl), ite_eq_right ne] at pos
    exact lt_irrefl _ pos
  rw [pass_iff_edited valid failed]
  rcases second with one | two
  · refine ⟨![1, 1, 0], by decide, fun i changed => ?_⟩
    obtain ⟨_, p1, _⟩ := past ![1, 1, 0]
    fin_cases i
    · decide
    · exact absurd (by rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, p1]; exact one.symm)
        changed.2
    · exact absurd rfl changed.1
  · refine ⟨![1, 2, 1], by decide, fun i changed => ?_⟩
    obtain ⟨_, p1, p2⟩ := past ![1, 2, 1]
    fin_cases i
    · decide
    · exact absurd (by rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, p1]; exact two.symm)
        changed.2
    · exact absurd (by rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, p2]; exact third.symm)
        changed.2

/-- The table with the second answer `b` after the changed first token. -/
def table (b : Fin 3) : List (Fin 3) → Fin 3 := fun h =>
  if h = [1] then b else if h = [1, 1] ∨ h = [1, 2] then 1 else 0

theorem table_legal {b : Fin 3} (ne : b ≠ 0) : Legal kernel record (table b) := by
  refine ⟨fun h _ => ⟨?_, ?_⟩, fun h long => ?_⟩
  · by_cases h1 : h = [1]
    · subst h1
      unfold table kernel
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right ne]
      norm_num
    · by_cases h2 : h = [1, 1] ∨ h = [1, 2]
      · unfold table kernel
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2, ite_eq_left rfl]
        norm_num
      · refine (support_zero h1 h2 _).mpr ?_
        unfold table
        rw [ite_eq_right h1, ite_eq_right h2]
  · rintro i rfl
    unfold table
    rw [ite_eq_right (by fin_cases i <;> decide), ite_eq_right (by fin_cases i <;> decide)]
    rfl
  · have h1 : h ≠ [1] := by
      rintro rfl
      exact absurd long (by decide)
    have h2 : ¬ (h = [1, 1] ∨ h = [1, 2]) := by
      rintro (rfl | rfl) <;> exact absurd long (by decide)
    unfold table
    rw [ite_eq_right h1, ite_eq_right h2]
    rfl

/-- The transcript after an edit with holds follows the table where nothing is set. -/
theorem follows (u : List (Fin 3) → Fin 3) (d : Act (Value (Fin 3) (T := 3))) (i : Fin 3)
    (free : d (some i) = none) :
    let x : Fin 3 → Fin 3 := fun j => (model 3 success).solve u d (some j)
    x i = u (before [] x i) := by
  intro x
  rw [← prior_history]
  exact (model 3 success).solve_free free

/-- If the third step is on the list, take the table with the second answer `2`. Otherwise take
the one with the second answer `1`. -/
theorem fails (a : Fin 3) (H : Finset (Fin 3)) : ∃ u, Legal kernel record u ∧
    ((model 3 success).solve u (editHold record 0 a H) none : Bool) = false := by
  let b : Fin 3 := if 2 ∈ H then 2 else 1
  have ne : b ≠ 0 := by
    unfold b
    split <;> decide
  refine ⟨table b, table_legal ne, ?_⟩
  let d := editHold record 0 a H
  let x : Fin 3 → Fin 3 := fun j => (model 3 success).solve (table b) d (some j)
  have out : ((model 3 success).solve (table b) d none : Bool) = success (List.ofFn x) :=
    (model 3 success).solve_free rfl
  rw [show editHold record 0 a H = d from rfl, out]
  by_contra win
  obtain ⟨first, rest⟩ := accept (Bool.eq_true_of_not_eq_false win)
  obtain ⟨_, p1, p2⟩ := past x
  have held (i : Fin 3) (hi : i ≠ 0) (mem : i ∈ H) : x i = 0 :=
    (model 3 success).solve_set (d := d) (i := some i)
      ((ite_eq_right hi).trans (ite_eq_left mem))
  have free (i : Fin 3) (hi : i ≠ 0) (mem : i ∉ H) : x i = table b (before [] x i) :=
    follows (table b) d i ((ite_eq_right hi).trans (ite_eq_right mem))
  -- the second step ran freely, since its token is not the recorded one
  have second : x 1 = b := by
    have run : (1 : Fin 3) ∉ H := by
      intro mem
      have zero := held 1 (by decide) mem
      rcases rest with h | h
      · exact absurd (h.1.symm.trans zero) (by decide)
      · exact absurd (h.1.symm.trans zero) (by decide)
    rw [free 1 (by decide) run, p1, first]
    rfl
  by_cases mem : (2 : Fin 3) ∈ H
  · have two : x 1 = 2 := second.trans (ite_eq_left mem)
    have zero := held 2 (by decide) mem
    rcases rest with h | h
    · exact absurd (h.1.symm.trans two) (by decide)
    · exact absurd (h.2.symm.trans zero) (by decide)
  · have one : x 1 = 1 := second.trans (ite_eq_right mem)
    have last : x 2 = 1 := by
      rw [free 2 (by decide) mem, p2, first, one]
      rfl
    rcases rest with h | h
    · exact absurd (h.2.symm.trans last) (by decide)
    · exact absurd (h.1.symm.trans one) (by decide)

end WhichStep.Joint.CommonHolds

namespace WhichStep.Joint

open CommonHolds in
theorem no_common_holds : NoCommonHolds := by
  refine ⟨rows, observed, failed, fun v => ?_, fun a H => (possible_iff rows _ _).mpr (fails a H)⟩
  rw [sure_iff rows]
  intro u valid
  exact (fixed_true v success {0} u).mpr ⟨rfl, passes valid⟩

end WhichStep.Joint
