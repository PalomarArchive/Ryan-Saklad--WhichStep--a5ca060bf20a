module

public import WhichStep.Joint.Certainty
public import WhichStep.Joint.PartsStatement

/-! # Three proposed steps without a fixed proper part

At every legal table the answers are fixed except those after a nonzero first token. Reading off
the edited steps of the two successful transcripts gives the pairs that pass.
-/

@[expose] public section

namespace WhichStep.Joint.Parts

open Basic.Sequence Basic.Probability

theorem rows : IsRowStochastic kernel := by
  refine IsRowStochastic.mk (fun h b => ?_) (fun h => ?_)
  · unfold kernel
    split <;> split <;> norm_num
  · unfold kernel
    split <;> simp [Fin.sum_univ_three]
    norm_num

/-- Away from the histories of one nonzero token the answer is zero. -/
theorem support_zero {h : List (Fin 3)} (h1 : ¬ ∃ a, a ≠ 0 ∧ h = [a]) (b : Fin 3) :
    0 < kernel h b ↔ b = 0 := by
  unfold kernel
  rw [ite_eq_right h1]
  split <;> simp_all

theorem observed : Observed kernel record := by
  intro i
  refine (support_zero ?_ _).mpr rfl
  rintro ⟨a, ne, eq⟩
  fin_cases i <;> simp [before, record] at eq
  exact ne eq.symm

theorem failed : success (List.ofFn record) = false := by decide

variable {u : List (Fin 3) → Fin 3}

theorem zero_answer (valid : Legal kernel record u) {h : List (Fin 3)} (short : h.length < 4)
    (h1 : ¬ ∃ a, a ≠ 0 ∧ h = [a]) : u h = 0 :=
  (support_zero h1 _).mp (valid.1 h short).1

theorem free_answer (valid : Legal kernel record u) : u [1] = 1 ∨ u [1] = 2 := by
  have pos := (valid.1 [1] (by decide)).1
  have ne : u [1] ≠ 0 := by
    intro eq
    rw [eq] at pos
    unfold kernel at pos
    rw [ite_eq_left ⟨1, by decide, rfl⟩, ite_eq_left rfl] at pos
    exact lt_irrefl _ pos
  generalize u [1] = b at ne ⊢
  revert ne
  revert b
  decide

/-- The passing groups without the second step. -/
theorem pass_iff_pair (valid : Legal kernel record u) {D : Finset (Fin 4)} (out : 1 ∉ D) :
    Pass success D u ↔ (u [1] = 1 ∧ 0 ∈ D ∧ 2 ∈ D) ∨ (u [1] = 2 ∧ 0 ∈ D ∧ 3 ∈ D) := by
  have r0 : u [] = 0 := zero_answer valid (by decide) (by rintro ⟨a, _, eq⟩; cases eq)
  have r2 (a b : Fin 3) : u [a, b] = 0 :=
    zero_answer valid (by simp) (by rintro ⟨a, _, eq⟩; cases eq)
  have r3 (a b c : Fin 3) : u [a, b, c] = 0 :=
    zero_answer valid (by simp) (by rintro ⟨a, _, eq⟩; cases eq)
  have past (x : Fin 4 → Fin 3) : before [] x 0 = [] ∧ before [] x 1 = [x 0] ∧
      before [] x 2 = [x 0, x 1] ∧ before [] x 3 = [x 0, x 1, x 2] := by
    simp [← prior_history, List.ofFn_succ]
  rw [pass_iff_edited valid failed]
  have accept (x : Fin 4 → Fin 3) : success (List.ofFn x) = true ↔
      x = ![1, 1, 1, 0] ∨ x = ![1, 2, 0, 1] := by
    unfold success
    rw [decide_eq_true_eq]
    refine or_congr ?_ ?_
    · rw [show ([1, 1, 1, 0] : List (Fin 3)) = List.ofFn ![1, 1, 1, 0] from rfl,
        List.ofFn_inj]
    · rw [show ([1, 2, 0, 1] : List (Fin 3)) = List.ofFn ![1, 2, 0, 1] from rfl,
        List.ofFn_inj]
  constructor
  · rintro ⟨x, win, paid⟩
    rcases (accept x).mp win with rfl | rfl
    · left
      obtain ⟨p0, p1, p2, p3⟩ := past ![1, 1, 1, 0]
      refine ⟨?_, paid 0 ⟨by decide, ?_⟩, paid 2 ⟨by decide, ?_⟩⟩
      · by_contra ne
        exact out (paid 1 ⟨by decide, by rw [p1]; exact fun eq => ne eq.symm⟩)
      · rw [p0, r0]
        decide
      · rw [p2, r2]
        decide
    · right
      obtain ⟨p0, p1, p2, p3⟩ := past ![1, 2, 0, 1]
      refine ⟨?_, paid 0 ⟨by decide, ?_⟩, paid 3 ⟨by decide, ?_⟩⟩
      · by_contra ne
        exact out (paid 1 ⟨by decide, by rw [p1]; exact fun eq => ne eq.symm⟩)
      · rw [p0, r0]
        decide
      · rw [p3, r3]
        decide
  · rintro (⟨answer, m0, m2⟩ | ⟨answer, m0, m3⟩)
    · refine ⟨![1, 1, 1, 0], (accept _).mpr (.inl rfl), fun i changed => ?_⟩
      obtain ⟨p0, p1, p2, p3⟩ := past ![1, 1, 1, 0]
      fin_cases i
      · exact m0
      · exact absurd (by rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, p1]; exact answer.symm)
          changed.2
      · exact m2
      · exact absurd rfl changed.1
    · refine ⟨![1, 2, 0, 1], (accept _).mpr (.inr rfl), fun i changed => ?_⟩
      obtain ⟨p0, p1, p2, p3⟩ := past ![1, 2, 0, 1]
      fin_cases i
      · exact m0
      · exact absurd (by rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, p1]; exact answer.symm)
          changed.2
      · exact absurd rfl changed.1
      · exact m3

/-- Both answers after the token `1` occur at legal tables. -/
theorem exists_answer {b : Fin 3} (ne : b ≠ 0) : ∃ u, Legal kernel record u ∧ u [1] = b := by
  let u : List (Fin 3) → Fin 3 := fun h => if h = [1] ∨ h = [2] then b else 0
  refine ⟨u, ⟨fun h _ => ⟨?_, ?_⟩, fun h long => ?_⟩, rfl⟩
  · by_cases one : ∃ a, a ≠ 0 ∧ h = [a]
    · have here : h = [1] ∨ h = [2] := by
        obtain ⟨a, ha, rfl⟩ := one
        revert a
        decide
      simp only [u, ite_eq_left here]
      unfold kernel
      rw [ite_eq_left one, ite_eq_right ne]
      norm_num
    · refine (support_zero one _).mpr (ite_eq_right ?_)
      rintro (rfl | rfl)
      · exact one ⟨1, by decide, rfl⟩
      · exact one ⟨2, by decide, rfl⟩
  · rintro i rfl
    refine ite_eq_right ?_
    fin_cases i <;> simp [before, record]
  · refine ite_eq_right ?_
    rintro (rfl | rfl) <;> exact absurd long (by decide)

end WhichStep.Joint.Parts

namespace WhichStep.Joint

/-- The table decides which pair passes, so no proper part passes everywhere. -/
theorem part_varies : PartVaries := by
  have which (u) (valid : Legal Parts.kernel Parts.record u) :
      (u [1] = 1 ∧ Pass Parts.success ({0, 2} : Finset (Fin 4)) u ∧
        ¬ Pass Parts.success ({0, 3} : Finset (Fin 4)) u) ∨
      (u [1] = 2 ∧ Pass Parts.success ({0, 3} : Finset (Fin 4)) u ∧
        ¬ Pass Parts.success ({0, 2} : Finset (Fin 4)) u) := by
    rw [Parts.pass_iff_pair valid (by decide), Parts.pass_iff_pair valid (by decide)]
    rcases Parts.free_answer valid with eq | eq <;> rw [eq] <;> decide
  refine ⟨Parts.rows, Parts.observed, Parts.failed, ?_, which, ?_⟩
  · rw [← (group_test Parts.rows Parts.observed Parts.failed _ 2).1, sure_iff Parts.rows]
    intro u valid
    rcases which u valid with ⟨_, pass, _⟩ | ⟨_, pass, _⟩
    · exact ⟨{0, 2}, by decide, by decide, pass⟩
    · exact ⟨{0, 3}, by decide, by decide, pass⟩
  · intro D proper all
    have out : (1 : Fin 4) ∉ D := fun mem => absurd (proper.1 mem) (by decide)
    obtain ⟨u, valid, one⟩ := Parts.exists_answer (b := 1) (by decide)
    obtain ⟨w, ok, two⟩ := Parts.exists_answer (b := 2) (by decide)
    have first := (Parts.pass_iff_pair valid out).mp (all u valid)
    have second := (Parts.pass_iff_pair ok out).mp (all w ok)
    rw [one] at first
    rw [two] at second
    have a := first.resolve_right fun h => absurd h.1 (by decide)
    have b := second.resolve_left fun h => absurd h.1 (by decide)
    refine proper.2 fun i hi => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact a.2.1
    · exact a.2.2
    · exact b.2.2

end WhichStep.Joint
