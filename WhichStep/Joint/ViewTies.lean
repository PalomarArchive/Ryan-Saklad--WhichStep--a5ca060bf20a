module

public import WhichStep.Joint.Certainty
public import WhichStep.Joint.ViewSupport
public import WhichStep.Joint.ViewTiesStatement

/-! # The marks ignore ties that only the draw reveals

With tied answers `b` after both changed tokens, the change to `b` succeeds. A table with the
answers `2` after `1` and `1` after `2` passes no test, and the marks have to allow it.
-/

@[expose] public section

namespace WhichStep.Joint.ViewTies

open Basic.Sequence Basic.Probability

theorem rows : IsRowStochastic kernel := by
  refine IsRowStochastic.mk (fun h b => ?_) (fun h => ?_)
  · unfold kernel
    split_ifs <;> norm_num
  · unfold kernel
    split_ifs <;> simp [Fin.sum_univ_three]
    norm_num

/-- After a changed first token the answer is `1` or `2`. -/
theorem support_tied {h : List (Fin 3)} (h1 : h = [1] ∨ h = [2]) (b : Fin 3) :
    0 < kernel h b ↔ b ≠ 0 := by
  unfold kernel
  rw [ite_eq_left h1]
  split <;> simp_all

/-- Elsewhere the answer is zero. -/
theorem support_zero {h : List (Fin 3)} (h1 : ¬ (h = [1] ∨ h = [2])) (b : Fin 3) :
    0 < kernel h b ↔ b = 0 := by
  unfold kernel
  rw [ite_eq_right h1]
  split <;> simp_all

theorem past (x : Fin 2 → Fin 3) : before [] x 0 = [] ∧ before [] x 1 = [x 0] := by
  simp [← prior_history, List.ofFn_succ]

theorem observed : Observed kernel record := by
  intro i
  refine (support_zero ?_ _).mpr rfl
  fin_cases i <;> decide

theorem failed : success (List.ofFn record) = false := by decide

variable {u : List (Fin 3) → Fin 3}

/-- The first step passes if the answer repeats the changed first token. -/
theorem pass_first (valid : Legal kernel record u) :
    Pass success ({0} : Finset (Fin 2)) u ↔ u [1] = 1 ∨ u [2] = 2 := by
  rw [pass_iff_edited valid failed]
  constructor
  · rintro ⟨x, win, paid⟩
    have eq : List.ofFn x = [x 0, x 1] := by simp [List.ofFn_succ]
    have natural (ne : x 1 ≠ 0) : x 1 = u [x 0] := by
      by_contra other
      have mem := paid 1 ⟨ne, by rw [(past x).2]; exact other⟩
      exact absurd mem (by decide)
    unfold success at win
    rw [decide_eq_true_eq, eq] at win
    simp only [List.cons.injEq, and_true] at win
    rcases win with ⟨a, b⟩ | ⟨a, b⟩
    · have n := natural (by rw [b]; decide)
      rw [a, b] at n
      exact .inl n.symm
    · have n := natural (by rw [b]; decide)
      rw [a, b] at n
      exact .inr n.symm
  · have use (b : Fin 3) (win : success (List.ofFn ![b, b]) = true) (eq : u [b] = b) :
        ∃ x, success (List.ofFn x) = true ∧ ∀ i, Edited record u x i → i ∈ ({0} : Finset _) := by
      refine ⟨![b, b], win, fun i changed => ?_⟩
      fin_cases i
      · decide
      · exact absurd (by rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, (past _).2]; exact eq.symm)
          changed.2
    rintro (one | two)
    · exact use 1 (by decide) one
    · exact use 2 (by decide) two

/-- Which legal tables let the first step pass. -/
theorem within_first (valid : Legal kernel record u) :
    Within success ({0} : Finset (Fin 2)) 1 u ↔ u [1] = 1 ∨ u [2] = 2 := by
  rw [← pass_first valid]
  exact within_all success {0} u

/-- The table with the answers `b` after `1` and `c` after `2`. -/
def table (b c : Fin 3) : List (Fin 3) → Fin 3 := fun h =>
  if h = [1] then b else if h = [2] then c else 0

theorem table_zero (b c : Fin 3) {h : List (Fin 3)} (h1 : ¬ (h = [1] ∨ h = [2])) :
    table b c h = 0 := by
  unfold table
  rw [ite_eq_right fun e => h1 (.inl e), ite_eq_right fun e => h1 (.inr e)]

theorem table_support {b c : Fin 3} (hb : b ≠ 0) (hc : c ≠ 0) (h : List (Fin 3)) :
    0 < kernel h (table b c h) := by
  by_cases h1 : h = [1] ∨ h = [2]
  · refine (support_tied h1 _).mpr ?_
    rcases h1 with rfl | rfl
    · exact hb
    · exact hc
  · exact (support_zero h1 _).mpr (table_zero b c h1)

theorem factual_free (i : Fin 2) : ¬ (before [] record i = [1] ∨ before [] record i = [2]) := by
  fin_cases i <;> decide

theorem table_legal {b c : Fin 3} (hb : b ≠ 0) (hc : c ≠ 0) :
    Legal kernel record (table b c) := by
  refine ⟨fun h _ => ⟨table_support hb hc h, ?_⟩, fun h long => ?_⟩
  · rintro i rfl
    exact table_zero b c (factual_free i)
  · refine table_zero b c ?_
    rintro (rfl | rfl) <;> exact absurd long (by decide)

/-! ## The two views -/

theorem merge_other (deep : Bool) {h : List (Fin 3)} (h1 : ¬ (h = [1] ∨ h = [2])) :
    ¬ (merge deep h = [1] ∨ merge deep h = [2]) := by
  match h with
  | [] => rintro (e | e) <;> cases e
  | [a] =>
    revert h1
    revert a
    cases deep <;> decide
  | [a, b] =>
    clear h1
    revert a b
    cases deep <;> decide
  | _ :: _ :: _ :: _ => rintro (e | e) <;> cases e

/-- Histories with the same visible state have the same law. -/
def view (deep : Bool) : View kernel where
  rep := merge deep
  len h := by
    match h with
    | [] => rfl
    | [a] => revert a; cases deep <;> decide
    | [a, b] => revert a b; cases deep <;> decide
    | _ :: _ :: _ :: _ => rfl
  fixed h := by
    match h with
    | [] => rfl
    | [a] => revert a; cases deep <;> decide
    | [a, b] => revert a b; cases deep <;> decide
    | _ :: _ :: _ :: _ => rfl
  law h := by
    funext b
    by_cases h1 : h = [1] ∨ h = [2]
    · have h2 : merge deep h = [1] ∨ merge deep h = [2] := by
        rcases h1 with rfl | rfl
        · exact .inl rfl
        · exact .inl rfl
      unfold kernel
      rw [ite_eq_left h1, ite_eq_left h2]
    · unfold kernel
      rw [ite_eq_right h1, ite_eq_right (merge_other deep h1)]

theorem table_tied (deep : Bool) (b : Fin 3) : (view deep).respects (table b b) := by
  intro h
  change table b b (merge deep h) = table b b h
  by_cases h1 : h = [1] ∨ h = [2]
  · rcases h1 with rfl | rfl <;> rfl
  · rw [table_zero b b h1, table_zero b b (merge_other deep h1)]

/-- The crossed table uses only answers that the marks have to allow. -/
theorem crossed (deep : Bool) (h : List (Fin 3)) :
    (view deep).permitted record h (table 2 1 h) := by
  refine ⟨table_support (by decide) (by decide) h, fun i eq => ?_⟩
  by_cases h1 : h = [1] ∨ h = [2]
  · exfalso
    apply merge_other deep (factual_free i)
    rw [show merge deep (before [] record i) = merge deep h from eq.symm]
    rcases h1 with rfl | rfl
    · exact .inl rfl
    · exact .inl rfl
  · exact table_zero 2 1 h1

end WhichStep.Joint.ViewTies

namespace WhichStep.Joint

open ViewTies in
theorem tie_matters : TieMatters := by
  have loses : ¬ Within success ({0} : Finset (Fin 2)) 1 (table 2 1) := by
    rw [within_first (table_legal (by decide) (by decide))]
    decide
  refine ⟨rows, observed, failed, ?_, fun deep => ⟨view deep, rfl, ?_, ?_, ?_, ?_, fun a => ?_⟩⟩
  · rw [sure_iff rows]
    exact fun all => loses (all _ (table_legal (by decide) (by decide)))
  · change (∀ h : List (Fin 3), h.length = 2 → success (merge deep h) = success h) ↔ _
    cases deep with
    | false =>
      refine iff_of_true (fun h len => ?_) rfl
      obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp len
      revert a b
      decide
    | true => exact iff_of_false (fun all => absurd (all [2, 2] rfl) (by decide)) (by decide)
  · change (∀ (h : List (Fin 3)) a, h.length < 2 →
      merge deep (merge deep h ++ [a]) = merge deep (h ++ [a])) ↔ _
    cases deep with
    | false =>
      exact iff_of_false (fun all => absurd (all [2] 0 (by decide)) (by decide)) (by decide)
    | true =>
      refine iff_of_true (fun h a len => ?_) rfl
      match h with
      | [] => rfl
      | [b] => revert a b; decide
      | _ :: _ :: _ => exact absurd len (by simp)
  · rw [(view_support rows (view deep) record _).1]
    intro u valid tied
    rw [within_first valid]
    have same : u [1] = u [2] := tied [2]
    have second := (support_tied (.inl rfl) _).mp (valid.1 [1] (by decide)).1
    rw [← same]
    generalize u [1] = b at second ⊢
    revert second
    revert b
    decide
  · intro mark
    apply loses
    rw [← play_iff_within (table_legal (by decide) (by decide)) failed]
    exact compare_games _ _ _ _ _ 1 (fun h n k _ _ ih win => ih _ (win _ (crossed deep h)))
      (Nat.zero_add _) le_rfl mark
  · rw [(view_support rows (view deep) record _).2]
    let b : Fin 3 := if a = 1 then 2 else 1
    have ne : b ≠ 0 := by
      unfold b
      split <;> decide
    refine ⟨table b b, table_legal ne ne, table_tied deep b, ?_⟩
    unfold b
    revert a
    decide

end WhichStep.Joint
