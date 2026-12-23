module

public import WhichStep.Replay.RescueFewStatesGrid
public import WhichStep.Replay.RescueProgramCount
public import WhichStep.Replay.RescueStateGridCountStatement

/-! # Correctness and cost of the counted pass with a transition test -/

@[expose] public section

namespace WhichStep.Replay.StateAgent

open Counted Finset

variable {V X : Type} [Fintype X] [DecidableEq X] {N D B : ℕ}

omit [DecidableEq X] in
private theorem terminal_value (good : X → Bool) (w : GridTable X N) :
    (terminalMatch good w).value = true ↔
      w = fun x y => if good x = false ∧ good y = true then Fin.last N else 0 := by
  simp [terminalMatch, funext_iff]
  exact ⟨fun h x y => of_decide_eq_true (h x y), fun h x y => decide_eq_true (h x y)⟩

private theorem scan_value {marks : GridTable X N → Bool} {S : Finset (GridTable X N)}
    (ok : ∀ w, marks w = true ↔ w ∈ S) {x y : X} {i j : Fin (N + 1)}
    (lo : IsLeast ((fun w : GridTable X N => w x y) '' S) i)
    (hi : IsGreatest ((fun w : GridTable X N => w x y) '' S) j) :
    (scanEnds marks x y).value = (i.val, j.val) := by
  obtain ⟨a, ha, va⟩ := lo.1
  obtain ⟨b, hb, vb⟩ := hi.1
  change (univ.fold min N (fun w => if marks w then (w x y).val else N),
    univ.sup (fun w => if marks w then (w x y).val else 0)) = _
  apply Prod.ext
  · apply le_antisymm
    · apply (fold_min_le _).mpr
      exact Or.inr ⟨a, mem_univ _, by simp [(ok _).mpr ha, va]⟩
    · apply (le_fold_min _).mpr
      refine ⟨Nat.le_of_lt_succ i.isLt, ?_⟩
      intro w _
      split
      · next h => exact lo.2 ⟨w, (ok w).mp h, rfl⟩
      · exact Nat.le_of_lt_succ i.isLt
  · apply le_antisymm
    · apply Finset.sup_le
      intro w _
      split
      · next h => exact hi.2 ⟨w, (ok w).mp h, rfl⟩
      · exact Nat.zero_le _
    · exact le_sup_of_le (mem_univ b) (by simp [(ok _).mpr hb, vb])

private theorem scan_count (marks : GridTable X N → Bool) (x y : X) (hn : N ≤ B)
    (hg : (N + 1) ^ (Fintype.card X ^ 2) ≤ B) :
    (scanEnds marks x y).steps = 8 * (N + 1) ^ (Fintype.card X ^ 2) ∧
    (scanEnds marks x y).largest ≤ B := by
  have card : Fintype.card (GridTable X N) ≤ B := (card_gridTable X N).trans_le hg
  constructor
  · simp only [scanEnds, bind_steps, least_steps, greatest_steps, pure_steps, look_steps,
      sum_const, card_univ, card_gridTable, smul_eq_mul]
    ring
  · exact max_le (max_le hn (max_le card (Finset.sup_le fun _ _ => Nat.zero_le _)))
      (max_le (max_le card (Finset.sup_le fun _ _ => Nat.zero_le _)) (Nat.zero_le _))

variable [Fintype V] [DecidableEq V] {A : StateAgent V X} {M : ℕ → X → V → ℕ}

private theorem gridRound_spec {r : ℕ} (marks : GridTable X N → Bool)
    (hg : (N + 1) ^ (Fintype.card X ^ 2) ≤ B)
    (test : ∀ w' w : GridTable X N, let t := testTransitions D (M r) (A.next r) w' w
      (t.value = true ↔ (A.gridProgram N r w' w).IsSolvable) ∧
      t.steps ≤ transitionWork (Fintype.card X) (Fintype.card V) ∧ t.largest ≤ B) :
    let T := stateGridRound D (M r) (A.next r) marks
    let G := (N + 1) ^ (Fintype.card X ^ 2)
    (∀ w, T.value w = true ↔ ∃ w', marks w' = true ∧ (A.gridProgram N r w' w).IsSolvable) ∧
    T.steps ≤ G * (G * (transitionWork (Fintype.card X) (Fintype.card V) + 3) + 1) ∧
    T.largest ≤ B := by
  have card : Fintype.card (GridTable X N) ≤ B := (card_gridTable X N).trans_le hg
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro w
    simp only [stateGridRound, table_value, search_value, bind_value, look_value]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := of_decide_eq_true h
      obtain ⟨marked, passed⟩ := Bool.and_eq_true_iff.mp hi
      exact ⟨i, marked, (test i w).1.mp passed⟩
    · rintro ⟨i, hi, sol⟩
      exact decide_eq_true ⟨i, Bool.and_eq_true_iff.mpr ⟨hi, (test i w).1.mpr sol⟩⟩
  · rw [← card_gridTable X N, ← card_univ, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun w _ => Nat.add_le_add_right ?_ _
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun w' _ => ?_
    simp only [bind_steps, look_steps]
    have h := (test w' w).2.1
    omega
  · exact table_largest_le card fun w => search_largest_le card fun w' =>
      max_le (Nat.zero_le _) (max_le (test w' w).2.2 (Nat.zero_le _))

private theorem gridPass_spec (hg : (N + 1) ^ (Fintype.card X ^ 2) ≤ B)
    (hk : Fintype.card X ^ 2 ≤ B) (hn : N ≤ B) (m r : ℕ) (hr : r + m ≤ B)
    (test : ∀ s, r ≤ s → s < r + m → ∀ w' w : GridTable X N,
      let t := testTransitions D (M s) (A.next s) w' w
      (t.value = true ↔ (A.gridProgram N s w' w).IsSolvable) ∧
      t.steps ≤ transitionWork (Fintype.card X) (Fintype.card V) ∧ t.largest ≤ B) :
    let T := gridPass N D M A.next A.good m r
    (∀ w, T.value w = true ↔ w ∈ A.gridTables N m r) ∧
    T.steps ≤ gridWork (Fintype.card X) (Fintype.card V) N m ∧ T.largest ≤ B := by
  classical
  induction m generalizing r with
  | zero =>
    dsimp only
    rw [gridPass]
    refine ⟨?_, ?_, ?_⟩
    · intro w
      simp only [bind_value, table_value, terminal_value, gridTables, mem_singleton]
    · simp only [bind_steps, number_steps, table_steps, terminalMatch, search_steps,
        look_steps, sum_const, card_univ, Fintype.card_prod, card_gridTable, smul_eq_mul,
        gridWork, zero_mul, add_zero, sq]
      exact le_rfl
    · have hxx : Fintype.card (X × X) ≤ B := by simpa [sq] using hk
      exact max_le hn (table_largest_le ((card_gridTable X N).trans_le hg) fun _ =>
        max_le (search_largest_le hxx (fun _ => Nat.zero_le _)) (Nat.zero_le _))
  | succ m ih =>
    obtain ⟨old, work, bound⟩ := ih (r + 1) (by omega) (fun s a b => test s (by omega) (by omega))
    obtain ⟨now, roundWork, roundBound⟩ := gridRound_spec
      (gridPass N D M A.next A.good m (r + 1)).value hg (test r le_rfl (by omega))
    dsimp only
    rw [gridPass]
    refine ⟨?_, ?_, ?_⟩
    · intro w
      simp only [bind_value, number_value, now, old, gridTables, mem_filter, mem_univ, true_and]
    · simp only [bind_steps, number_steps, number_value]
      unfold gridWork at work ⊢
      dsimp only at work ⊢
      rw [Nat.succ_mul]
      omega
    · exact max_le (show r + 1 ≤ B by omega) (max_le bound roundBound)

/-- The complete grid pass reduces to the correctness and cost of the integer
transition test. The work bound includes both scans and every tested pair of tables. -/
theorem rescueGridCount_of_test (test : TransitionTest) : RescueGridCount := by
  intro V X _ _ _ _ A M N D m ε h h' hD hN mesh len legal rational
  let k := Fintype.card X
  let q := Fintype.card V
  let G := (N + 1) ^ (k ^ 2)
  let b := gridBits k q N D (h.length + m)
  let B := 2 ^ b - 1
  have small (a : ℕ) : a.size ≤ b ↔ a ≤ B := by
    rw [Nat.size_le]
    have := Nat.two_pow_pos b
    unfold B
    omega
  have limit : transitionBits k q N D ≤ b ∧ (h.length + m).size ≤ b ∧
      N.size ≤ b ∧ (k ^ 2).size ≤ b ∧ G.size ≤ b := by
    simpa only [gridBits, max_le_iff, G] using
      (show gridBits k q N D (h.length + m) ≤ b from le_rfl)
  obtain ⟨lt, ltTime, ltN, ltK, ltG⟩ := limit
  have hn := (small _).mp ltN
  have hg := (small _).mp ltG
  have pass := gridPass_spec (A := A) (M := M) (D := D) hg ((small _).mp ltK) hn m h.length
    ((small _).mp ltTime) (fun s a c w' w => by
      obtain ⟨ok, work, bits⟩ := test A s D (M s) hD hN (legal s) (rational s a c) w' w
      exact ⟨ok, work, (small _).mp (bits.trans lt)⟩)
  obtain ⟨marks, work, bound⟩ := pass
  obtain ⟨scans, last⟩ := scan_count (gridPass N D M A.next A.good m h.length).value
    (A.state h) (A.state h') hn hg
  obtain ⟨low, high, range, i, j, lo, hi, first, second⟩ :=
    stateRangeOnGrid A legal hN mesh len
  have value := scan_value marks lo hi
  refine ⟨Nat.add_le_add work scans.le, (small _).mpr (max_le bound last),
    low, high, range, ?_⟩
  simp only [gridEnds, bind_value, value]
  exact ⟨first, second⟩

end WhichStep.Replay.StateAgent
