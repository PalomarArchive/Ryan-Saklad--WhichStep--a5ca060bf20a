module

public import WhichStep.Joint.BackwardPassStatement
public import WhichStep.Joint.RowLaws

/-! # The vector of success probabilities for fixed row laws

Fix the laws `q` of the rows of all steps. The entry of `successVector` at a set `B` of histories
is the probability that some path from `B` ends in a success, if the rows are independent with
these laws.

* `successVector_step`: the vector before a step is the update of the vector after it with the row
  law of this step. The reason is that later steps do not depend on this row.
* `successVector_last`: at the end it is the vector of the grades.
* `rowMean_pass`: at the empty history it is the conditional probability that the group passes.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability
open Replay

variable {V : Type} {T : ℕ}

/-- Some path starts at a history of `B` and ends in a success, where the natural answers are the
rows `z`. A step of `D` takes any token on this path, and every other step takes the recorded or
the natural token. -/
def Succeeds (s : Fin T → V) (g : List V → Bool) (D : Finset (Fin T))
    (z : (r : Fin T) → StepRow V r) (n : ℕ) (B : Finset (Fin n → V)) : Prop :=
  ∃ x : Fin T → V, g (List.ofFn x) = true ∧
    (∃ y ∈ B, ∀ (i : Fin T) (lt : i.val < n), x i = y ⟨i, lt⟩) ∧
    ∀ i : Fin T, n ≤ i.val → i ∈ D ∨ x i = s i ∨ x i = z i (past x i)

section Paths

variable {s : Fin T → V} {g : List V → Bool} {D : Finset (Fin T)} {z : (r : Fin T) → StepRow V r}

/-- A path from depth `n` on does not read the rows of earlier steps. -/
theorem succeeds_congr {z' : (r : Fin T) → StepRow V r} {n : ℕ} {B : Finset (Fin n → V)}
    (same : ∀ i : Fin T, n ≤ i.val → z i = z' i) :
    Succeeds s g D z n B ↔ Succeeds s g D z' n B := by
  refine exists_congr fun x => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun i => imp_congr_right fun le => ?_
  rw [same i le]

variable [Fintype V]

theorem mem_nextTokens {r : Fin T} {row : StepRow V r} {x : Fin r → V} {a : V} :
    a ∈ nextTokens s D r row x ↔ r ∈ D ∨ a = s r ∨ a = row x := by
  classical
  by_cases h : r ∈ D <;> simp [nextTokens, h]

theorem mem_nextStarts {r : Fin T} {row : StepRow V r} {B : Finset (Fin r → V)}
    {y : Fin (r + 1) → V} :
    y ∈ nextStarts s D r row B ↔
      ∃ x ∈ B, ∃ a, (r ∈ D ∨ a = s r ∨ a = row x) ∧ Fin.snoc (α := fun _ => V) x a = y := by
  classical
  simp [nextStarts, mem_nextTokens]

/-- The first step of a path from depth `r` leads to one of the next starts. -/
theorem succeeds_step (r : Fin T) (B : Finset (Fin r → V)) :
    Succeeds s g D z r B ↔ Succeeds s g D z (r + 1) (nextStarts s D r (z r) B) := by
  constructor
  · rintro ⟨x, win, ⟨y, hy, agree⟩, path⟩
    have start : past x r = y := funext fun j => agree ⟨j, j.isLt.trans r.isLt⟩ j.isLt
    refine ⟨x, win, ⟨Fin.snoc y (x r), ?_, fun i lt => ?_⟩, fun i le => path i (by omega)⟩
    · refine mem_nextStarts.mpr ⟨y, hy, x r, ?_, rfl⟩
      have := path r le_rfl
      rwa [start] at this
    · by_cases early : i.val < r.val
      · rw [agree i early]
        simp [Fin.snoc, early]
      · have same : i = r := Fin.ext (by omega)
        subst same
        simp [Fin.snoc]
  · rintro ⟨x, win, ⟨y', hy', agree⟩, path⟩
    obtain ⟨y, hy, a, how, rfl⟩ := mem_nextStarts.mp hy'
    have before_r (i : Fin T) (lt : i.val < r.val) : x i = y ⟨i, lt⟩ := by
      rw [agree i (by omega)]
      simp [Fin.snoc, lt]
    have at_r : x r = a := by
      rw [agree r (by omega)]
      simp [Fin.snoc]
    have start : past x r = y := funext fun j => before_r ⟨j, j.isLt.trans r.isLt⟩ j.isLt
    refine ⟨x, win, ⟨y, hy, before_r⟩, fun i le => ?_⟩
    rcases Nat.lt_or_ge r.val i.val with lt | ge
    · exact path i lt
    · obtain rfl : i = r := Fin.ext (by omega)
      rw [start, at_r]
      exact how

omit [Fintype V] in
/-- At the end a path succeeds from `B` if `B` contains a success. -/
theorem succeeds_last (B : Finset (Fin T → V)) :
    Succeeds s g D z T B ↔ ∃ x ∈ B, g (List.ofFn x) = true := by
  constructor
  · rintro ⟨x, win, ⟨y, hy, agree⟩, -⟩
    obtain rfl : x = y := funext fun i => agree i i.isLt
    exact ⟨x, hy, win⟩
  · rintro ⟨x, hx, win⟩
    exact ⟨x, win, ⟨x, hx, fun _ _ => rfl⟩, fun i le => (i.isLt.not_ge le).elim⟩

omit [Fintype V] in
/-- A legal table passes with the group exactly if some path from the empty history succeeds. -/
theorem pass_iff_succeeds [Inhabited V] {K : TokenKernel V} (valid : Legal K s (assembled z))
    (fail : g (List.ofFn s) = false) :
    Pass g D (assembled z) ↔ Succeeds s g D z 0 {Fin.elim0} := by
  rw [pass_iff valid fail D]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  have natural (i : Fin T) : assembled z (before [] x i) = z i (past x i) := by
    rw [← ofFn_past, assembled_ofFn]
  simp only [natural]
  exact ⟨fun path => ⟨⟨_, Finset.mem_singleton_self _, fun i lt => (Nat.not_lt_zero _ lt).elim⟩,
    fun i _ => path i⟩, fun ⟨_, path⟩ i => path i (Nat.zero_le _)⟩

end Paths

/-! ### Vectors of success probabilities -/

section Vectors

variable [Fintype V] {s : Fin T → V} {g : List V → Bool} {D : Finset (Fin T)}
  {q : (r : Fin T) → StepRow V r → ℝ}

open Classical in
/-- The probabilities that some path from `B` succeeds, for all sets `B` of histories of length
`n`, if the rows are independent with the laws `q`. -/
noncomputable def successVector (s : Fin T → V) (g : List V → Bool) (D : Finset (Fin T))
    (q : (r : Fin T) → StepRow V r → ℝ) (n : ℕ) : StartVector V n :=
  fun B => eventMass (tensor q) {z | Succeeds s g D z n B}

open Classical in
/-- **One step back.** Give the row of step `r` the law `p` instead of `q r`. Then the vector before
this step is the update with `p` of the vector after it. -/
theorem successVector_update (r : Fin T) (one : ∑ z, q r z = 1) (p : StepRow V r → ℝ) :
    successVector s g D (Function.update q r p) r =
      stepBack s D r p (successVector s g D q (r + 1)) := by
  funext B
  rw [successVector, eventMass_tensor_update_row q r p one, stepBack]
  refine Finset.sum_congr rfl fun row _ => ?_
  congr 2
  ext z
  simp only [Set.mem_ofPred_eq]
  rw [succeeds_step, Function.update_self]
  exact succeeds_congr fun i le => Function.update_of_ne (fun e => by subst e; omega) _ _

open Classical in
/-- The vector before a step is the update of the vector after it. -/
theorem successVector_step (r : Fin T) (law : IsProbVec (q r)) :
    successVector s g D q r = stepBack s D r (q r) (successVector s g D q (r + 1)) := by
  rw [← successVector_update r law.sum_eq_one, Function.update_eq_self]

open Classical in
/-- At the end the vector consists of the grades. -/
theorem successVector_last (law : ∀ r, IsProbVec (q r)) :
    successVector s g D q T = gradeVector g T := by
  funext B
  simp only [successVector, succeeds_last, gradeVector]
  by_cases h : ∃ x ∈ B, g (List.ofFn x) = true
  · simp only [h, ite_true]
    rw [show {z : (r : Fin T) → StepRow V r | True} = Set.univ from Set.ofPred_true,
      eventMass_univ, (isProbVec_tensor law).sum_eq_one]
  · simp only [h, ite_false]
    rw [show {z : (r : Fin T) → StepRow V r | False} = ∅ from Set.ofPred_false, eventMass_empty]

variable [Inhabited V] {K : TokenKernel V}

omit [Inhabited V] in
/-- The answers in a row of positive probability are possible. Every single one has positive
probability, and the recorded history has the recorded answer. -/
theorem allowed_row (hs : Observed K s) {r : Fin T} {p : StepRow V r → ℝ}
    (hp : PosteriorRow K s r p) {row : StepRow V r} (pos : p row ≠ 0) (x : Fin r → V) :
    Allowed K s (List.ofFn x) (row x) := by
  classical
  constructor
  · refine lt_of_lt_of_le (mul_pos (hs r) ?_) (hp.cap x (row x))
    exact Finset.sum_pos' (fun z _ => hp.law.nonneg z) ⟨row, by simp,
      lt_of_le_of_ne (hp.law.nonneg _) pos.symm⟩
  · intro i fact
    obtain rfl : r = i := Fin.ext (by
      have := congrArg List.length fact
      simpa [length_before_nil] using this)
    have start : x = past s r := List.ofFn_injective (by rw [ofFn_past, fact])
    rw [start]
    exact hp.recorded row pos

/-- A table whose rows have positive probability under possible row laws is legal. -/
theorem legal_assembled (hs : Observed K s) (hq : ∀ r, PosteriorRow K s r (q r))
    {z : (r : Fin T) → StepRow V r} (pos : ∀ r, q r (z r) ≠ 0) : Legal K s (assembled z) := by
  refine ⟨fun h lt => ?_, fun h le => dite_eq_right (not_lt.mpr le)⟩
  let r : Fin T := ⟨h.length, lt⟩
  have name : assembled z h = z r h.get := dite_eq_left lt
  have := allowed_row hs (hq r) (pos r) h.get
  rwa [List.ofFn_get, ← name] at this

/-- The entry at the empty history is the conditional probability that the group passes. -/
theorem rowMean_pass (hs : Observed K s)
    (hq : ∀ r, PosteriorRow K s r (q r)) (fail : g (List.ofFn s) = false) :
    rowMean q (Pass g D) = successVector s g D q 0 {Fin.elim0} := by
  classical
  rw [rowMean, successVector, eventMass_def]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases pos : ∀ r, q r (z r) ≠ 0
  · have same := pass_iff_succeeds (D := D) (legal_assembled hs hq pos) fail
    by_cases h : Succeeds s g D z 0 {Fin.elim0}
    · simp only [Set.mem_ofPred_eq, same.mpr h, h, ite_true, tensor]
    · simp only [Set.mem_ofPred_eq, mt same.mp h, h, ite_false]
  · have zero : ∏ r, q r (z r) = 0 := by
      obtain ⟨r, hr⟩ := not_forall.mp pos
      exact Finset.prod_eq_zero (Finset.mem_univ r) (not_not.mp hr)
    simp [tensor, zero]

end Vectors

end WhichStep.Joint
