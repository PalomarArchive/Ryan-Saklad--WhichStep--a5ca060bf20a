module

public import WhichStep.Joint.LinkedPathsStatement

/-! # What the two passes have to remember

The marks at a history depend on the earlier natural answers only through the question that is left
for the continuations (`marks_congr`), and they vanish if no continuation answers it (`marks_zero`).
For questions about edited steps this leaves the set of edited steps so far, or even less.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability

namespace Linked

variable {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V} {s : Fin T → V}
  {Q : (Fin T → V) → (Fin T → V) → Prop}

/-- If two lists of earlier answers leave the same question for all continuations, the marks are
the same. -/
theorem marks_congr {n : ℕ} {h z z' : List V}
    (same : ∀ x y : List V, x.length = n → y.length = n →
      (Q (string (h ++ x)) (string (z ++ y)) ↔ Q (string (h ++ x)) (string (z' ++ y)))) :
    SameMarks K s Q n h z z' := by
  induction n generalizing h z z' with
  | zero =>
    have now := same [] [] rfl rfl
    simp only [List.append_nil] at now
    classical
    exact ⟨by simp only [lower]; exact if_congr now rfl rfl,
      by simp only [upper]; exact if_congr now rfl rfl⟩
  | succ n ih =>
    have later (a b : V) : SameMarks K s Q n (h ++ [a]) (z ++ [b]) (z' ++ [b]) :=
      ih fun x y hx hy => by
        simpa using same (a :: x) (b :: y) (by simp [hx]) (by simp [hy])
    constructor
    · simp only [lower, fun a b => (later a b).1]
    · simp only [upper, fun a b => (later a b).2]

/-- If no continuation answers the question, both marks are zero. -/
theorem marks_zero (hK : IsRowStochastic K) {n : ℕ} {h z : List V}
    (none : ∀ x y : List V, x.length = n → y.length = n →
      ¬ Q (string (h ++ x)) (string (z ++ y))) : ZeroMarks K s Q n h z := by
  induction n generalizing h z with
  | zero =>
    have now := none [] [] rfl rfl
    simp only [List.append_nil] at now
    simp [ZeroMarks, lower, upper, now]
  | succ n ih =>
    have later (a b : V) : ZeroMarks K s Q n (h ++ [a]) (z ++ [b]) :=
      ih fun x y hx hy => by
        simpa using none (a :: x) (b :: y) (by simp [hx]) (by simp [hy])
    have least : 0 ≤ leastChild K s h := le_ciInf fun a => by
      unfold recordMass
      split
      · exact Finset.prod_nonneg fun j _ => hK.nonneg _ _
      · exact zero_le_one
    constructor
    · simp only [lower, fun a b => (later a b).1, sub_zero]
      simp [leastChild]
    · simp only [upper, fun a b => (later a b).2, Finset.sum_const_zero, min_eq_right least,
        mul_zero]

omit [Fintype V] in
/-- The edited steps of a continuation are those so far and those among the later steps. -/
theorem edits_append (s : Fin T → V) {h z : List V} (len : z.length = h.length) (x y : List V) :
    edits s (string (h ++ x)) (string (z ++ y)) = editsSoFar s h z ∪
      {i | h.length ≤ i.val ∧ i ∈ edits s (string (h ++ x)) (string (h ++ y))} := by
  ext i
  rcases lt_or_ge i.val h.length with lt | ge
  · have first : string (h ++ x) i = string h i := by
      simp [string, List.getD_eq_getElem?_getD, List.getElem?_append_left lt]
    have second : string (z ++ y) i = string z i := by
      simp [string, List.getD_eq_getElem?_getD, List.getElem?_append_left (len ▸ lt)]
    simp [edits, editsSoFar, first, second, lt, not_le.mpr lt]
  · have second : string (z ++ y) i = string (h ++ y) i := by
      simp [string, List.getD_eq_getElem?_getD, List.getElem?_append_right ge,
        List.getElem?_append_right (len.trans_le ge), len]
    simp [edits, editsSoFar, second, ge, not_lt.mpr ge]

omit [Fintype V] in
/-- The edited steps so far and the later steps have nothing in common. -/
theorem disjoint_later (s : Fin T → V) (h z : List V) (E : Set (Fin T)) :
    Disjoint (editsSoFar s h z) {i | h.length ≤ i.val ∧ i ∈ E} :=
  Set.disjoint_left.mpr fun _ early late => absurd early.1 (not_lt.mpr late.1)

end Linked

open Linked

/-- The passes need only the edited steps so far. -/
theorem linked_states : LinkedStates := by
  intro V _ _ T K hK s g n h z z' _ lz lz'
  refine ⟨fun v F same => marks_congr fun x y _ _ => ?_, fun D => ⟨fun inside inside' =>
    ⟨marks_congr fun x y _ _ => ?_, fun k size => marks_congr fun x y _ _ => ?_⟩,
    fun out => marks_zero hK fun x y _ _ yes => ?_,
    fun k out => marks_zero hK fun x y _ _ yes => ?_⟩⟩
  · rw [Violates, Violates, edits_append s lz, edits_append s lz', same]
  · rw [Repairs, Repairs, edits_append s lz, edits_append s lz', Set.union_subset_iff,
      Set.union_subset_iff]
    simp only [inside, inside', true_and]
  · rw [RepairsWithin, RepairsWithin, edits_append s lz, edits_append s lz', Set.union_subset_iff,
      Set.union_subset_iff, Set.ncard_union_eq (disjoint_later s h z _),
      Set.ncard_union_eq (disjoint_later s h z' _), size]
    simp only [inside, inside', true_and]
  · rw [Repairs, edits_append s lz] at yes
    exact out (Set.subset_union_left.trans yes.2)
  · rw [RepairsWithin, edits_append s lz] at yes
    rcases out with out | many
    · exact out (Set.subset_union_left.trans yes.2.1)
    · exact absurd (many.trans_le ((Set.ncard_le_ncard Set.subset_union_left).trans yes.2.2))
        (lt_irrefl k)

end WhichStep.Joint
