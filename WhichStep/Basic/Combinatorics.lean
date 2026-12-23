module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Tactic

/-! # Forests of cells, cube boundaries, Möbius inversion and supermodularity -/

@[expose] public section

section

/-! ## Sets of cells without cycles

A set of cells of a table is the edge set of a graph between the rows and the columns. This section
collects counting facts on the sets whose graph has no cycle.

* `CellForest`: every nonempty subset has fewer cells than it has rows and columns together.
* `cellForest_of_isAcyclic`: the cells that are edges of an acyclic graph form such a set.
* `CellForest.exists_alone`: some cell is the only one in its row or the only one in its column.
* `CellForest.exists_maps`: if every row and every column has a cell, the set consists of the cells
  `(x, f x)` and `(g y, y)` for one map from the rows to the columns and one back. So at most
  `n ^ (2 n)` such sets exist in a table with `n` rows and `n` columns.
* `CellForest.exists_groups`: in a table with at most `r` rows and at most `r` columns there is a
  chain of `r` groups of at most `r + 1` rows and columns with three properties. The first group
  contains all rows and the last one all columns. Along the chain rows only leave and columns only
  enter. Each cell has its row and its column together in some group.
-/

namespace WhichStep.Basic.Combinatorics

open Finset

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

/-- **A set of cells without cycles.** Every nonempty subset has fewer cells than it has rows and
columns together. -/
def CellForest (S : Finset (X × Y)) : Prop :=
  ∀ T ⊆ S, T.Nonempty → #T + 1 ≤ #(T.image Prod.fst) + #(T.image Prod.snd)

/-- The cells that are edges of an acyclic graph between rows and columns have no cycles. -/
theorem cellForest_of_isAcyclic {G : SimpleGraph (X ⊕ Y)} (acyclic : G.IsAcyclic)
    {S : Finset (X × Y)} (edge : ∀ c ∈ S, G.Adj (.inl c.1) (.inr c.2)) : CellForest S := by
  intro T hT ne
  have row (c : T) : c.1.1 ∈ T.image Prod.fst := mem_image_of_mem _ c.2
  have column (c : T) : c.1.2 ∈ T.image Prod.snd := mem_image_of_mem _ c.2
  let e : ↥(T.image Prod.fst) ⊕ ↥(T.image Prod.snd) ↪ X ⊕ Y :=
    ⟨Sum.map Subtype.val Subtype.val,
      Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩⟩
  obtain ⟨c₀, hc₀⟩ := ne
  have some : Nonempty (↥(T.image Prod.fst) ⊕ ↥(T.image Prod.snd)) := ⟨.inl ⟨_, row ⟨c₀, hc₀⟩⟩⟩
  have count := (acyclic.of_comap e).ncard_edgeSet_add_one_le_card
  let cell : T → (G.comap e).edgeSet := fun c =>
    ⟨s(.inl ⟨c.1.1, row c⟩, .inr ⟨c.1.2, column c⟩), edge _ (hT c.2)⟩
  have injective : Function.Injective cell := by
    rintro ⟨⟨x, y⟩, _⟩ ⟨⟨x', y'⟩, _⟩ eq
    simpa [cell] using congrArg Subtype.val eq
  have cells := Nat.card_le_card_of_injective cell injective
  rw [Nat.card_coe_set_eq] at cells
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe] at cells count
  omega

namespace CellForest

variable {S : Finset (X × Y)}

/-- A part of a set without cycles has no cycles. -/
theorem mono (forest : CellForest S) {T : Finset (X × Y)} (sub : T ⊆ S) : CellForest T :=
  fun _ hU ne => forest _ (hU.trans sub) ne

omit [DecidableEq X] [DecidableEq Y] in
/-- If every cell shares its value under `f` with another cell, there are at least twice as many
cells as values. -/
private theorem two_mul_card_image_le {Z : Type*} [DecidableEq Z] (f : X × Y → Z)
    (other : ∀ c ∈ S, ∃ d ∈ S, f d = f c ∧ d ≠ c) : 2 * #(S.image f) ≤ #S := by
  rw [card_eq_sum_card_image f S, mul_comm, ← smul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun z hz => ?_
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨d, hd, same, ne⟩ := other c hc
  exact one_lt_card.mpr
    ⟨d, Finset.mem_filter.mpr ⟨hd, same⟩, c, Finset.mem_filter.mpr ⟨hc, rfl⟩, ne⟩

/-- **Some cell is alone.** In a nonempty set without cycles some cell is the only one in its row or
the only one in its column. -/
theorem exists_alone (forest : CellForest S) (ne : S.Nonempty) :
    ∃ c ∈ S, (∀ d ∈ S, d.1 = c.1 → d = c) ∨ ∀ d ∈ S, d.2 = c.2 → d = c := by
  by_contra! no
  have rows := two_mul_card_image_le Prod.fst fun c hc => (no c hc).1
  have columns := two_mul_card_image_le Prod.snd fun c hc => (no c hc).2
  have := forest S Subset.rfl ne
  omega

/-- A set of cells without cycles consists of the cells `(x, f x)` and `(g y, y)` for two maps that
are defined for some rows and for some columns. -/
private theorem exists_partial_maps (forest : CellForest S) :
    ∃ (f : X → Option Y) (g : Y → Option X), ∀ x y, (x, y) ∈ S ↔ f x = some y ∨ g y = some x := by
  induction n : #S generalizing S with
  | zero => exact ⟨fun _ => none, fun _ => none, by simp [card_eq_zero.mp n]⟩
  | succ n ih =>
    obtain ⟨⟨a, b⟩, hc, alone⟩ := forest.exists_alone (card_pos.mp (by omega))
    obtain ⟨f, g, maps⟩ := ih (forest.mono (erase_subset (a, b) S))
      (by rw [card_erase_of_mem hc]; omega)
    have split (x : X) (y : Y) : (x, y) ∈ S ↔ (x = a ∧ y = b) ∨ f x = some y ∨ g y = some x := by
      rw [← maps, mem_erase, ← Prod.mk.injEq x y a b]
      by_cases e : (x, y) = (a, b)
      · simp [e, hc]
      · simp [e]
    rcases alone with alone | alone
    · -- the new cell is given by the map on rows
      have free : f a = none := by
        by_contra some
        obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp some
        have mem := (maps a y).mpr (.inl hy)
        exact (mem_erase.mp mem).1 (alone _ (mem_erase.mp mem).2 rfl)
      refine ⟨Function.update f a (some b), g, fun x y => ?_⟩
      rw [split]
      by_cases e : x = a
      · subst e
        simp [free, eq_comm]
      · simp [e]
    · have free : g b = none := by
        by_contra some
        obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp some
        have mem := (maps x b).mpr (.inr hx)
        exact (mem_erase.mp mem).1 (alone _ (mem_erase.mp mem).2 rfl)
      refine ⟨f, Function.update g b (some a), fun x y => ?_⟩
      rw [split]
      by_cases e : y = b
      · subst e
        simp [free, eq_comm, or_comm]
      · simp [e]

/-- **Two maps describe the set.** If every row and every column has a cell of the set, the set
consists of the cells `(x, f x)` and `(g y, y)` for one map from the rows to the columns and one
from the columns to the rows. -/
theorem exists_maps (forest : CellForest S) (row : ∀ x, ∃ y, (x, y) ∈ S)
    (column : ∀ y, ∃ x, (x, y) ∈ S) :
    ∃ (f : X → Y) (g : Y → X), ∀ x y, (x, y) ∈ S ↔ f x = y ∨ g y = x := by
  obtain ⟨f, g, maps⟩ := forest.exists_partial_maps
  choose a ha using row
  choose b hb using column
  refine ⟨fun x => (f x).getD (a x), fun y => (g y).getD (b y), fun x y => ⟨fun mem => ?_, ?_⟩⟩
  · rcases (maps x y).mp mem with e | e <;> simp [e]
  · rintro (rfl | rfl)
    · change (x, (f x).getD (a x)) ∈ S
      cases e : f x with
      | none => exact ha x
      | some y => exact (maps x y).mpr (.inl e)
    · change ((g y).getD (b y), y) ∈ S
      cases e : g y with
      | none => exact hb y
      | some x => exact (maps x y).mpr (.inr e)

/-! ### A chain of small groups -/

/-- From a table with at most `r + 1` rows and columns one row and one column can be taken away such
that the row has no cell in the columns that are left. If there are at most `r` rows, no row is
taken away. -/
private theorem exists_removal (forest : CellForest S) {r : ℕ} {A : Finset X} {B : Finset Y}
    (hA : #A ≤ r + 1) (hB : #B ≤ r + 1) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, #A' ≤ r ∧ #B' ≤ r ∧ #(A \ A') ≤ 1 ∧ #(B \ B') ≤ 1 ∧
      ∀ x ∈ A \ A', ∀ y ∈ B', (x, y) ∉ S := by
  -- one column that contains a given set of at most one column
  have column (N : Finset Y) (hN : N ⊆ B) (one : #N ≤ 1) :
      ∃ B' ⊆ B, #B' ≤ r ∧ #(B \ B') ≤ 1 ∧ ∀ y ∈ N, y ∉ B' := by
    rcases B.eq_empty_or_nonempty with rfl | ne
    · exact ⟨∅, Subset.rfl, by simp, by simp, by simp⟩
    · obtain ⟨D, hND, hDB, card⟩ := exists_subsuperset_card_eq hN one (card_pos.mpr ne)
      refine ⟨B \ D, sdiff_subset, ?_, ?_, fun y hy => by simp [hND hy]⟩
      · rw [card_sdiff_of_subset hDB]
        omega
      · rw [Finset.sdiff_sdiff_eq_self hDB, card]
  by_cases few : #A ≤ r
  · obtain ⟨B', hB', card, rest, -⟩ := column ∅ (empty_subset _) (by simp)
    exact ⟨A, Subset.rfl, B', hB', few, card, by simp, rest, by simp⟩
  · -- some row has at most one cell
    let T := {c ∈ S | c.1 ∈ A ∧ c.2 ∈ B}
    obtain ⟨a, ha, one⟩ : ∃ a ∈ A, #{c ∈ T | c.1 = a} ≤ 1 := by
      by_contra! many
      have twice : #A * 2 ≤ #T := by
        rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := A) (s := T)
          fun c hc => (Finset.mem_filter.mp hc).2.1, ← smul_eq_mul]
        exact card_nsmul_le_sum _ _ _ fun x hx => many x hx
      have bound := (forest.mono (filter_subset _ S)) T Subset.rfl (card_pos.mp (by omega))
      have rows : #(T.image Prod.fst) ≤ #A :=
        card_le_card (image_subset_iff.mpr fun c hc => (Finset.mem_filter.mp hc).2.1)
      have columns : #(T.image Prod.snd) ≤ #B :=
        card_le_card (image_subset_iff.mpr fun c hc => (Finset.mem_filter.mp hc).2.2)
      omega
    obtain ⟨B', hB', card, rest, off⟩ := column ({c ∈ T | c.1 = a}.image Prod.snd)
      (image_subset_iff.mpr fun c hc =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2.2) (card_image_le.trans one)
    refine ⟨A.erase a, erase_subset _ _, B', hB', ?_, card, ?_, rest, fun x hx y hy mem => ?_⟩
    · rw [card_erase_of_mem ha]
      omega
    · rw [sdiff_erase_self ha, card_singleton]
    · rw [sdiff_erase_self ha, Finset.mem_singleton] at hx
      subst hx
      exact off y (Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨mem, ha, hB' hy⟩, rfl⟩, rfl⟩) hy

/-- Numbers that are different on `C'` stay different if they are raised by one and the only other
element gets the number `0`. -/
private theorem injOn_shift {Z : Type*} [DecidableEq Z] {C C' : Finset Z} {k : Z → ℕ}
    (one : #(C \ C') ≤ 1) (inj : Set.InjOn k C') :
    Set.InjOn (fun z => if z ∈ C' then k z + 1 else 0) C := by
  intro z hz w hw eq
  by_cases hz' : z ∈ C' <;> by_cases hw' : w ∈ C' <;> simp [hz', hw'] at eq
  · exact inj hz' hw' eq
  · exact card_le_one.mp one z (mem_sdiff.mpr ⟨hz, hz'⟩) w (mem_sdiff.mpr ⟨hw, hw'⟩)

/-- **Ranks.** In a table with at most `r` rows and at most `r` columns the rows get different
numbers below `r`, and so do the columns, such that at every cell of the set the number of the
column is at most the number of the row. -/
theorem exists_ranks (forest : CellForest S) {r : ℕ} {A : Finset X} {B : Finset Y} (hA : #A ≤ r)
    (hB : #B ≤ r) : ∃ (i : X → ℕ) (j : Y → ℕ), Set.InjOn i A ∧ Set.InjOn j B ∧ (∀ x ∈ A, i x < r) ∧
      (∀ y ∈ B, j y < r) ∧ ∀ x ∈ A, ∀ y ∈ B, (x, y) ∈ S → j y ≤ i x := by
  induction r generalizing A B with
  | zero =>
    obtain rfl := card_eq_zero.mp (Nat.le_zero.mp hA)
    obtain rfl := card_eq_zero.mp (Nat.le_zero.mp hB)
    exact ⟨fun _ => 0, fun _ => 0, by simp, by simp, by simp, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨A', _, B', _, cardA, cardB, oneA, oneB, off⟩ := forest.exists_removal hA hB
    obtain ⟨i, j, injA, injB, ltA, ltB, le⟩ := ih cardA cardB
    -- the number `0` for the row and the column that are taken away
    refine ⟨fun x => if x ∈ A' then i x + 1 else 0, fun y => if y ∈ B' then j y + 1 else 0,
      injOn_shift oneA injA, injOn_shift oneB injB, fun x _ => ?_, fun y _ => ?_,
      fun x hx y _ mem => ?_⟩
    · dsimp only
      split
      · exact Nat.succ_lt_succ (ltA x ‹_›)
      · exact Nat.succ_pos r
    · dsimp only
      split
      · exact Nat.succ_lt_succ (ltB y ‹_›)
      · exact Nat.succ_pos r
    · dsimp only
      by_cases hy' : y ∈ B'
      · by_cases hx' : x ∈ A'
        · simpa [hx', hy'] using le x hx' y hy' mem
        · exact (off x (mem_sdiff.mpr ⟨hx, hx'⟩) y hy' mem).elim
      · simp [hy']

/-- **A chain of small groups.** Take a set of cells without cycles and a table with at most `r`
rows and at most `r` columns. Then there are `r` groups of at most `r + 1` rows and columns with
the following properties. The first group contains all rows and the last one all columns. Along the
chain rows only leave and columns only enter. For each cell of the set some group contains its row
and its column. -/
theorem exists_groups (forest : CellForest S) {r : ℕ} {A : Finset X} {B : Finset Y} (hA : #A ≤ r)
    (hB : #B ≤ r) : ∃ G : ℕ → Finset (X ⊕ Y), (∀ k < r, #(G k) ≤ r + 1) ∧
      (∀ k, G k ⊆ A.disjSum B) ∧ (∀ x ∈ A, .inl x ∈ G 0) ∧ (∀ y ∈ B, .inr y ∈ G (r - 1)) ∧
      (∀ k l, k ≤ l → ∀ x, .inl x ∈ G l → .inl x ∈ G k) ∧
      (∀ k l, k ≤ l → ∀ y, .inr y ∈ G k → .inr y ∈ G l) ∧
      ∀ x ∈ A, ∀ y ∈ B, (x, y) ∈ S → ∃ k < r, .inl x ∈ G k ∧ .inr y ∈ G k := by
  obtain ⟨i, j, injA, injB, ltA, ltB, le⟩ := forest.exists_ranks hA hB
  refine ⟨fun k => {x ∈ A | k ≤ i x}.disjSum {y ∈ B | j y ≤ k}, fun k hk => ?_,
    fun k => disjSum_mono (filter_subset _ _) (filter_subset _ _), fun x hx => by simp [hx],
    fun y hy => ?_, fun k l hkl x hx => ?_, fun k l hkl y hy => ?_, fun x hx y hy mem => ?_⟩
  · have rows : #{x ∈ A | k ≤ i x} ≤ r - k := by
      rw [← Nat.card_Ico]
      exact card_le_card_of_injOn i
        (fun x hx => by
          have := Finset.mem_filter.mp hx
          exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨this.2, ltA x this.1⟩))
        (injA.mono (by exact_mod_cast filter_subset _ _))
    have columns : #{y ∈ B | j y ≤ k} ≤ k + 1 := by
      rw [← card_range (k + 1)]
      exact card_le_card_of_injOn j
        (fun y hy => by
          have := Finset.mem_filter.mp hy
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
        (injB.mono (by exact_mod_cast filter_subset _ _))
    rw [card_disjSum]
    omega
  · have := ltB y hy
    simp only [inr_mem_disjSum, Finset.mem_filter]
    exact ⟨hy, by omega⟩
  · simp only [inl_mem_disjSum, Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hkl.trans hx.2⟩
  · simp only [inr_mem_disjSum, Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, hy.2.trans hkl⟩
  · refine ⟨i x, ltA x hx, ?_, ?_⟩
    · simp [hx]
    · simp [hy, le x hx y hy mem]

end CellForest

end WhichStep.Basic.Combinatorics

end

section

/-! ## Boundary estimates on a Boolean cube

Give each point of a nonempty set weight two to the number of directions leaving the set
there. The total weight is at least the size of the whole cube (`cube_boundary_sum`). Splitting
across a coordinate increases each point's weight by at most a factor of two, and each nonempty
half has the same inductive bound.

The number of outgoing directions is also large on average. In a set of `n` points at most
`n log₂ n` directions stay in the set (`sum_inner_directions_le`). The proof splits the set along
a coordinate that takes both values on it. If the smaller part has `a` points, then at most `2a`
directions join the two parts, and `n log₂ n` exceeds the sum of the bounds of the two parts by at
least `2a`. Hence the mean number of outgoing directions is at least the binary logarithm of the
inverse density (`le_sum_boundaryDirections`), and by convexity the weights `2^(t s)` obey a
bound for every exponent `t ≥ 0` (`rpow_boundary_sum`). At `t = 1` it is `cube_boundary_sum`.
-/

namespace WhichStep.Basic.Combinatorics

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Coordinates whose flip takes a point outside the given set. -/
def boundaryDirections (A : Finset (I → Bool)) (x : I → Bool) : Finset I :=
  univ.filter fun i => Function.update x i (!x i) ∉ A

private theorem boundary_slice (A : Finset (I → Bool)) (i : I) (p : Bool → Prop)
    [DecidablePred p] :
    ∑ x ∈ A with p (x i), 2 ^ #(boundaryDirections (A.filter fun y => p (y i)) x) ≤
      2 * ∑ x ∈ A with p (x i), (2 : ℕ) ^ #(boundaryDirections A x) := by
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  have sub : boundaryDirections (A.filter fun y => p (y i)) x ⊆
      insert i (boundaryDirections A x) := by
    intro j hj
    by_cases eq : j = i
    · exact mem_insert.mpr (Or.inl eq)
    · simp only [boundaryDirections, mem_filter, mem_univ, true_and] at hj
      refine mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, ?_⟩))
      intro inside
      apply hj
      exact ⟨inside, by rw [Function.update_of_ne (Ne.symm eq)]; exact (mem_filter.mp hx).2⟩
  rw [mul_comm, ← pow_succ]
  exact Nat.pow_le_pow_right (by decide) ((card_le_card sub).trans (card_insert_le ..))

/-- Each nonempty subset contributes at least the size of the cube in boundary weight.
For a subcube the bound is exact. -/
theorem cube_boundary_sum (A : Finset (I → Bool)) (nonempty : A.Nonempty) :
    2 ^ Fintype.card I ≤ ∑ x ∈ A, (2 : ℕ) ^ #(boundaryDirections A x) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    obtain ⟨x, hx⟩ := nonempty
    by_cases single : ∀ y ∈ A, y = x
    · have eq : A = {x} := by
        ext y
        rw [mem_singleton]
        exact ⟨single y, fun h => h.symm ▸ hx⟩
      subst A
      have full : boundaryDirections {x} x = univ := by
        ext i
        simp only [boundaryDirections, mem_filter, mem_univ, mem_singleton, true_and, iff_true]
        intro h
        have at_i := congrFun h i
        cases value : x i <;> simp [value] at at_i
      simp [full]
    · push Not at single
      obtain ⟨y, hy, ne⟩ := single
      obtain ⟨i, diff⟩ := Function.ne_iff.mp ne
      let p := fun b : Bool => b = x i
      have left : A.filter (fun z => p (z i)) ⊂ A := by
        refine ⟨filter_subset .., fun h => diff ((mem_filter.mp (h hy)).2)⟩
      have right : A.filter (fun z => ¬ p (z i)) ⊂ A := by
        refine ⟨filter_subset .., fun h => (mem_filter.mp (h hx)).2 rfl⟩
      have l := (ih _ left ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩).trans (boundary_slice A i p)
      have r := (ih _ right ⟨y, mem_filter.mpr ⟨hy, diff⟩⟩).trans
        (boundary_slice A i (fun b => ¬ p b))
      have both := add_le_add l r
      rw [← mul_add, sum_filter_add_sum_filter_not] at both
      omega

/-- Coordinates whose flip stays in the given set. -/
def innerDirections (A : Finset (I → Bool)) (x : I → Bool) : Finset I :=
  univ.filter fun i => Function.update x i (!x i) ∈ A

/-- Every direction either stays in the set or leaves it. -/
theorem card_inner_add_card_boundary (A : Finset (I → Bool)) (x : I → Bool) :
    #(innerDirections A x) + #(boundaryDirections A x) = Fintype.card I := by
  rw [innerDirections, boundaryDirections, card_filter_add_card_filter_not, card_univ]

omit [Fintype I] in
private theorem flip_flip (x : I → Bool) (i : I) :
    Function.update (Function.update x i (!x i)) i (!Function.update x i (!x i) i) = x := by
  simp

/-- A split along coordinate `i` loses at most one direction at a point, and only as many
points lose one as the other part has. -/
private theorem inner_slice (A : Finset (I → Bool)) (i : I) (b : Bool) :
    ∑ x ∈ A with x i = b, #(innerDirections A x) ≤
      ∑ x ∈ A with x i = b, #(innerDirections (A.filter fun y => y i = b) x) +
        min #(A.filter fun y => y i = b) #(A.filter fun y => y i = !b) := by
  have point : ∀ x ∈ A.filter (fun y => y i = b), #(innerDirections A x) ≤
      #(innerDirections (A.filter fun y => y i = b) x) +
        if Function.update x i (!x i) ∈ A then 1 else 0 := by
    intro x hx
    have hb := (mem_filter.mp hx).2
    have sub : innerDirections A x ⊆ innerDirections (A.filter fun y => y i = b) x ∪
        (if Function.update x i (!x i) ∈ A then {i} else ∅) := by
      intro j hj
      have inside := (mem_filter.mp hj).2
      by_cases eq : j = i
      · subst j
        simp [inside]
      · refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨inside, ?_⟩⟩)
        rw [Function.update_of_ne (Ne.symm eq)]
        exact hb
    refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    split_ifs <;> simp
  refine (sum_le_sum point).trans ?_
  rw [sum_add_distrib, ← card_filter]
  refine Nat.add_le_add_left (le_min (card_filter_le _ _) ?_) _
  refine card_le_card_of_injOn (fun x => Function.update x i (!x i)) ?_ ?_
  · intro x hx
    obtain ⟨hx, inside⟩ := mem_filter.mp hx
    have hb := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨inside, by simp [hb]⟩
  · intro x _ y _ eq
    have h := congrArg (fun z : I → Bool => Function.update z i (!z i)) eq
    simpa only [flip_flip] using h

/-- Superadditivity of `n log₂ n` with the gain of twice the smaller part. -/
private theorem logb_split {a b : ℝ} (ha : 0 < a) (le : a ≤ b) :
    a * Real.logb 2 a + b * Real.logb 2 b + 2 * a ≤ (a + b) * Real.logb 2 (a + b) := by
  have hb : 0 < b := ha.trans_le le
  have hs : 0 < a + b := add_pos ha hb
  have first : 1 ≤ Real.logb 2 ((a + b) / a) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (div_pos hs ha), Real.rpow_one, le_div_iff₀ ha]
    linarith
  have second : a / b ≤ Real.logb 2 ((a + b) / b) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (div_pos hs hb)]
    have h := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) (p := a / b)
      (div_pos ha hb).le ((div_le_one hb).mpr le)
    have e : (a + b) / b = 1 + a / b * 1 := by field_simp; ring
    rw [e]
    norm_num at h ⊢
    exact h
  rw [Real.logb_div hs.ne' ha.ne'] at first
  rw [Real.logb_div hs.ne' hb.ne', div_le_iff₀ hb] at second
  nlinarith

/-- **Edge isoperimetry of the cube.** The directions that stay in a set number at most
`|A| log₂ |A|` in total. The whole cube attains the bound. -/
theorem sum_inner_directions_le (A : Finset (I → Bool)) :
    ∑ x ∈ A, (#(innerDirections A x) : ℝ) ≤ #A * Real.logb 2 #A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases single : ∀ x ∈ A, ∀ y ∈ A, x = y
    · have none : ∀ x ∈ A, (#(innerDirections A x) : ℝ) = 0 := by
        intro x hx
        rw [Nat.cast_eq_zero, card_eq_zero, innerDirections, filter_eq_empty_iff]
        intro i _ inside
        have h := congrFun (single x hx _ inside) i
        simp at h
      rw [sum_eq_zero none]
      rcases (#A).eq_zero_or_pos with zero | pos
      · simp [zero]
      · exact mul_nonneg (Nat.cast_nonneg _)
          (Real.logb_nonneg (by norm_num) (by exact_mod_cast pos))
    · push Not at single
      obtain ⟨x, hx, y, hy, ne⟩ := single
      obtain ⟨i, diff⟩ := Function.ne_iff.mp ne
      let P := fun b : Bool => A.filter fun z => z i = b
      have proper : ∀ b, P b ⊂ A := by
        intro b
        refine ⟨filter_subset .., fun h => diff ?_⟩
        exact (mem_filter.mp (h hx)).2.trans (mem_filter.mp (h hy)).2.symm
      have inhabited : ∀ b, 0 < #(P b) := by
        intro b
        refine card_pos.mpr ?_
        by_cases h : x i = b
        · exact ⟨x, mem_filter.mpr ⟨hx, h⟩⟩
        · refine ⟨y, mem_filter.mpr ⟨hy, ?_⟩⟩
          cases hb : b <;> cases h1 : x i <;> cases h2 : y i <;> simp_all
      have part (b : Bool) : ∑ x ∈ P b, (#(innerDirections A x) : ℝ) ≤
          #(P b) * Real.logb 2 #(P b) + min (#(P b) : ℝ) #(P !b) := by
        have h := inner_slice A i b
        have h' : ∑ x ∈ P b, (#(innerDirections A x) : ℝ) ≤
            ∑ x ∈ P b, (#(innerDirections (P b) x) : ℝ) + min (#(P b) : ℝ) #(P !b) := by
          exact_mod_cast h
        exact h'.trans (add_le_add_left (ih _ (proper b)) _)
      have union : ∑ x ∈ A, (#(innerDirections A x) : ℝ) =
          ∑ x ∈ P false, (#(innerDirections A x) : ℝ) +
            ∑ x ∈ P true, (#(innerDirections A x) : ℝ) := by
        rw [← sum_filter_add_sum_filter_not A (fun z => z i = false)]
        congr 2
        ext z
        simp [P]
      have size : (#A : ℝ) = #(P false) + #(P true) := by
        rw [← card_filter_add_card_filter_not (s := A) (fun z => z i = false), Nat.cast_add]
        congr 3
        ext z
        simp [P]
      have f := part false
      have t := part true
      simp only [Bool.not_false, Bool.not_true] at f t
      have pf : (0 : ℝ) < #(P false) := Nat.cast_pos.mpr (inhabited false)
      have pt : (0 : ℝ) < #(P true) := Nat.cast_pos.mpr (inhabited true)
      rw [union, size]
      rcases le_total (#(P false) : ℝ) #(P true) with le | le
      · have h := logb_split pf le
        rw [min_eq_left le] at f
        rw [min_eq_right le] at t
        linarith
      · have h := logb_split pt le
        rw [min_eq_right le] at f
        rw [min_eq_left le] at t
        rw [add_comm (#(P false) : ℝ)]
        linarith

/-- The number of directions that leave a set `A` is on average at least the binary logarithm
of the inverse density of `A`. -/
theorem le_sum_boundaryDirections (A : Finset (I → Bool)) :
    #A * Real.logb 2 (2 ^ Fintype.card I / #A) ≤ ∑ x ∈ A, (#(boundaryDirections A x) : ℝ) := by
  rcases A.eq_empty_or_nonempty with rfl | nonempty
  · simp
  have pos : (0 : ℝ) < #A := Nat.cast_pos.mpr (card_pos.mpr nonempty)
  have total : ∑ x ∈ A, (#(boundaryDirections A x) : ℝ) =
      #A * Fintype.card I - ∑ x ∈ A, (#(innerDirections A x) : ℝ) := by
    rw [eq_sub_iff_add_eq, ← sum_add_distrib, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun x _ => ?_
    rw [← card_inner_add_card_boundary A x, Nat.cast_add, add_comm]
  rw [total, Real.logb_div (by positivity) pos.ne', Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)]
  linarith [sum_inner_directions_le A]

/-- **Boundary weights with any exponent.** Give each point of `A` weight `2^(t s)`, where `s`
is its number of outgoing directions. The mean weight is at least the `t`-th power of the
inverse density of `A`. At `t = 1` this is `cube_boundary_sum`. -/
theorem rpow_boundary_sum (A : Finset (I → Bool)) {t : ℝ} (ht : 0 ≤ t) :
    #A * ((2 : ℝ) ^ Fintype.card I / #A) ^ t ≤
      ∑ x ∈ A, (2 : ℝ) ^ (t * #(boundaryDirections A x)) := by
  rcases A.eq_empty_or_nonempty with rfl | nonempty
  · simp
  have pos : (0 : ℝ) < #A := Nat.cast_pos.mpr (card_pos.mpr nonempty)
  have ratio : (0 : ℝ) < 2 ^ Fintype.card I / #A := by positivity
  have jensen := convexOn_exp.map_sum_le (t := A) (w := fun _ => (#A : ℝ)⁻¹)
    (p := fun x => t * #(boundaryDirections A x) * Real.log 2) (fun _ _ => by positivity)
    (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ pos.ne']) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, ← mul_sum] at jensen
  have weight (x : I → Bool) : Real.exp (t * #(boundaryDirections A x) * Real.log 2) =
      (2 : ℝ) ^ (t * #(boundaryDirections A x)) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  simp only [weight] at jensen
  rw [mul_comm, ← le_div_iff₀ pos]
  refine le_trans ?_ (jensen.trans (le_of_eq (div_eq_inv_mul _ _).symm))
  rw [Real.rpow_def_of_pos ratio, Real.exp_le_exp, ← sum_mul, ← mul_sum]
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have mean := le_sum_boundaryDirections A
  rw [Real.logb, mul_div_assoc', div_le_iff₀ l2] at mean
  have : Real.log (2 ^ Fintype.card I / #A) ≤
      (#A : ℝ)⁻¹ * ((∑ x ∈ A, (#(boundaryDirections A x) : ℝ)) * Real.log 2) := by
    rw [← div_eq_inv_mul, le_div_iff₀ pos, mul_comm]
    exact mean
  calc Real.log (2 ^ Fintype.card I / #A) * t
      ≤ (#A : ℝ)⁻¹ * ((∑ x ∈ A, (#(boundaryDirections A x) : ℝ)) * Real.log 2) * t :=
        mul_le_mul_of_nonneg_right this ht
    _ = _ := by ring

end WhichStep.Basic.Combinatorics

end

section

/-! ## Möbius inversion on lower sets

The sum of the Möbius coefficients below a point recovers its value. Conversely, taking the
coefficients of the lower sums recovers the original function.
-/

namespace WhichStep.Basic.Combinatorics

open Finset IncidenceAlgebra

variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]

section Bot

variable [OrderBot α]

/-- Summing the Möbius coefficients below `x` recovers the value at `x`. -/
theorem sum_Iic_moebius (v : α → ℝ) (x : α) :
    ∑ y ∈ Iic x, ∑ z ∈ Iic y, mu ℝ z y * v z = v x := by
  rw [sum_comm' (t' := Iic x) (s' := fun z => Icc z x) (fun y z => by
    simp only [mem_Iic, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h2, h1⟩, h2.trans h1⟩, fun ⟨⟨h1, h2⟩, _⟩ => ⟨h2, h1⟩⟩)]
  simp_rw [← sum_mul, sum_Icc_mu_right (𝕜 := ℝ)]
  simp

/-- The Möbius coefficients of the lower sums `x ↦ ∑ y ≤ x, e y` are `e`. -/
theorem moebius_sum_Iic (e : α → ℝ) (x : α) :
    ∑ y ∈ Iic x, mu ℝ y x * ∑ z ∈ Iic y, e z = e x :=
  (moebius_inversion_bot e (fun y => ∑ z ∈ Iic y, e z) (fun _ => rfl) x).symm

end Bot

end WhichStep.Basic.Combinatorics

end

section

/-! ## Supermodularity on a lattice -/

namespace WhichStep.Basic.Combinatorics

open Set

variable {α : Type*} [Lattice α]

/-- A real function on a lattice is supermodular if the sum at any two points is at most the sum
at their meet and join. -/
def IsSupermodularFun (f : α → ℝ) : Prop :=
  ∀ a b, f a + f b ≤ f (a ⊓ b) + f (a ⊔ b)

end WhichStep.Basic.Combinatorics

end
