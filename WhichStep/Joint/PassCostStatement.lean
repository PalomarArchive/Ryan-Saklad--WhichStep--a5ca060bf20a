module

public import WhichStep.Joint.GuardStatement
public import WhichStep.Joint.ViewStatement

/-! # How much a backward pass looks at

These are counts for one explicit calculation, not running times. The calculation goes backward
over the visible states. At a state it fills one mark for each budget. A mark looks at marks of
the next states only. Its looks are listed in `looks`, one entry for each look.

With full histories the visible states are all histories, so this covers the explicit tree.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Structural

namespace Cost

variable {V : Type} {T : ℕ} {K : TokenKernel V}

open Classical in
/-- The looks for a paid edit. There is one for every token, with one edit less, if the group
contains the step and an edit is left. -/
noncomputable def paid [Fintype V] (C : Finset (Fin T)) (i : Fin T) (k : ℕ) : List (V × ℕ) :=
  if i ∈ C ∧ 0 < k then (Finset.univ : Finset V).toList.map fun b => (b, k - 1) else []

open Classical in
/-- The looks for a natural continuation. There is one for every possible answer. -/
noncomputable def natural [Fintype V] (allowed : V → Prop) (k : ℕ) : List (V × ℕ) :=
  (Finset.univ.filter allowed).toList.map fun b => (b, k)

/-- All looks of one mark at step `i` with budget `k`. An entry is the token that leads to the
next state and the budget of the mark there. The first entry is the hold. -/
noncomputable def looks [Fintype V] (allowed : V → Prop) (s : Fin T → V) (C : Finset (Fin T))
    (i : Fin T) (k : ℕ) : List (V × ℕ) :=
  (s i, k) :: (paid C i k ++ natural allowed k)

/-- One mark from the marks `A` of the next states. With `every` all possible answers have to
win, otherwise one of them. -/
noncomputable def mark [Fintype V] (every : Bool) (allowed : V → Prop) (s : Fin T → V)
    (C : Finset (Fin T)) (i : Fin T) (k : ℕ) (A : V × ℕ → Bool) : Bool :=
  A (s i, k) || (paid C i k).any A ||
    if every then (natural allowed k).all A else (natural allowed k).any A

/-- The array of marks with `n` steps left. The mark of a next state is stored once, at its
representative. -/
noncomputable def array [Fintype V] (q : View K) (every : Bool) (s : Fin T → V)
    (g : List V → Bool) (C : Finset (Fin T)) : ℕ → List V → ℕ → Bool
  | 0, h, _ => g h
  | n + 1, h, k => if lt : h.length < T then
      mark every (q.permitted s h) s C ⟨h.length, lt⟩ k fun p =>
        array q every s g C n (q.rep (h ++ [p.1])) p.2
    else false

open Classical in
/-- The visible states after `n` steps. -/
noncomputable def states [Fintype V] (q : View K) (n : ℕ) : Finset (List V) :=
  Finset.univ.image fun x : Fin n → V => q.rep (List.ofFn x)

open Classical in
/-- How often the marks of one state look along one transition, at one budget of the next state.
All budgets up to `m` are counted. -/
noncomputable def visits [Fintype V] (q : View K) (s : Fin T → V) (C : Finset (Fin T)) (m : ℕ)
    (i : Fin T) (h : List V) (b : V) (j : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (m + 1), (looks (q.permitted s h) s C i k).count (b, j)

/-- The looks of a whole pass with budgets up to `m`. -/
noncomputable def work [Fintype V] (q : View K) (s : Fin T → V) (C : Finset (Fin T)) (m : ℕ) :
    ℕ :=
  ∑ i : Fin T, ∑ h ∈ states q i, ∑ k ∈ Finset.range (m + 1),
    (looks (q.permitted s h) s C i k).length

/-- The sets of edited steps that the pass for a family of causes can meet at a history. The pass
starts with the empty set. A child gets the set `charge`, for the child's token and a possible
answer. -/
inductive Met (K : TokenKernel V) (s : Fin T → V) : List V → Finset (Fin T) → Prop
  | start : Met K s [] ∅
  | next {h : List V} {J : Finset (Fin T)} (i : Fin T) (len : h.length = i) (a b : V)
      (ok : Allowed K s h b) (from_h : Met K s h J) : Met K s (h ++ [a]) (charge s i J a b)

end Cost

open Cost

/-- The list of looks is complete. The value of a mark depends only on the marks at its looks. No
look has a larger budget than the mark itself. So for budgets up to `m` it is enough to store
`m + 1` marks of each kind at every visible state. -/
def LooksSuffice : Prop :=
  ∀ {V : Type} [Fintype V] {T : ℕ} (allowed : V → Prop) (s : Fin T → V) (C : Finset (Fin T))
    (i : Fin T) (k : ℕ), (∀ p ∈ looks allowed s C i k, p.2 ≤ k) ∧
    ∀ (every : Bool) (A A' : V × ℕ → Bool), (∀ p ∈ looks allowed s C i k, A p = A' p) →
      mark every allowed s C i k A = mark every allowed s C i k A'

/-- The calculation is correct. Under the conditions of the theorem on partial histories the array
at a visible state holds the two marks, for every group and budget. With full histories the
conditions always hold. -/
def ArrayCorrect : Prop :=
  ∀ {V : Type} [Fintype V] {T : ℕ} {K : TokenKernel V} (q : View K) (s : Fin T → V)
    {g : List V → Bool}, q.sufficient T g → ∀ (C : Finset (Fin T)) (n : ℕ) (h : List V) (k : ℕ),
    h.length + n = T →
      (array q true s g C n (q.rep h) k = true ↔ q.force s g C n h k) ∧
      (array q false s g C n (q.rep h) k = true ↔ q.can s g C n h k)

/-- The counts. The pass stays among the visible states. Every transition from a visible state is
looked at no more than three times for each budget of the next state. So a pass with budgets up
to `m` makes at most `3 (m + 1)` looks for each visible state before the end and each token. There
are at most `|V| ^ n` visible states after `n` steps, and exactly so many with full histories. -/
def PassCost : Prop :=
  ∀ {V : Type} [Fintype V] {T : ℕ} {K : TokenKernel V} (q : View K) (s : Fin T → V)
    (C : Finset (Fin T)) (m : ℕ),
    (∀ n, ∀ h ∈ states q n, ∀ b, q.rep (h ++ [b]) ∈ states q (n + 1)) ∧
    (∀ i h b j, visits q s C m i h b j ≤ 3) ∧
    work q s C m ≤ 3 * (m + 1) * Fintype.card V * ∑ n ∈ Finset.range T, (states q n).card ∧
    (∀ n, (states q n).card ≤ Fintype.card V ^ n) ∧
    ((∀ h, q.rep h = h) → ∀ n, (states q n).card = Fintype.card V ^ n)

/-- The size of the explicit tree. There are `|V| ^ n` histories of length `n`, and
`|V| ^ (|V| ^ n)` ways to choose one answer for each of them. With at least two tokens a run of
length `T` has at least `2 ^ T - 1` histories before its end. -/
def TreeSize : Prop :=
  ∀ (V : Type) [Fintype V] (n T : ℕ), Nat.card (Fin n → V) = Fintype.card V ^ n ∧
    Nat.card ((Fin n → V) → V) = Fintype.card V ^ (Fintype.card V ^ n) ∧
    (2 ≤ Fintype.card V → 2 ^ T ≤ (∑ n ∈ Finset.range T, Fintype.card V ^ n) + 1)

/-- One pass without edits serves every single step. The test for a step compares the changed
child at this step with marks that do not depend on the step. -/
def OnePass : Prop :=
  ∀ {V : Type} {T : ℕ} (Q : List V → (V → Prop) → Prop) (s : Fin T → V) (g : List V → Bool)
    (t : Fin T), Alternative Q s g t ↔
      ∃ a, a ≠ s t ∧ backward Q s g (∅ : Finset (Fin T)) (T - (t.val + 1)) (before [] s t ++ [a]) 0

/-- The pass for a family of causes meets at most `2 ^ |h|` sets of edited steps at a history
`h`, and it needs the values at these sets only. If the values `R` at the met sets obey the rules
of the pass, the value at the root is right. With `every` all possible answers have to win,
otherwise one of them. -/
def EditedSets : Prop :=
  ∀ {V : Type} {T : ℕ} (K : TokenKernel V) (s : Fin T → V),
    (∀ h : List V, {J | Met K s h J}.ncard ≤ 2 ^ h.length) ∧
    ∀ (every : Bool) (g : List V → Bool) (v : Version) (F : Family T)
      (R : List V → Finset (Fin T) → Prop),
      (∀ h J, h.length = T → Met K s h J → (R h J ↔ (g h = true → Covers v F J))) →
      (∀ (h : List V) (J : Finset (Fin T)) (lt : h.length < T), Met K s h J → (R h J ↔
        if every then ∀ b, Allowed K s h b → ∀ a, R (h ++ [a]) (charge s ⟨h.length, lt⟩ J a b)
        else ∃ b, Allowed K s h b ∧ ∀ a, R (h ++ [a]) (charge s ⟨h.length, lt⟩ J a b))) →
      (R [] ∅ ↔ if every then allGuard K s g v F T [] ∅ else someGuard K s g v F T [] ∅)

end WhichStep.Joint
