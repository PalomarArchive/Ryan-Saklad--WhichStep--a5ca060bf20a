module

public import WhichStep.Parents.GroupedDesignStatement

/-! # Reading an indexed list before an adaptive search

Each index gets its own answer, even if two settings coincide. A wrong answer at an
index spends one error from the budget available to the rest of the experiment.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset Basic.Sequence

variable {Q J Y O : Type*} [DecidableEq J]

/-- Write one answer per listed index into the table before continuing the search. -/
def indexedReads (rows : J → Q) (next : (J → Y) → QueryTree Q Y O) :
    List J → (J → Y) → QueryTree Q Y O
  | [], y => next y
  | j :: js, y => .ask (rows j) fun a => indexedReads rows next js (Function.update y j a)

variable [Fintype J]

/-- Read the setting at each index once, then choose a tree using the reported table. -/
noncomputable def noisyPrefix [Nonempty Y] (rows : J → Q)
    (next : (J → Y) → QueryTree Q Y O) : QueryTree Q Y O :=
  indexedReads rows next univ.toList (fun _ => Classical.arbitrary Y)

variable [DecidableEq Y] {f : Q → Y} {out : O} {e T : ℕ}

/-- Count only errors at indices that are no longer pending. -/
private theorem indexedReads_ok (rows : J → Q) (next : (J → Y) → QueryTree Q Y O)
    (h : ∀ (y : J → Y) (k : ℕ), hammingDist y (f ∘ rows) + k ≤ e →
      ReadGuarantee f out (next y) k T)
    (js : List J) (y : J → Y) (k : ℕ)
    (budget : #{i | i ∉ js ∧ y i ≠ f (rows i)} + k ≤ e) :
    ReadGuarantee f out (indexedReads rows next js y) k (js.length + T) := by
  induction js generalizing y k with
  | nil =>
    simp only [indexedReads, List.length_nil, zero_add]
    exact h y k (by simpa [hammingDist] using budget)
  | cons j js ih =>
    rw [indexedReads, ReadGuarantee, List.length_cons,
      show js.length + 1 + T - 1 = js.length + T by omega]
    refine ⟨by omega, ih _ _ ?_, fun a _ pos => ih _ _ ?_⟩
    · apply le_trans _ budget
      apply Nat.add_le_add_right
      apply card_le_card
      intro i hi
      obtain ⟨mem, ne⟩ := (mem_filter.mp hi).2
      by_cases eq : i = j
      · subst i; simp at ne
      · exact mem_filter.mpr ⟨mem_univ _, by simp [eq, mem], by simpa [eq] using ne⟩
    · let old : Finset J := {i ∈ univ | i ∉ j :: js ∧ y i ≠ f (rows i)}
      have sub : {i ∈ (univ : Finset J) | i ∉ js ∧ Function.update y j a i ≠ f (rows i)} ⊆
          insert j old := by
        intro i hi
        obtain ⟨mem, ne⟩ := (mem_filter.mp hi).2
        by_cases eq : i = j
        · exact mem_insert.mpr (.inl eq)
        · exact mem_insert.mpr (.inr (mem_filter.mpr
            ⟨mem_univ _, by simp [eq, mem], by simpa [eq] using ne⟩))
      have le := (card_le_card sub).trans (card_insert_le j old)
      change #old + k ≤ e at budget
      omega

/-- Each incorrect row spends one error. The suffix need only handle the remaining budget. -/
theorem noisyPrefix_ok [Nonempty Y] (rows : J → Q) (next : (J → Y) → QueryTree Q Y O)
    (h : ∀ (y : J → Y) (k : ℕ), hammingDist y (f ∘ rows) + k ≤ e →
      ReadGuarantee f out (next y) k T) :
    ReadGuarantee f out (noisyPrefix rows next) e (Fintype.card J + T) := by
  simpa only [noisyPrefix, length_toList, card_univ] using
    indexedReads_ok rows next h univ.toList (fun _ => Classical.arbitrary Y) e (by simp)

end WhichStep.Parents
