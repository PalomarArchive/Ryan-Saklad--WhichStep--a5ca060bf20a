module

public import WhichStep.Structural.Ness
public import WhichStep.Structural.OneBitStatement

/-! # Short corollaries on the range of verdicts: statements

* `ClearedWhereverPossible`: one refinement clears a group in every context in which some
  refinement can clear it.
* `NeverBothCleared`: two people who could each have been replaced by the other can both be
  cleared, but not by the same refinement.
* `JointCauseUndone`: more detail can always undo the verdict that several variables are a cause
  together.
* `NessRangeFinite`: the range of the NESS test, for finitely many variables.

The examples are in `CorollariesExample.lean`.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-- **One refinement clears a group wherever this is possible.** Every variable of `M` has at
least two values, and `A` does not contain `y`. One refinement clears `A` of `y` in every context
in which `A` does not pass for `y` in `M`. It adds one bit for each variable that comes after
some other one. If `M` has finitely many variables with distinct ranks, then no refinement clears
`A` in any other context. -/
def ClearedWhereverPossible : Prop :=
  ∀ (U ι : Type) (V : ι → Type) (M : Model U ι V), (∀ i (v : V i), ∃ w, w ≠ v) →
    ∀ (y : ι) (A : ι → Prop), ¬ A y →
      (∃ N : Model U (ι ⊕ Later M) (Sum.elim V (fun _ => Bool)),
        Refines (Sum.inl (α := ι)) N M ∧
          ∀ u, ¬ Passes M u (Keeps M u y) A → Cleared N u y A) ∧
      ((∀ i j, M.rank i = M.rank j → i = j) → (∃ m, ∀ i, M.rank i < m) →
        ∀ (ν : Type) (V' : ν → Type) (N : Model U (ι ⊕ ν) (Sum.elim V V')),
          Refines (Sum.inl (α := ι)) N M →
            ∀ u, Cleared N u y A → ¬ Passes M u (Keeps M u y) A)

/-- **Two people who could each have been replaced by the other.** Neither `a` nor `b` passes
alone for `y`, but the two pass together. Then some refinement clears `a`, and some refinement
clears `b`. No refinement clears both. Here `M` has finitely many variables with distinct ranks,
and each variable has at least two values. -/
def NeverBothCleared : Prop :=
  ∀ (U ι : Type) (V : ι → Type) (M : Model U ι V), (∀ i j, M.rank i = M.rank j → i = j) →
    (∃ m, ∀ i, M.rank i < m) → (∀ i (v : V i), ∃ w, w ≠ v) →
    ∀ (u : U) (a b y : ι), a ≠ y → b ≠ y →
      ¬ Passes M u (Keeps M u y) (fun k => k = a) →
      ¬ Passes M u (Keeps M u y) (fun k => k = b) →
      Passes M u (Keeps M u y) (fun k => k = a ∨ k = b) →
      (∀ c, c = a ∨ c = b → ∃ (ν : Type) (V' : ν → Type) (N : Model U (ι ⊕ ν) (Sum.elim V V')),
        Refines (Sum.inl (α := ι)) N M ∧ Cleared N u y (fun k => k = c)) ∧
      ¬ ∃ (ν : Type) (V' : ν → Type) (N : Model U (ι ⊕ ν) (Sum.elim V V')),
        Refines (Sum.inl (α := ι)) N M ∧ Cleared N u y (fun k => k = a ∨ k = b)

/-- **More detail can always undo a joint cause.** In one of the three versions, `C` is a cause
of `y` with at least two members. One added variable makes a member of `C` a cause of `y` on its
own, in all three versions. So `C` is no longer a cause of `y` in any of them. -/
def JointCauseUndone : Prop :=
  ∀ (U ι : Type) (V : ι → Type) (M : Model U ι V) (v : Version) (u : U) (C : ι → Prop) (y : ι),
    v.Cause M u C y → (∃ a b, C a ∧ C b ∧ a ≠ b) →
    ∃ (N : Model U (ι ⊕ Unit) (Sum.elim V (fun _ => Bool))) (x : ι),
      C x ∧ Refines (Sum.inl (α := ι)) N M ∧
      ∀ v' : Version, v'.Cause N u (fun k => k = .inl x) (.inl y) ∧ ¬ v'.Cause N u (old C) (.inl y)

/-- **The range of the NESS test for finitely many variables.** Let `M` have finitely many
variables with at least two values each. For every context `u` and every variable `y`, let `C u y`
be a set of variables before `y`. Some refinement with finitely many variables has exactly the
members of `C u y` as the old NESS causes of `y`, for all `u` and `y` at once, if and only if the
sets obey the rules (P) and (T). One added variable for each old one is enough. -/
def NessRangeFinite : Prop :=
  ∀ (U ι : Type) (V : ι → Type) (M : Model U ι V), (∃ l : List ι, ∀ i, i ∈ l) →
    (∀ i (v : V i), ∃ w, w ≠ v) →
    ∀ C : U → ι → ι → Prop, (∀ u y i, C u y i → M.rank i < M.rank y) →
      ((∃ (ν : Type) (V' : ν → Type) (N : Model U (ι ⊕ ν) (Sum.elim V V')),
          (∃ l : List ν, ∀ k, k ∈ l) ∧ Refines (Sum.inl (α := ι)) N M ∧
            ∀ u y i, Ness N u (.inl i) (.inl y) ↔ C u y i) ↔ NessRules M C) ∧
      (NessRules M C → ∃ N : Model U (ι ⊕ ι) (Sum.elim V V), Refines (Sum.inl (α := ι)) N M ∧
        ∀ u y i, Ness N u (.inl i) (.inl y) ↔ C u y i)

end WhichStep.Structural
