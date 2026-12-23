module

public import WhichStep.Structural.Older

/-! # One added bit per variable is enough: statements

`freedom` in `Main.lean` realizes every permitted choice of passing groups with one bit for
every value of every variable. One bit for every variable is enough (`OneBitEnough`). A variable
with nothing before it needs none. The old variables may have equal ranks, and there may be
infinitely many of them.

`TotalFreedom` is the theorem on total freedom as one equivalence: a choice of families occurs
in some refinement if and only if it satisfies the three conditions.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

section

variable {U ι : Type} {V : ι → Type}

/-- The old variables that come after some other one. Each of them gets one added bit. -/
abbrev Later (M : Model U ι V) : Type := {j : ι // ∃ i, M.rank i < M.rank j}

end

/-- **One bit per variable is enough.** Every variable has at least two values. For every context
and outcome, `F` is a choice of groups that is permitted: groups that pass in the original model
are included, larger groups are included, only members before the outcome count, and the empty
group is excluded. Then some refinement has these passing groups. It adds one bit for each
variable that comes after some other one, and it keeps the order of the old variables. A group
passes in it exactly if its old members form a group of `F`. So no added bit belongs to a
cause. -/
def OneBitEnough : Prop :=
  ∀ (U ι : Type) (V : ι → Type) (M : Model U ι V), (∀ i (v : V i), ∃ w, w ≠ v) →
    ∀ F : U → ι → (ι → Prop) → Prop, Choice M F →
    ∃ N : Model U (ι ⊕ Later M) (Sum.elim V (fun _ => Bool)),
      Refines (Sum.inl (α := ι)) N M ∧
      (∀ i j, M.rank i < M.rank j ↔ N.rank (.inl i) < N.rank (.inl j)) ∧
      (∀ u y (G : ι ⊕ Later M → Prop), ¬ G (.inl y) →
        (Passes N u (Keeps N u (.inl y)) G ↔ F u y (fun i => G (.inl i)))) ∧
      ∀ (u : U) (y : ι) (G : ι ⊕ Later M → Prop) (h : Later M),
        Version.modified.Cause N u G (.inl y) → ¬ G (.inr h)

/-- **Total freedom, as one equivalence.** Every variable has at least two values. For every
context `u` and every outcome `y`, let `F u y` be a family of groups of variables before `y`.
These families are the passing groups of old variables before `y` in some refinement if and only
if

* every group before `y` that passes in the original model is in the family,
* with a group, every larger group before `y` is in the family, and
* the empty group is not in the family. -/
def TotalFreedom : Prop :=
  ∀ (U ι : Type) (V : ι → Type) (M : Model U ι V), (∀ i (v : V i), ∃ w, w ≠ v) →
    ∀ F : U → ι → (ι → Prop) → Prop,
    ((∀ u y C, (∀ i, C i → M.rank i < M.rank y) → Passes M u (Keeps M u y) C → F u y C) ∧
      (∀ u y C C', (∀ i, C' i → M.rank i < M.rank y) → (∀ i, C i → C' i) → F u y C → F u y C') ∧
      ∀ u y, ¬ F u y (fun _ => False)) ↔
    ∃ (ν : Type) (V' : ν → Type) (N : Model U (ι ⊕ ν) (Sum.elim V V')),
      Refines (Sum.inl (α := ι)) N M ∧
        ∀ u y C, (∀ i, C i → M.rank i < M.rank y) →
          (Passes N u (Keeps N u (.inl y)) (old C) ↔ F u y C)

end WhichStep.Structural
