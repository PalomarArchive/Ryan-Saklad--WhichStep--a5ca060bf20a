module

public import WhichStep.Joint.CertaintyStatement
public import WhichStep.Joint.NessGroupStatement

/-! # Must some step of a group be a cause under the NESS test?

Start with the group and let a further step join as soon as its recorded token becomes impossible
after some history that agrees with the record outside the current set. The set at which this
procedure stops answers the question. The group must be blamed exactly if some successful transcript
agrees with the record outside this set.

* `FixedList`: if a group can be cleared for certain, one fixed list of causes does it.
* `Joins`: one step of the procedure.
* `MustNess`: some step of the group is a NESS cause in every refinement, on every sampler.
* `FreeSet`: the procedure and its answer.
* `NessAgainstModified`: the comparison with passing under the modified definition.
* `QueryAlone`: a query that must be blamed under NESS, though no change of it can repair the run.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability
open Structural

variable {V : Type} {T : ℕ}

/-- **One list suffices.** A group can be cleared almost surely on every sampler by one refinement
exactly if some fixed list of steps outside the group is the complete list of NESS causes, almost
surely on every sampler, in one refinement. -/
def FixedList : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] [Nontrivial V] {T : ℕ} {K : TokenKernel V},
  IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
  ∀ {g : List V → Bool}, g (List.ofFn s) = false → ∀ D : Finset (Fin T),
    CanClear g D (Sure K s) ↔ ∃ S : Finset (Fin T), S ⊆ Dᶜ ∧ RealizesNess g S (Sure K s)

/-- One step of the procedure. A step `r` outside the set `C` joins it, since its recorded token has
probability zero after some history that agrees with the record outside `C`. -/
def Joins (K : TokenKernel V) (s : Fin T → V) (C C' : Finset (Fin T)) : Prop :=
  ∃ r ∉ C, (∃ x : Fin T → V, (∀ j ∉ C, x j = s j) ∧ K (before [] x r) (s r) = 0) ∧
    C' = insert r C

/-- In every refinement in which all variables have finite reasons, and on every sampler, almost
surely some step of `D` is a NESS cause of the failure. -/
def MustNess [Inhabited V] (K : TokenKernel V) (s : Fin T → V) (g : List V → Bool)
    (D : Finset (Fin T)) : Prop :=
  ∀ (ν : Type) (W : ν → Type)
    (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
    Refines (Sum.inl (α := Option (Fin T))) N (model T g) → (∀ u, FiniteReasons N u) →
      Sure K s fun u => ∃ i ∈ D, Ness N u (.inl (some i)) (.inl none)

/-- **The free set.** Let the recorded run have positive probability. Start from any group `D` and
let steps join as long as possible.

* The procedure always stops at the same set `C`, in whatever order the steps join. The steps
  outside `C` are exactly those kept by the scan for possible answers.
* For a failed run some step of `D` must be a NESS cause exactly if some successful transcript
  agrees with the record outside `C`.
* Some legal table gives the recorded token wherever it is possible. At every such table the scan
  keeps the same steps as the scan for possible answers, for all groups at once. -/
def FreeSet : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] [Nontrivial V] {T : ℕ} {K : TokenKernel V},
  IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
    (∀ D : Finset (Fin T),
      let C := (retained (Allowed K s) s D)ᶜ
      Relation.ReflTransGen (Joins K s) D C ∧
      (∀ E, Relation.ReflTransGen (Joins K s) D E → (∀ E', ¬ Joins K s E E') → E = C) ∧
      ∀ {g : List V → Bool}, g (List.ofFn s) = false →
        (MustNess K s g D ↔ ∃ x : Fin T → V, g (List.ofFn x) = true ∧ ∀ i ∉ C, x i = s i)) ∧
    (∃ u, Legal K s u ∧ ∀ (i : Fin T) (h : List V), h.length = i → 0 < K h (s i) → u h = s i) ∧
    ∀ u, Legal K s u →
      (∀ (i : Fin T) (h : List V), h.length = i → 0 < K h (s i) → u h = s i) →
      ∀ D : Finset (Fin T),
        retained (fun h a => u h = a) s D = retained (Allowed K s) s D

/-- **NESS and the modified definition.** If `D` passes for certain under the modified definition,
then some step of `D` must be a NESS cause. The converse holds if the recorded token of every step
stays possible after every history of the same length. -/
def NessAgainstModified : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] [Nontrivial V] {T : ℕ} {K : TokenKernel V},
  IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
  ∀ {g : List V → Bool}, g (List.ofFn s) = false → ∀ D : Finset (Fin T),
    (Force K s g D T [] D.card → MustNess K s g D) ∧
      (RecordedPossible K s → MustNess K s g D → Force K s g D T [] D.card)

/-- **A query that must be blamed.** The first step sends one of the queries `0`, `1` and `2`. A
tool replies `0` to the query `0` and `1` to the query `1`. The record is `0 0`, and only `1 2` is
accepted. Then the query must be a NESS cause. But no change of the query passes at any table that
is compatible with the record, even if the reply may be held. -/
def QueryAlone : Prop :=
  ∀ {K : TokenKernel (Fin 3)}, IsRowStochastic K → 0 < K [] 0 → K [0] 0 = 1 → K [1] 1 = 1 →
    let g : List (Fin 3) → Bool := fun h => h == [1, 2]
    MustNess K (fun _ : Fin 2 => 0) g {0} ∧ ¬ Can K (fun _ : Fin 2 => 0) g {0} 2 [] 1

end WhichStep.Joint
