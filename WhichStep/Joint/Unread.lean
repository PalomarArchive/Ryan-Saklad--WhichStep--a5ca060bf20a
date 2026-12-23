module

public import WhichStep.Joint.UnreadStatement

/-! # Unread fields are passive, by induction on the rank -/

@[expose] public section

namespace WhichStep.Joint

open Structural

variable {U ι ν : Type} {V : ι → Type} {W : ν → Type}

/-- If no old equation reads a new field, then setting new fields does not move old values. -/
theorem Unread.passive {N : Model U (ι ⊕ ν) (Sum.elim V W)} {M : Model U ι V} (unread : Unread N)
    (ref : Refines (Sum.inl (α := ι)) N M) : Passive N M := by
  intro u d i
  let free : Act (Sum.elim V W)
    | .inl j => d (.inl j)
    | .inr _ => none
  have lift : Lifts (W := Sum.elim V W) (Sum.inl (α := ι)) (fun j => d (.inl j)) free := by
    refine ⟨fun _ => rfl, ?_⟩
    rintro (j | _) h
    · exact (h j rfl).elim
    · rfl
  have same : ∀ n i, N.rank (.inl i) = n → N.solve u d (.inl i) = N.solve u free (.inl i) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro i rfl
      cases e : d (.inl i) with
      | some v => exact (N.solve_set e).trans (N.solve_set (d := free) (i := .inl i) e).symm
      | none =>
        refine (N.solve_free e).trans (Eq.trans ?_ (N.solve_free (d := free) (i := .inl i) e).symm)
        exact unread u i _ _ fun j h => ih _ h j rfl
  exact (same _ i rfl).trans (ref u _ free lift i)

theorem unread_passive : UnreadPassive := by
  intro U ι ν V W N M ref unread
  have passive := unread.passive ref
  exact ⟨passive, fun v u C y => passive.cause v u C y⟩

/-- With one added variable before `y`, the log is unread if the new equation of `y` ignores it. -/
theorem addOne_unread (M : Model U ι V) (y : ι) {S : Type}
    (g : U → ((i : ι) → V i) → S) (f : U → ((i : ι) → V i) → V y) :
    Unread (addOne M y g fun u x _ => f u x) := by
  intro u i a a' same
  have values : (fun j => if l : 2 * M.rank j + 1 < 2 * M.rank i + 1 then a (.inl j) l
      else M.actual u j) = fun j => if l : 2 * M.rank j + 1 < 2 * M.rank i + 1 then a' (.inl j) l
      else M.actual u j := by
    funext j
    exact dite_congr rfl (fun l => same j l) fun _ => rfl
  by_cases q : i = y
  · subst q
    refine (dite_eq_left rfl).trans (Eq.trans ?_ (dite_eq_left rfl).symm)
    exact congrArg (f u) values
  · refine (dite_eq_right q).trans (Eq.trans ?_ (dite_eq_right q).symm)
    exact congrArg (M.eqn u i) (funext fun j => funext fun l => same j _)

namespace Tool

theorem passive_log : PassiveLog := by
  have ref : Refines (Sum.inl (α := Step)) copied flat :=
    addOne_refines flat Y rejection _ fun _ _ => rfl
  have passive : Passive copied flat :=
    (addOne_unread flat Y rejection fun _ x => (x B && x C : Bool)).passive ref
  refine ⟨ref, fun u d D lift => ?_, fun v D => (passive.cause v zeros D Y).trans ?_⟩
  · have new : D L = none := lift.2 _ (fun _ q => by cases q)
    refine (addOne_new flat Y rejection _ u new).trans
      (Eq.trans ?_ (addOne_new flat Y rejection decision u new).symm)
    have olds_eq : olds copied u D = olds logged u D :=
      funext fun i => (ref u d D lift i).trans (same_predictions u d D lift i).symm
    exact congrArg (fun x => rejection u (trunc flat u x (flat.rank Y))) olds_eq
  · cases v with
    | modified => exact flat_modified D
    | original => exact flat_older .original (by intro h; cases h) D
    | updated => exact flat_older .updated (by intro h; cases h) D

end Tool

end WhichStep.Joint
