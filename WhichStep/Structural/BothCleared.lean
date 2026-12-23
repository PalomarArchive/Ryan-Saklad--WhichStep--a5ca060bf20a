module

public import WhichStep.Structural.TwoLamps

/-! # Suzy and Billy can both be cleared

As the story is told, Suzy's rock arrives first. In the story with the two roles exchanged,
Billy's rock arrives first. The two stories agree about the throws and the bottle. The throws
and the bottle are declared, the hits are not. If a model refines both stories, then neither
throw is a declared cause that the bottle shatters (`both_cleared_in`). The model `twoStories`
is of this kind (`both_cleared`). So the verdict that Suzy's throw is a declared cause can
change when a variable is added, and the verdict that Billy's throw is none cannot.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

variable {U : Type}

/-! ## Every model that refines both stories -/

/-- **The later throw is cleared.** Let `N` refine the story of Suzy and Billy along `f`, and
declare the two throws and the bottle. Then the throw in Billy's role, which arrives second, is not
a declared cause that the bottle shatters. The reason is that the story refines the lamp whose
second switch is only a backup, with Billy's throw as this switch. -/
theorem cleared_of_refines_rock {κ : Type} {f : Rock → κ} (inj : ∀ i j, f i = f j → i = j)
    {N : Model U κ (fun _ => Bool)} (ref : Refines f N rock) (u : U) {P : κ → Prop}
    (hP : ∀ k, P k ↔ k = f .suzy ∨ k = f .billy ∨ k = f .shatters) :
    ¬ DeclaredCause N u P (f .billy) (f .shatters) :=
  backup_not_declared_in (e := fun i => f (Via.inRock i))
    (fun i j q => by
      have := inj _ _ q
      revert this
      cases i <;> cases j <;> decide)
    (Refines.trans inj ref rock_refines_via) u hP

/-- **Each story clears one of the two.** Suppose that `N` refines the story as told along `f`
and the story with the two roles exchanged along `g`. The two throws and the bottle are the
same variables of `N` in both stories, and they are declared. Then neither throw is a declared
cause that the bottle shatters. -/
theorem both_cleared_in {κ : Type} {f g : Rock → κ} (injf : ∀ i j, f i = f j → i = j)
    (injg : ∀ i j, g i = g j → i = j) (suzy : g .billy = f .suzy) (billy : g .suzy = f .billy)
    (bottle : g .shatters = f .shatters) {N : Model U κ (fun _ => Bool)}
    (told : Refines f N rock) (exchanged : Refines g N rock) (u : U) {P : κ → Prop}
    (hP : ∀ k, P k ↔ k = f .suzy ∨ k = f .billy ∨ k = f .shatters) :
    ¬ DeclaredCause N u P (f .suzy) (f .shatters) ∧
      ¬ DeclaredCause N u P (f .billy) (f .shatters) := by
  refine ⟨?_, cleared_of_refines_rock injf told u hP⟩
  rw [← suzy, ← bottle]
  refine cleared_of_refines_rock injg exchanged u (fun k => (hP k).trans ?_)
  rw [suzy, billy, bottle]
  exact or_left_comm

/-! ## A model that refines both stories -/

/-- The two throws, the bottle, and two hits for each of the two stories. In the story as told
the hits are `suzyHits` and `billyHits`. In the story with the two roles exchanged they are
`billyHits'` and `suzyHits'`. -/
inductive TwoStories | suzy | billy | suzyHits | billyHits | billyHits' | suzyHits' | shatters
  deriving DecidableEq

/-- **Both stories in one model.** Each hit follows the equation of its story. The bottle
follows the majority of three votes. The first two votes are the equations of the bottle in the
two stories. The third vote says that nobody throws. -/
def twoStories : Model U TwoStories (fun _ => Bool) where
  rank
    | .suzy => 0 | .billy => 0 | .suzyHits => 1 | .billyHits' => 1
    | .billyHits => 2 | .suzyHits' => 2 | .shatters => 3
  eqn _ i x := match i with
    | .suzy => true
    | .billy => true
    | .suzyHits => x .suzy (by decide)
    | .billyHits => x .billy (by decide) && !x .suzyHits (by decide)
    | .billyHits' => x .billy (by decide)
    | .suzyHits' => x .suzy (by decide) && !x .billyHits' (by decide)
    | .shatters => majority (x .suzyHits (by decide) || x .billyHits (by decide))
        (x .billyHits' (by decide) || x .suzyHits' (by decide))
        (!(x .suzy (by decide) || x .billy (by decide)))

/-- The places of the story as told. -/
def Rock.told : Rock → TwoStories
  | .suzy => .suzy | .billy => .billy | .suzyHits => .suzyHits | .billyHits => .billyHits
  | .shatters => .shatters

/-- The places of the story with the two roles exchanged. Billy takes the role of Suzy, and
Suzy takes the role of Billy. -/
def Rock.exchanged : Rock → TwoStories
  | .suzy => .billy | .billy => .suzy | .suzyHits => .billyHits' | .billyHits => .suzyHits'
  | .shatters => .shatters

/-- As long as the two hits of the other story follow their equations, their vote and the third
vote are opposite. So the vote of this story decides. -/
theorem majority_decides (p s b : Bool) :
    majority p (b || (s && !b)) (!(s || b)) = p ∧
      majority (s || (b && !s)) p (!(s || b)) = p := by
  revert p s b
  decide

/-- The joint model refines the story as told. -/
theorem twoStories_refines_told : Refines Rock.told (twoStories (U := U)) rock := by
  refine refines_of_equations (fun u D new i free => ?_)
  have h₁ : D .billyHits' = none := new _ (by intro i; cases i <;> exact nofun)
  have h₂ : D .suzyHits' = none := new _ (by intro i; cases i <;> exact nofun)
  cases i with
  | shatters =>
    refine (Model.solve_free _ free).trans ?_
    show majority ((twoStories (U := U)).solve u D .suzyHits ||
        (twoStories (U := U)).solve u D .billyHits)
      ((twoStories (U := U)).solve u D .billyHits' || (twoStories (U := U)).solve u D .suzyHits')
      (!((twoStories (U := U)).solve u D .suzy || (twoStories (U := U)).solve u D .billy)) =
      ((twoStories (U := U)).solve u D .suzyHits || (twoStories (U := U)).solve u D .billyHits)
    have one : (twoStories (U := U)).solve u D .billyHits' =
      (twoStories (U := U)).solve u D .billy := Model.solve_free _ h₁
    have two : (twoStories (U := U)).solve u D .suzyHits' =
      ((twoStories (U := U)).solve u D .suzy &&
        !(twoStories (U := U)).solve u D .billyHits') := Model.solve_free _ h₂
    rw [two, one]
    exact (majority_decides _ _ _).1
  | _ => exact Model.solve_free _ free

/-- The joint model refines the story with the two roles exchanged. -/
theorem twoStories_refines_exchanged : Refines Rock.exchanged (twoStories (U := U)) rock := by
  refine refines_of_equations (fun u D new i free => ?_)
  have h₁ : D .suzyHits = none := new _ (by intro i; cases i <;> exact nofun)
  have h₂ : D .billyHits = none := new _ (by intro i; cases i <;> exact nofun)
  cases i with
  | shatters =>
    refine (Model.solve_free _ free).trans ?_
    show majority ((twoStories (U := U)).solve u D .suzyHits ||
        (twoStories (U := U)).solve u D .billyHits)
      ((twoStories (U := U)).solve u D .billyHits' || (twoStories (U := U)).solve u D .suzyHits')
      (!((twoStories (U := U)).solve u D .suzy || (twoStories (U := U)).solve u D .billy)) =
      ((twoStories (U := U)).solve u D .billyHits' || (twoStories (U := U)).solve u D .suzyHits')
    have one : (twoStories (U := U)).solve u D .suzyHits =
      (twoStories (U := U)).solve u D .suzy := Model.solve_free _ h₁
    have two : (twoStories (U := U)).solve u D .billyHits =
      ((twoStories (U := U)).solve u D .billy &&
        !(twoStories (U := U)).solve u D .suzyHits) := Model.solve_free _ h₂
    rw [two, one]
    exact (majority_decides _ _ _).2
  | _ => exact Model.solve_free _ free

/-- **Suzy and Billy can both be cleared.** The model `twoStories` refines the story as told,
and it refines the story with the two roles exchanged. The throws and the bottle are declared.
Then neither Suzy's throw nor Billy's throw is a declared cause that the bottle shatters. In
the story as told, Suzy's throw is one, see `suzy_not_billy_declared`. -/
theorem both_cleared (u : U) :
    ((∀ i j : Rock, i.told = j.told → i = j) ∧
      Refines Rock.told (twoStories (U := U)) rock) ∧
    ((∀ i j : Rock, i.exchanged = j.exchanged → i = j) ∧
      Refines Rock.exchanged (twoStories (U := U)) rock) ∧
    ¬ DeclaredCause (twoStories (U := U)) u
      (fun k => k = .suzy ∨ k = .billy ∨ k = .shatters) .suzy .shatters ∧
    ¬ DeclaredCause (twoStories (U := U)) u
      (fun k => k = .suzy ∨ k = .billy ∨ k = .shatters) .billy .shatters := by
  have injf : ∀ i j : Rock, i.told = j.told → i = j := by
    intro i j; cases i <;> cases j <;> decide
  have injg : ∀ i j : Rock, i.exchanged = j.exchanged → i = j := by
    intro i j; cases i <;> cases j <;> decide
  exact ⟨⟨injf, twoStories_refines_told⟩, ⟨injg, twoStories_refines_exchanged⟩,
    both_cleared_in injf injg rfl rfl rfl twoStories_refines_told twoStories_refines_exchanged u
      (fun _ => Iff.rfl)⟩

end WhichStep.Structural
