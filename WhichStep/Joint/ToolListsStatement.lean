module

public import WhichStep.Joint.FamilyStatement
public import WhichStep.Joint.FieldStatement
public import WhichStep.Joint.RateStatement
public import WhichStep.Joint.ToolLogged

/-! # The three-bit example: marks, lists, families and frequencies

The record is `000` and success means that the certificate `B` and the usable answer `C` are both
one. Every answer is a fair coin at every history. The first engine returns its coin at each
step. The statements collect what the text says about this example beyond the two tables of
causes.
-/

@[expose] public section

namespace WhichStep.Joint.Tool

open Basic.Sequence
open Replay Structural

/-- One step before refinement. No change of one step forces a success. A change of `A` or of `B`
can lead to one, a change of `C` cannot. -/
def StepMarks : Prop :=
  ∀ i : Fin 3,
    ¬ Alternative (fun h P => ∀ a, Allowed kernel failed h a → P a) failed success i ∧
    (Alternative (fun h P => ∃ a, Allowed kernel failed h a ∧ P a) failed success i ↔ i ≠ 2)

/-- Groups. A group is certain exactly if it contains `B` and `C`. It can pass exactly if it
contains `A` or `B`. -/
def GroupMarks : Prop :=
  ∀ D : Finset (Fin 3),
    (Force kernel failed success D 3 [] D.card ↔ 1 ∈ D ∧ 2 ∈ D) ∧
    (Can kernel failed success D 3 [] D.card ↔ 0 ∈ D ∨ 1 ∈ D)

/-- Lists. A list can occur exactly if it contains `B` or `C`. One refinement gives a list almost
surely on every engine exactly if it contains `A` and `B`. -/
def PossibleLists : Prop :=
  ∀ S : Finset (Fin 3),
    (RealizesList success S (PossibleOnRun kernel failed) ↔ 1 ∈ S ∨ 2 ∈ S) ∧
    (RealizesList success S (Sure kernel failed) ↔ 0 ∈ S ∧ 1 ∈ S)

/-- Before refinement the modified test on the first engine has no singleton cause, and its list
of blamed steps is `B`, `C`. -/
def FlatList : Prop :=
  (∀ i : Fin 3, ¬ Version.modified.Cause flat zeros (fun k => k = some i) Y) ∧
  ∀ i : Fin 3, Version.modified.Blames flat zeros (some i) Y ↔ i = 1 ∨ i = 2

/-- The other checker. Its field says that a certificate was supplied but the answer is not
usable. The outcome is a success if a certificate was supplied and this field is low. -/
noncomputable abbrev certified : Model Context Field Extended :=
  addOne flat Y (fun _ x => x B && !x C) fun _ x l => x B && !l

/-- The two checkers on the first engine. The causes with the first checker, including those that
contain its field, are exactly the single steps `A` and `C`. The causes with the second checker
are exactly the single step `B`. This holds under all three definitions. Both checkers are the
construction with one added field, for the lists `A`, `C` and `B`. -/
def CheckerCauses : Prop :=
  Refines (Sum.inl (α := Step)) logged flat ∧ Refines (Sum.inl (α := Step)) certified flat ∧
  (∀ (v : Version) D, v.Cause logged zeros D (.inl Y) ↔
    D = (fun k => k = .inl A) ∨ D = fun k => k = .inl C) ∧
  (∀ (v : Version) D, v.Cause certified zeros D (.inl Y) ↔ D = fun k => k = .inl B) ∧
  (∀ d, (Field.build failed success zeros {0, 2}).solve zeros d = logged.solve zeros d) ∧
  ∀ d, (Field.build failed success zeros {1}).solve zeros d = certified.solve zeros d

/-- With the first checker the step `C` is a cause on its own at every legal table, under all
three definitions. Without it the modified test clears `C` at every legal table. -/
def GateTurnsVerdict : Prop :=
  ∀ u : Context, Legal kernel failed u →
    ¬ Version.modified.Cause flat u (fun k => k = C) Y ∧
    ∀ v : Version, v.Cause logged u (fun k => k = .inl C) (.inl Y)

/-- How often is the request `A` blamed, over all refinements? On the first engine this
conditional probability is zero or one, and both occur. On the second engine it is always one.
This holds for each definition, for singleton causes and for membership in a cause. -/
def RequestFrequencies : Prop :=
  ∀ (flip : Bool) (v : Version) (member : Bool) (p : ℝ),
    (∃ (ν : Type) (W : ν → Type)
        (N : Model (List Bool → Bool) (Option (Fin 3) ⊕ ν) (Sum.elim (Value Bool) W)),
      Refines (Sum.inl (α := Option (Fin 3))) N (model 3 success) ∧
        onRun coin (sample flip) failed (StepVerdict N 0 v member) = p) ↔
    p = 1 ∨ flip = false ∧ p = 0

/-- A third engine. It returns the coin, except that it complements the last coin after a
certificate. -/
def thirdSample (h : List Bool) (z : Bool) : Bool := if h.getD 1 false then !z else z

/-- Two pairs whose verdict varies. The pair `B`, `C` is a modified cause on the first engine
before the field is added and none afterwards. On the third engine it is none even before. The
pair `A`, `C` fails the modified test on the first engine, so one refinement makes it an updated
cause there. On the second engine it passes, and no refinement makes it an updated cause. -/
def PairsVary : Prop :=
  (Version.modified.Cause flat zeros (group {1, 2}) Y ∧
    ¬ Version.modified.Cause logged zeros (old (group {1, 2})) (.inl Y)) ∧
  (IsSampler kernel 3 coin thirdSample ∧
    ∀ w : Fin 3 → Bool, rollout thirdSample [] 3 w = failed →
      Pass success ({1} : Finset (Fin 3)) (response thirdSample w) ∧
      ¬ Version.modified.Cause flat (response thirdSample w) (group {1, 2}) Y) ∧
  (¬ Pass success ({0, 2} : Finset (Fin 3)) zeros ∧
    ∃ (ν : Type) (W : ν → Type)
      (N : Model (List Bool → Bool) (Option (Fin 3) ⊕ ν) (Sum.elim (Value Bool) W)),
      Refines (Sum.inl (α := Option (Fin 3))) N (model 3 success) ∧
      Version.updated.Cause N zeros (old (group {0, 2})) (.inl none)) ∧
  ∀ w : Fin 3 → Bool, rollout (sample true) [] 3 w = failed →
    Pass success ({0, 2} : Finset (Fin 3)) (response (sample true) w) ∧
    Fixed .updated success ({0, 2} : Finset (Fin 3)) false (response (sample true) w)

/-- Families. There are 19 antichains of nonempty sets of the three steps, including the empty
family. The first part says which of them occur with positive probability on some engine in some
refinement, for each definition. There are 13 under the modified definition, 8 under the updated
one and 6 under the original one. The three pairs without a singleton are possible under the
modified definition. The older definitions always make `B` or `C` a cause on its own. -/
def PossibleFamilies : Prop :=
  (∀ F : Family 3, ProperFamily F →
    (RealizesFamily .modified success F (PossibleOnRun kernel failed) ↔ ∃ D, F D ∧ D ⊆ {1, 2}) ∧
    (RealizesFamily .updated success F (PossibleOnRun kernel failed) ↔ F {1} ∨ F {2}) ∧
    (RealizesFamily .original success F (PossibleOnRun kernel failed) ↔
      (F {1} ∨ F {2}) ∧ ∀ D, F D → ∃ i, D = {i})) ∧
  {F : Family 3 | ProperFamily F}.ncard = 19 ∧
  {F : Family 3 | ProperFamily F ∧
    RealizesFamily .modified success F (PossibleOnRun kernel failed)}.ncard = 13 ∧
  {F : Family 3 | ProperFamily F ∧
    RealizesFamily .updated success F (PossibleOnRun kernel failed)}.ncard = 8 ∧
  {F : Family 3 | ProperFamily F ∧
    RealizesFamily .original success F (PossibleOnRun kernel failed)}.ncard = 6 ∧
  RealizesFamily (T := 3) .modified success (fun D => D = {0, 1} ∨ D = {0, 2} ∨ D = {1, 2})
    (PossibleOnRun kernel failed)

end WhichStep.Joint.Tool
