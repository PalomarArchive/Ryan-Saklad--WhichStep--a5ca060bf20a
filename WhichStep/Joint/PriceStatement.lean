module

public import WhichStep.Joint.FamilyStatement

/-! # A failed price lookup

A customer asks for the current price in dollars. The agent makes three choices.

| Step | `false` | `true` | Natural response |
|---|---|---|---|
| `0`, source | cache | live | fair coin |
| `1`, tool reply | old | new | old after cache, new after live |
| `2`, unit | euro | dollar | fair coin after every history |

The recorded run is `false, false, false`. The checker accepts a new price in dollars. The
statements cover every number and every table row of this example.

* `PriceTable`: all causes in the model without an intermediate variable and in the two graders with
  one.
* `PriceEngines`: two samplers with the same rerun laws that disagree about one change.
* `PriceRates`: the probability of the record and the success rates of fresh reruns.
* `PriceLists`: the certain groups and the possible lists of blamed steps.
* `PriceFamilies`: how many families of causes are possible under each definition.
* `ReviewStep`: a fourth step that may request a review.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability
open Replay Structural

namespace Price

/-- The chances of the three choices. The source and the unit are fair coins. The reply is as new
as the source. -/
noncomputable def shop : TokenKernel Bool
  | [a], b => if b = a then 1 else 0
  | _, _ => 1 / 2

/-- The checker accepts a new price in dollars. -/
def dollars : List Bool → Bool := fun h => h.getD 1 false && h.getD 2 false

/-- **The price is checked first.** The added flag says that the price is new and the unit is not
the dollar, so the check of the unit has failed. The outcome is one if the price is new and the
flag is down. -/
noncomputable def priceFirst : Model (List Bool → Bool) (Option (Fin 3) ⊕ Unit)
    (Sum.elim (Value Bool) fun _ => Bool) :=
  addOne (model 3 dollars) none (fun _ x => (x (some 1) : Bool) && !(x (some 2) : Bool))
    (fun _ x flag => ((x (some 1) : Bool) && !flag : Bool))

/-- **The unit is checked first.** The added flag says that the unit is the dollar and the price is
old, so the check of the price has failed. The outcome is one if the unit is the dollar and the
flag is down. -/
noncomputable def unitFirst : Model (List Bool → Bool) (Option (Fin 3) ⊕ Unit)
    (Sum.elim (Value Bool) fun _ => Bool) :=
  addOne (model 3 dollars) none (fun _ x => (x (some 2) : Bool) && !(x (some 1) : Bool))
    (fun _ x flag => ((x (some 2) : Bool) && !flag : Bool))

/-- **Two engines.** One fair bit per step picks a position on a menu. The menu of the unit is
(euro, dollar) on engine I, which is `engine false`. On engine II, which is `engine true`, a new
reply reverses this menu. -/
def engine (second : Bool) : List Bool → Bool → Bool
  | [a], _ => a
  | [_, b], z => if second && b then !z else z
  | _, z => z

/-- The chances with a fourth step. It sends the answer (`false`) or requests a review (`true`),
with equal probability. -/
noncomputable def withReview : TokenKernel Bool :=
  fun h b => if h.length = 3 then 1 / 2 else shop h b

/-- A review always repairs the answer. Without a review the checker decides as before. -/
def reviewed : List Bool → Bool := fun h => h.getD 3 false || dollars h

end Price

open Price

/-- **The table of causes.** Both graders reach the same decision as the checker under every
intervention on the three steps. On the recorded run no flag is raised. Now take a table that fits
the record and answers euro after every reply. The following lists are complete. They include all
groups with the flag.

* Without an intermediate variable the causes under the modified definition are the source with the
  unit, and the reply with the unit. Under the two older definitions they are the three single
  steps.
* If the price is checked first, the causes are the source alone and the reply alone, under all
  three definitions.
* If the unit is checked first, the only cause is the unit alone, under all three definitions. -/
def PriceTable : Prop :=
  let s : Fin 3 → Bool := fun _ => false
  Refines (Sum.inl (α := Option (Fin 3))) priceFirst (model 3 dollars) ∧
  Refines (Sum.inl (α := Option (Fin 3))) unitFirst (model 3 dollars) ∧
  (∀ u, Legal shop s u →
    priceFirst.actual u (.inr ()) = false ∧ unitFirst.actual u (.inr ()) = false) ∧
  ∀ u, Legal shop s u → (∀ a b, u [a, b] = false) →
    (∀ G, Version.modified.Cause (model 3 dollars) u G none ↔
      G = group {0, 2} ∨ G = group {1, 2}) ∧
    (∀ v : Version, v ≠ .modified → ∀ G, v.Cause (model 3 dollars) u G none ↔
      G = group {0} ∨ G = group {1} ∨ G = group {2}) ∧
    (∀ (v : Version) (G), v.Cause priceFirst u G (.inl none) ↔
      G = old (group {0}) ∨ G = old (group {1})) ∧
    ∀ (v : Version) (G), v.Cause unitFirst u G (.inl none) ↔ G = old (group {2})

/-- **How the menu is ordered.** The noise of each step is one fair bit.

* Both engines are samplers for the same chances, so every rerun experiment agrees.
* The recorded run shows that the first position was chosen for the unit. Switch to the live source
  and keep the noise. Engine I fails and engine II succeeds, on every noise that fits the record.
  So the two engines give the source the blame `0` and `1`.
* On engine I the recorded noise answers euro after every reply. On engine II it answers dollar
  after every new reply.
* If the unit is checked first on engine II, each of the three steps is a cause on its own under all
  three definitions. -/
def PriceEngines : Prop :=
  let s : Fin 3 → Bool := fun _ => false
  let r : List Bool → ℝ := fun h => if dollars h then 1 else 0
  let coin := (uniformPMF Bool).toMeasure
  (∀ second, IsSampler shop 3 coin (engine second)) ∧
  (∀ (second : Bool) (w : Fin 3 → Bool), rollout (engine second) [] 3 w = s → w 2 = false ∧
    dollars (List.ofFn (rollout (Replay.changed (engine second) 0 true) [] 3 w)) = second) ∧
  blame coin (engine false) r s 0 true = 0 ∧ blame coin (engine true) r s 0 true = 1 ∧
  (∀ w, rollout (engine false) [] 3 w = s → ∀ a b, response (engine false) w [a, b] = false) ∧
  ∀ w, rollout (engine true) [] 3 w = s → (∀ a b, response (engine true) w [a, b] = b) ∧
    ∀ (v : Version) (i : Fin 3),
      v.Cause unitFirst (response (engine true) w) (fun k => k = .inl (some i)) (.inl none)

/-- **Fresh reruns.** The recorded run has probability `1 / 4`. After a change of the source or of
the reply a fresh rerun succeeds with probability `1 / 2`. A correction of the unit alone leaves
the old price, so it never succeeds. -/
def PriceRates : Prop :=
  let s : Fin 3 → Bool := fun _ => false
  let r : List Bool → ℝ := fun h => if dollars h then 1 else 0
  traceMass shop [] 3 s = 1 / 4 ∧
  rerunBlame shop r s 0 true = 1 / 2 ∧ rerunBlame shop r s 1 true = 1 / 2 ∧
  rerunBlame shop r s 2 true = 0

/-- **What survives.**

* A group is certain to contain a blamed step, in every refinement and under each definition,
  exactly if it contains the source and the unit or the reply and the unit. So these two pairs are
  the smallest certain groups.
* The first pair works if the source is set to live, the unit to the dollar, and the reply updates.
  No run succeeds with the reply frozen at its old value.
* Exactly five lists of blamed steps are possible. For each of them one refinement makes every
  listed step a cause on its own under all three definitions, with no other step in any cause. No
  other list is possible under any single definition. -/
def PriceLists : Prop :=
  let s : Fin 3 → Bool := fun _ => false
  let lists : Set (Finset (Fin 3)) := {{2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}}
  (∀ (v : Version) (D : Finset (Fin 3)),
    Sure shop s (HitsEveryList v dollars D) ↔ {0, 2} ⊆ D ∨ {1, 2} ⊆ D) ∧
  (∀ u, Legal shop s u → dollars [true, u [true], true] = true) ∧
  (∀ a c, dollars [a, false, c] = false) ∧
  (∀ S : Finset (Fin 3), RealizesList dollars S (PossibleOnRun shop s) ↔ S ∈ lists) ∧
  ∀ (v : Version) (S : Finset (Fin 3)),
    (∃ (ν : Type) (W : ν → Type)
      (N : Model (List Bool → Bool) (Option (Fin 3) ⊕ ν) (Sum.elim (Value Bool) W)),
      Refines (Sum.inl (α := Option (Fin 3))) N (model 3 dollars) ∧
        PossibleOnRun shop s (BlamedList N S v)) ↔ S ∈ lists

/-- **Counts of families.** A family of causes is an antichain of nonempty sets of the three steps.
There are `19` of them. A family is possible if, for some sampler and some refinement, it is with
positive probability exactly the family of all causes that contain a step. Under the modified
definition `10` families are possible, under the updated one `6` and under the original one `5`. -/
def PriceFamilies : Prop :=
  let s : Fin 3 → Bool := fun _ => false
  let possible (v : Version) := {F : Family 3 | ProperFamily F ∧
    RealizesFamily v dollars F (PossibleOnRun shop s)}
  {F : Family 3 | ProperFamily F}.ncard = 19 ∧
    (possible .modified).ncard = 10 ∧ (possible .updated).ncard = 6 ∧
    (possible .original).ncard = 5

/-- **A review that always repairs the answer.** The recorded run has four steps and ends with
sending the answer.

* The last step is a cause on its own, almost surely given the record, for every sampler, in every
  refinement and under all three definitions.
* After a change of the source, the reply, the unit or the last step, a fresh rerun succeeds with
  probability `3 / 4`, `3 / 4`, `1 / 2` and `1`. -/
def ReviewStep : Prop :=
  let s : Fin 4 → Bool := fun _ => false
  let r : List Bool → ℝ := fun h => if reviewed h then 1 else 0
  (∀ v : Version, Sure withReview s (Fixed v reviewed {(3 : Fin 4)} true)) ∧
  rerunBlame withReview r s 0 true = 3 / 4 ∧ rerunBlame withReview r s 1 true = 3 / 4 ∧
  rerunBlame withReview r s 2 true = 1 / 2 ∧ rerunBlame withReview r s 3 true = 1

end WhichStep.Joint
