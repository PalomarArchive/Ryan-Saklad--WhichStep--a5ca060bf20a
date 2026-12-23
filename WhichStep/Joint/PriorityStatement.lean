module

public import WhichStep.Joint.Statement
public import WhichStep.Structural.EarlierDegree

/-! # Which successful repair gets priority?

A decision is one if at least one of `n` recorded bits is one. In the main example the bits say at
which steps of a failed run a successful repair was recorded, and the decision counts the run as
fixed. Other examples are tests that reject a program, or messages that are present.

* `repairs`: the flat model. The decision reads all bits.
* `staged`: one place has priority. An added bit says that a repair at another place worked and was
  needed. The decision reads only the first place and this bit.
* `watched`: the flat model with a copy of the same bit. The decision ignores the copy.
* `checker`: of three tests, the second one can reject only if the first one has passed.
* `relay`: an added bit reports whether one of the last two messages is present.

The statements are `PriorityAudit`, `StagedExample`, `CheckerAudit`, `PassiveCopy`, `RepairGroup`,
`RelayGrade` and `Preempted`. Places are counted from zero.
-/

@[expose] public section

namespace WhichStep.Joint

open Structural

/-- **The flat audit.** A context lists the `n` recorded bits. The decision is one if at least one
bit is one. -/
def repairs (n : ℕ) : Model (Fin n → Bool) (Option (Fin n)) (fun _ => Bool) where
  rank
    | some i => i.val
    | none => n
  eqn u
    | some i => fun _ => u i
    | none => fun x => decide (∃ i : Fin n, x (some i) i.isLt = true)

/-- **The staged audit.** The place `p` has priority. The added bit is one if `p` has no successful
repair and some other place has one. The decision is one if `p` has a successful repair or the
added bit is one. -/
noncomputable def staged (n : ℕ) (p : Fin n) :
    Model (Fin n → Bool) (Option (Fin n) ⊕ Unit) (Sum.elim (fun _ => Bool) fun _ => Bool) :=
  addOne (repairs n) none
    (fun _ x => !x (some p) && decide (∃ i, i ≠ p ∧ x (some i) = true))
    (fun _ x later => x (some p) || later)

/-- **A passive copy.** The added bit is the one of the staged audit, but the decision ignores it
and reads all places as in the flat audit. -/
noncomputable def watched (n : ℕ) (p : Fin n) :
    Model (Fin n → Bool) (Option (Fin n) ⊕ Unit) (Sum.elim (fun _ => Bool) fun _ => Bool) :=
  addOne (repairs n) none
    (fun _ x => !x (some p) && decide (∃ i, i ≠ p ∧ x (some i) = true))
    (fun _ x _ => decide (∃ i, x (some i) = true))

/-- **Order inside a checker.** A bit is one if the test fails. The added bit says that the second
test rejects the program. It can do so only if the first test passes. The program is rejected if
the first test fails, if the added bit is one, or if the third test fails. -/
noncomputable def checker :
    Model (Fin 3 → Bool) (Option (Fin 3) ⊕ Unit) (Sum.elim (fun _ => Bool) fun _ => Bool) :=
  addOne (repairs 3) none (fun _ x => !x (some 0) && x (some 1))
    (fun _ x second => x (some 0) || second || x (some 2))

/-- **A relay.** The added bit is one if the second or the third message is present. The decision
is one if the first message is present or the added bit is one. -/
noncomputable def relay :
    Model (Fin 3 → Bool) (Option (Fin 3) ⊕ Unit) (Sum.elim (fun _ => Bool) fun _ => Bool) :=
  addOne (repairs 3) none (fun _ x => x (some 1) || x (some 2)) (fun _ x sent => x (some 0) || sent)

/-- **When priority changes the single causes.** Under every intervention on the recorded bits the
staged audit reaches the same decision as the flat audit. Suppose that at least one bit is one.
Then, for each of the three definitions, the set of places that are causes on their own differs
between the two audits exactly if the place with priority and at least one other place both have a
successful repair. -/
def PriorityAudit : Prop :=
  ∀ (n : ℕ) (p : Fin n), Refines (Sum.inl (α := Option (Fin n))) (staged n p) (repairs n) ∧
    ∀ (v : Version) (u : Fin n → Bool), (∃ i, u i = true) →
      ({i : Fin n | v.Cause (staged n p) u (fun k => k = .inl (some i)) (.inl none)} ≠
          {i : Fin n | v.Cause (repairs n) u (fun k => k = some i) none} ↔
        u p = true ∧ ∃ i, i ≠ p ∧ u i = true)

/-- **The example with repairs at the first and the last of three steps.** The first step has
priority. The added bit is zero.

* In the flat audit the only cause under the modified definition is the pair of the first and the
  last step, so no step is a cause on its own. Under the two older definitions the first step and
  the last step are causes on their own, and the second step is not.
* In the staged audit the only cause is the first step alone, under all three definitions. This also
  excludes every group with the added bit. -/
def StagedExample : Prop :=
  let u : Fin 3 → Bool := ![true, false, true]
  (staged 3 0).actual u (.inr ()) = false ∧
  (∀ G, Version.modified.Cause (repairs 3) u G none ↔ G = fun k => k = some 0 ∨ k = some 2) ∧
  (∀ v : Version, v ≠ .modified → ∀ i : Fin 3,
    v.Cause (repairs 3) u (fun k => k = some i) none ↔ i ≠ 1) ∧
  ∀ (v : Version) (G), v.Cause (staged 3 0) u G (.inl none) ↔ G = fun k => k = .inl (some 0)

/-- **When the order of two tests changes the single causes.** Three tests judge a program, and at
least one of them fails. The model in which the second test rejects only after the first one passes
reaches the same decisions as the flat model.

* Under the original and the updated definition the set of single causes changes exactly if the
  first two tests both fail.
* Under the modified definition it changes exactly if the first two tests fail and the third one
  passes. -/
def CheckerAudit : Prop :=
  Refines (Sum.inl (α := Option (Fin 3))) checker (repairs 3) ∧
    ∀ (v : Version) (u : Fin 3 → Bool), (∃ i, u i = true) →
      ({i : Fin 3 | v.Cause checker u (fun k => k = .inl (some i)) (.inl none)} ≠
          {i : Fin 3 | v.Cause (repairs 3) u (fun k => k = some i) none} ↔
        u 0 = true ∧ u 1 = true ∧ (v = .modified → u 2 = false))

/-- **A passive copy changes nothing.** If the decision ignores the added bit, then a group of the
recorded bits is a cause exactly if it is one in the flat audit, and the added bit belongs to no
cause. Both hold for each of the three definitions. -/
def PassiveCopy : Prop :=
  ∀ (n : ℕ) (p : Fin n) (v : Version) (u : Fin n → Bool),
    (∀ C : Option (Fin n) → Prop,
      v.Cause (watched n p) u (old C) (.inl none) ↔ v.Cause (repairs n) u C none) ∧
    ¬ v.Blames (watched n p) u (.inr ()) (.inl none)

/-- **The smallest group that is certain to include a blamed bit.** Suppose that at least one bit
is one. The following are equivalent for a group `D` of places. So the group of all ones is the
smallest one with each of these properties.

* `D` contains every place whose bit is one.
* Every refinement of the flat audit blames a member of `D`. This holds for each of the three
  definitions.
* Changes in `D` can reverse the decision while every other bit is left alone or held at its
  recorded value.
* Turning off all bits in `D` reverses the decision. -/
def RepairGroup : Prop :=
  ∀ (n : ℕ) (u : Fin n → Bool), (∃ i, u i = true) → ∀ D : Finset (Fin n),
    (∀ v : Version, (∀ (ν : Type) (W : ν → Type)
        (N : Model (Fin n → Bool) (Option (Fin n) ⊕ ν) (Sum.elim (fun _ => Bool) W)),
      Refines (Sum.inl (α := Option (Fin n))) N (repairs n) →
        ∃ i ∈ D, v.Blames N u (.inl (some i)) (.inl none)) ↔ ∀ i, u i = true → i ∈ D) ∧
    (Passes (repairs n) u (Keeps (repairs n) u none) (group D) ↔ ∀ i, u i = true → i ∈ D) ∧
    ((repairs n).solve u (fun k => k.bind fun i => if i ∈ D then some false else none) none =
        false ↔ ∀ i, u i = true → i ∈ D)

/-- **A relay raises a grade.** Three messages are present, and one of them suffices for the
decision. The grade of a message is one over the least number of variables that are changed or held
when a cause with this message shows its effect.

* In the flat model the only cause is the whole triple, and every message has grade `1 / 3`.
* The relay has the same decision under all interventions on the messages. Its causes are the
  triple and the pair of the first message and the added bit. The first message has grade `1 / 2`,
  and the other two keep `1 / 3`. -/
def RelayGrade : Prop :=
  let u : Fin 3 → Bool := fun _ => true
  Refines (Sum.inl (α := Option (Fin 3))) relay (repairs 3) ∧
  (∀ C, Version.modified.Cause (repairs 3) u C none ↔ C = fun k => k ≠ none) ∧
  (∀ i : Fin 3, degree (repairs 3) u (some i) none = 1 / 3) ∧
  (∀ C, Version.modified.Cause relay u C (.inl none) ↔
    C = old (fun k => k ≠ none) ∨ C = fun k => k = .inl (some 0) ∨ k = .inr ()) ∧
  ∀ i : Fin 3, degree relay u (.inl (some i)) (.inl none) = if i = 0 then 1 / 2 else 1 / 3

/-- **A gate preempts a later downgrade.** Both of two flags are up, and each of them suffices for
a rejection. The degree is one over one plus the least number of other variables that must be
changed first, under the updated definition.

* In the flat model both flags have degree `1 / 2`.
* In the staged model the downgrade counts only if the gate is down. It reaches the same decision
  under all interventions on the flags. The downgrade belongs to no cause, under any of the three
  definitions, and its degree is `0`. The degree of the gate rises to `1`.
* The reason: with the gate down and the added bit held at its actual value zero, the run is not
  rejected, even with the downgrade at its actual value one. -/
def Preempted : Prop :=
  let u : Fin 2 → Bool := fun _ => true
  (∀ i : Fin 2, earlierDegree .updated (repairs 2) u (some i) none = 1 / 2) ∧
  Refines (Sum.inl (α := Option (Fin 2))) (staged 2 0) (repairs 2) ∧
  (∀ v : Version, ¬ v.Blames (staged 2 0) u (.inl (some 1)) (.inl none)) ∧
  earlierDegree .updated (staged 2 0) u (.inl (some 1)) (.inl none) = 0 ∧
  earlierDegree .updated (staged 2 0) u (.inl (some 0)) (.inl none) = 1 ∧
  (staged 2 0).actual u (.inr ()) = false ∧
  ∀ d : Act (Sum.elim (fun _ : Option (Fin 2) => Bool) fun _ : Unit => Bool),
    d (.inl none) = none → d (.inl (some 0)) = some false → d (.inl (some 1)) = some true →
      d (.inr ()) = some false → (staged 2 0).solve u d (.inl none) = false

end WhichStep.Joint
