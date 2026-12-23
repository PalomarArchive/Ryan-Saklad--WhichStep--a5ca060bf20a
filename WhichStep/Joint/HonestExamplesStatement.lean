module

public import WhichStep.Joint.ContingencyStatement
public import WhichStep.Joint.HonestStatement

/-! # Three limits of the results on honest graders

All examples have two steps with bits, and the record is `0 0`.

* `OrderMatters`: a refinement that is faithful only at the contexts of one implementation can put
  the second step first. Then a step passes though its mark `Can` fails.
* `OlderEscape`: under the two older definitions a step can be a cause on its own in every honest
  refinement though its mark `Can` fails.
* `SupportNotEnough`: it does not suffice to ask that the contingency sets possible tokens.
-/

@[expose] public section

namespace WhichStep.Joint.HonestExamples

open Basic.Sequence Basic.Probability
open Structural

/-- The recorded run `0 0`. -/
def zeros : Fin 2 → Bool := fun _ => false

/-- Both bits have probability one half after every history. -/
noncomputable def fair : TokenKernel Bool := fun _ _ => 1 / 2

/-- Success means that the first bit is one. -/
def first : List Bool → Bool := fun h => h.getD 0 false

/-- Success means that both bits are one. -/
def both : List Bool → Bool := fun h => h.getD 0 false && h.getD 1 false

/-- The table of an implementation that draws two bits in advance and ignores all histories. -/
def drawn (c : Bool × Bool) : List Bool → Bool
  | [] => c.1
  | _ => c.2

/-- The run of this implementation, as a model whose contexts are the two bits. -/
def implementation (g : List Bool → Bool) :
    Model (Bool × Bool) (Option (Fin 2)) (Value Bool) where
  rank := rank
  eqn c := (model 2 g).eqn (drawn c)

/-- **Why the order of the steps matters.** Both bits are fair and independent, and success means
that the first one is one. The mark `Can` fails for the second step. Yet some model with one added
bit keeps every prediction about interventions on the steps, for each value of the two bits that the
implementation draws. A free outcome is the grade of the transcript, and every free step gives a
possible token. It computes the second step before the first one, and there the second step passes
when both bits are zero. No refinement at all tables has this order. -/
def OrderMatters : Prop :=
  ¬ Can fair zeros first {1} 2 [] 1 ∧
  (∃ N : Model (Bool × Bool) (Option (Fin 2) ⊕ Unit) (Sum.elim (Value Bool) (fun _ => Bool)),
    Refines (Sum.inl (α := Option (Fin 2))) N (implementation first) ∧
    (∀ c d, let x : Fin 2 → Bool := fun i => N.solve c d (.inl (some i))
      (d (.inl none) = none → N.solve c d (.inl none) = first (List.ofFn x)) ∧
      ∀ i, d (.inl (some i)) = none → 0 < fair (before [] x i) (x i)) ∧
    N.rank (.inl (some 1)) < N.rank (.inl (some 0)) ∧
    Passes N (false, false) (Keeps N (false, false) (.inl none)) (old (group {1}))) ∧
  ∀ (ν : Type) (W : ν → Type)
    (N : Model (List Bool → Bool) (Option (Fin 2) ⊕ ν) (Sum.elim (Value Bool) W)),
    Refines (Sum.inl (α := Option (Fin 2))) N (model 2 first) →
      N.rank (.inl (some 0)) < N.rank (.inl (some 1))

/-- **The older contingencies escape the bound.** The first bit is always zero, and success means
that both bits are one. The mark `Can` fails for the second step. But in every honest refinement and
at every table compatible with the record, the second step is a cause on its own under both older
definitions. -/
def OlderEscape : Prop :=
  ∀ {K : TokenKernel Bool}, IsRowStochastic K → K [] false = 1 → 0 < K [false] false →
    ¬ Can K zeros both {1} 2 [] 1 ∧
    ∀ (ν : Type) (W : ν → Type)
      (N : Model (List Bool → Bool) (Option (Fin 2) ⊕ ν) (Sum.elim (Value Bool) W)),
      Refines (Sum.inl (α := Option (Fin 2))) N (model 2 both) → Honest K both N →
      ∀ u, Legal K zeros u → ∀ v : Version, v ≠ .modified →
        v.Cause N u (fun k => k = .inl (some 1)) (.inl none)

/-- **Possible tokens are not enough.** Both bits are fair, success means that both are one, and
the table answers zero after every history. A contingency that sets the second bit to one makes the
first bit a cause on its own under exactly the two older definitions. All tokens involved have
positive probability. The check that also looks at the table's own answer rejects it under both. -/
def SupportNotEnough : Prop :=
  (∀ h a, 0 < fair h a) ∧
  (∀ v : Version, v.Cause (model 2 both) (fun _ => false) (group {(0 : Fin 2)}) none ↔
    v ≠ .modified) ∧
  ∀ updated, ¬ FilteredCause updated (model 2 both) (fun _ => false) (group {(0 : Fin 2)}) none

end WhichStep.Joint.HonestExamples
