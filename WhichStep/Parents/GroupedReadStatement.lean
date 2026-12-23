module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.Distributions.Geometric
public import WhichStep.Parents.ParentDiscoveryStatement

/-! # Reading a restricted list of settings on one unit with measurement errors

The same setting may be read more than once. Each row has one answer, and an adversary can
replace the answers on any chosen set of up to `e` rows. The goal is the set of pivotal inputs
on this unit. The response table is otherwise arbitrary.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset

universe u v w

variable {I : Type u} {J : Type w} [Fintype J]

/-- One rule recovers the pivotal inputs from every corrupted list of answers, provided the unit
has at most `r` pivotal inputs. Offline computation is free. -/
def ReadCorrects (Y : Type v) [DecidableEq Y] (rows : J → I → Bool) (r e : ℕ) : Prop :=
  ∃ decode : (J → Y) → Finset I, ∀ (f : (I → Bool) → Y) (S : Finset I), #S ≤ r →
    (∀ i, i ∈ S ↔ Pivotal f i) →
    ∀ y, hammingDist y (f ∘ rows) ≤ e → decode y = S

/-- Tables with different sets of pivotal inputs disagree on more than twice the error budget
among the allowed reads. Two tables with the same pivotal inputs need never be distinguished. -/
def ReadSeparates (Y : Type v) [DecidableEq Y] (rows : J → I → Bool) (r e : ℕ) : Prop :=
  ∀ (f g : (I → Bool) → Y) (S T : Finset I), #S ≤ r → #T ≤ r →
    (∀ i, i ∈ S ↔ Pivotal f i) → (∀ i, i ∈ T ↔ Pivotal g i) → S ≠ T →
    2 * e < hammingDist (f ∘ rows) (g ∘ rows)

end WhichStep.Parents
