module

public import WhichStep.Basic.Processes
public import WhichStep.Joint.EarlyProfilesStatement

/-! # Cutting the early history tree at unfrozen choices

The component of a history is determined by the last edge at an unfrozen choice
that takes a token different from the recorded one. Histories with no such edge
belong to the root component. An arbitrary set of allowed tables lets us count
only those choice points that can actually occur.
-/

@[expose] public section

namespace WhichStep.Joint.EarlyComponents

open EarlyProfiles
open scoped Classical

/-- A history together with its step in the full tree. -/
abbrev Point (V : Type) (T : ℕ) := Basic.Processes.AuditHistory V T

/-- The root, or the component entered by one particular answer at one choice point. -/
abbrev Group (V : Type) (T : ℕ) := Option (Point V T × V)

/-- Freeze the marked histories at the indicated steps and stop before depth `n`.
The set `Z` of allowed tables need not be closed under recombining answers. -/
structure CutTree (V : Type) (T : ℕ) where
  s : Fin T → V
  D : Finset (Fin T)
  A : (i : Fin T) → Finset (Fin i → V)
  d : (i : Fin T) → StepRow V i
  I : Finset (Fin T)
  Z : Set ((i : Fin T) → StepRow V i)
  n : ℕ

namespace CutTree

variable {V : Type} {T : ℕ} (P : CutTree V T)

/-- Editable steps and forced answers offer no random choice of continuation. -/
def choice (p : Point V T) : Prop := p.1 ∉ P.D ∧ ¬(p.1 ∈ P.I ∧ p.2 ∈ P.A p.1)

/-- The last cut edge on the path to a history, or the root if there was none. -/
noncomputable def owner : (k : ℕ) → (Fin k → V) → Group V T
  | 0, _ => none
  | k + 1, x =>
    if h : k < T then
      let i : Fin T := ⟨k, h⟩
      if P.choice ⟨i, Fin.init x⟩ ∧ x (Fin.last k) ≠ P.s i then
        some (⟨i, Fin.init x⟩, x (Fin.last k))
      else owner k (Fin.init x)
    else owner k (Fin.init x)

variable [Fintype V]

/-- The histories seen after `k` steps with a fixed table and the indicated defaults. -/
noncomputable def seen (z : (i : Fin T) → StepRow V i) (k : ℕ) : Finset (Fin k → V) :=
  incoming P.s P.D (earlyRows P.A P.d P.I z) k

/-- An unfrozen choice is counted only if some allowed draw reaches it before the cut. -/
noncomputable def sites : Finset (Point V T) :=
  Finset.univ.filter fun p => p.1.val < P.n ∧ P.choice p ∧ ∃ z ∈ P.Z, p.2 ∈ P.seen z p.1

/-- The group of final histories attached to a particular cut edge or to the root. -/
noncomputable def group (g : Group V T) : Finset (Fin P.n → V) :=
  Finset.univ.filter fun x => P.owner P.n x = g ∧ ∃ z ∈ P.Z, x ∈ P.seen z P.n

/-- Each active choice supplies its own answer even if the answer gives an empty group. -/
noncomputable def active (z : (i : Fin T) → StepRow V i) : Finset (Point V T) :=
  P.sites.filter fun p => p.2 ∈ P.seen z p.1

/-- Include the root group permanently. -/
noncomputable def selected (z : (i : Fin T) → StepRow V i) : Finset (Group V T) :=
  insert none ((P.active z).image fun p => some (p, z p.1 p.2))

/-- The special answers are those whose components contain further choices. -/
noncomputable def special : Finset (Group V T) :=
  (P.sites.image fun p => P.owner p.1 p.2).erase none

end CutTree

end WhichStep.Joint.EarlyComponents
