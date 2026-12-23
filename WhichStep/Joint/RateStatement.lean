module

public import WhichStep.Joint.NessRateStatement

/-! # Attainable posterior probabilities of properties of the blamed list

The list criterion describes whole events, not just the endpoints of their
probabilities. A sampler is fixed here, and only the choice of refinement
varies. The context of each refinement is a response table.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence
open Replay Structural

variable {V : Type} {T : ℕ} {ν : Type} {W : ν → Type}

/-- Count either participation in a cause or a singleton cause. -/
def StepVerdict (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W))
    (i : Fin T) (v : Version) (member : Bool) (u : List V → V) : Prop :=
  if member then v.Blames N u (.inl (some i)) (.inl none)
  else v.Cause N u (fun k => k = .inl (some i)) (.inl none)

/-- Exact attainable probability set for any of the three definitions and
either convention for crediting members of a group. For a fixed sampler
the possible probabilities are the masses of supersets of the compulsory
event. No extra randomization of the refinement is assumed. -/
def StepRates : Prop :=
  ∀ {V : Type} [Inhabited V] [Nontrivial V] {T : ℕ}
    (g : List V → Bool) (s : Fin T → V) (i : Fin T),
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {K : TokenKernel V} {f : List V → Ω → V}, IsSampler K T μ f →
  ∀ (v : Version) (member : Bool) (p : ℝ),
    (∃ (ν : Type) (W : ν → Type)
        (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
      Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧
        onRun μ f s (StepVerdict N i v member) = p) ↔
    ∃ R : (List V → V) → Prop, (∀ u, Pass g {i} u → R u) ∧ onRun μ f s R = p

/-- The set of old steps occurring in some cause. The cause may also contain
new variables. -/
noncomputable def members (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W))
    (v : Version) (u : List V → V) : Finset (Fin T) := by
  classical
  exact Finset.univ.filter fun i => v.Blames N u (.inl (some i)) (.inl none)

/-- Exact probability spectrum of any property of the entire blamed list,
possibly depending on the response table too. At each table one can choose
any list whose complement fails the modified pass test. -/
def ListRates : Prop :=
  ∀ {V : Type} [Inhabited V] [Nontrivial V] {T : ℕ}
    (g : List V → Bool) (s : Fin T → V) (Q : (List V → V) → Finset (Fin T) → Prop),
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {K : TokenKernel V} {f : List V → Ω → V}, IsSampler K T μ f →
  ∀ (v : Version) (p : ℝ),
    (∃ (ν : Type) (W : ν → Type)
        (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
      Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧
        onRun μ f s (fun u => Q u (members N v u)) = p) ↔
    ∃ R : (List V → V) → Prop, (∀ u, ∃ S : Finset (Fin T),
      ¬ Pass g Sᶜ u ∧ (Q u S ↔ R u)) ∧ onRun μ f s R = p

/-- For a nonempty group, the probability of blaming at least one of its
members ranges over the masses of events containing every table where
the group passes. Counting membership here is essential for modified HP. -/
def GroupRates : Prop :=
  ∀ {V : Type} [Inhabited V] [Nontrivial V] {T : ℕ}
    (g : List V → Bool) (s : Fin T → V) (D : Finset (Fin T)), D.Nonempty →
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {K : TokenKernel V} {f : List V → Ω → V}, IsSampler K T μ f →
  ∀ (v : Version) (p : ℝ),
    (∃ (ν : Type) (W : ν → Type)
        (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
      Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧
        onRun μ f s (fun u => ∃ i ∈ D, i ∈ members N v u) = p) ↔
    ∃ R : (List V → V) → Prop, (∀ u, Pass g D u → R u) ∧ onRun μ f s R = p

end WhichStep.Joint
