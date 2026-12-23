module

public import WhichStep.Replay.StepBlameStatement
public import WhichStep.Structural.Older

/-! # Which causal verdicts survive both missing randomness and added variables?

* `SingleStep` is the backward test for a modified cause before refinement.
* `GroupTest` tests for a passing subset up to a given size.
* `JointVerdicts` classifies both final verdicts for all three definitions.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Replay Structural

variable {T : ℕ} {V : Type}

/-- The recorded run has positive probability at each successive history. -/
def Observed (K : TokenKernel V) (s : Fin T → V) : Prop :=
  ∀ i, 0 < K (before [] s i) (s i)

/-- A natural answer has positive probability and must reproduce the recorded
answer when the history is a factual prefix. Edited tokens need not obey this. -/
def Allowed (K : TokenKernel V) (s : Fin T → V) (h : List V) (a : V) : Prop :=
  0 < K h a ∧ ∀ i, h = before [] s i → a = s i

/-- Backward pass. The arguments are remaining steps, current history and
remaining number of edits inside `C`. Holding the factual token is always free.
The last branch tests the children under natural continuation. -/
def backward (Q : List V → (V → Prop) → Prop) (s : Fin T → V)
    (g : List V → Bool) (C : Finset (Fin T)) : ℕ → List V → ℕ → Prop
  | 0, h, _ => g h = true
  | n + 1, h, k =>
    ∃ i : Fin T, h.length = i.val ∧
      (backward Q s g C n (h ++ [s i]) k ∨
       (i ∈ C ∧ 0 < k ∧ ∃ b, backward Q s g C n (h ++ [b]) (k - 1)) ∨
       Q h (fun b => backward Q s g C n (h ++ [b]) k))

/-- Universal test. Every supported answer must work in the natural branch. -/
abbrev Force (K : TokenKernel V) (s : Fin T → V) :=
  backward (fun h P => ∀ a, Allowed K s h a → P a) s

/-- Possibility test. One supported answer suffices in the natural branch. -/
abbrev Can (K : TokenKernel V) (s : Fin T → V) :=
  backward (fun h P => ∃ a, Allowed K s h a ∧ P a) s

/-- A fixed context supplies exactly one natural answer per history. -/
abbrev Play (u : List V → V) (s : Fin T → V) := backward (fun h P => P (u h)) s

/-- After changing a single token, test the remaining suffix with no further
paid edits. Holds and natural continuations remain available. -/
def Alternative (Q : List V → (V → Prop) → Prop) (s : Fin T → V)
    (g : List V → Bool) (t : Fin T) : Prop :=
  ∃ a, a ≠ s t ∧ backward Q s g {t} (T - (t.val + 1)) (before [] s t ++ [a]) 0

/-- The value type of each old variable. -/
def Value (V : Type) : Option (Fin T) → Type
  | none => Bool
  | some _ => V

/-- Step ranks precede the outcome. -/
def rank : Option (Fin T) → ℕ
  | some i => i.val
  | none => T

/-- The run as a recursive structural model. The equation of a step looks up
the context at the complete history of earlier outputs. -/
def model (T : ℕ) (g : List V → Bool) :
    Model (List V → V) (Option (Fin T)) (Value V) where
  rank := rank
  eqn u
    | none => fun x => g (List.ofFn fun i : Fin T => x (some i) i.isLt)
    | some i => fun x => u (List.ofFn fun j : Fin i.val =>
        x (some ⟨j.val, j.isLt.trans i.isLt⟩) j.isLt)

/-- The group of old step variables indexed by `C`, excluding the outcome. -/
def group (C : Finset (Fin T)) : Option (Fin T) → Prop
  | none => False
  | some i => i ∈ C

/-- Modified passing, without minimality, in the model before any refinement. -/
def Pass (g : List V → Bool) (C : Finset (Fin T)) (u : List V → V) : Prop :=
  Passes (model T g) u (Keeps (model T g) u none) (group C)

/-- Some subset of at most `k` steps in the proposed group passes. -/
def Within (g : List V → Bool) (C : Finset (Fin T)) (k : ℕ) (u : List V → V) : Prop :=
  ∃ D ⊆ C, D.card ≤ k ∧ Pass g D u

/-- Modified singleton verdict in the unrefined model of a run. -/
def SingleCause (g : List V → Bool) (i : Fin T) (u : List V → V) : Prop :=
  Version.modified.Cause (model T g) u (group {i}) none

/-- The group has verdict `b` in every refinement preserving all old intervention
predictions, with the old variables embedded as the left summand. -/
def Fixed (v : Version) (g : List V → Bool) (C : Finset (Fin T))
    (b : Bool) (u : List V → V) : Prop :=
  ∀ (ν : Type) (W : ν → Type)
    (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
    Refines (Sum.inl (α := Option (Fin T))) N (model T g) →
    (v.Cause N u (old (group C)) (.inl none) ↔ b = true)

variable [Inhabited V]

/-- Canonical table for one noise tape. Only rows shorter than `T` are read. -/
def response {Ω : Type} (f : List V → Ω → V) (w : Fin T → Ω) (h : List V) : V :=
  if lt : h.length < T then f h (w ⟨h.length, lt⟩) else default

/-- The supported tables after observing `s`. The value beyond the horizon
is a fixed convention to compare finite tables extensionally. -/
def Legal (K : TokenKernel V) (s : Fin T → V) (u : List V → V) : Prop :=
  (∀ h : List V, h.length < T → Allowed K s h (u h)) ∧
  ∀ h : List V, T ≤ h.length → u h = default

/-- Given the run `s`, the property `P` of the answers to all histories holds almost surely, for
every sampler with the kernel `K`. -/
def Sure (K : TokenKernel V) (s : Fin T → V) (P : (List V → V) → Prop) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : List V → Ω → V}, IsSampler K T μ f →
      ∀ᵐ w ∂ProbabilityTheory.cond (tapeLaw μ T) {w | rollout f [] T w = s}, P (response f w)

/-- A single step is certainly a modified cause exactly when a changed child
is forced. It is certainly absent exactly when no changed child is possible. -/
def SingleStep : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V},
  IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
  ∀ {g : List V → Bool}, g (List.ofFn s) = false → ∀ i : Fin T,
   (Sure K s (SingleCause g i) ↔
      Alternative (fun h P => ∀ a, Allowed K s h a → P a) s g i) ∧
   (Sure K s (fun u => ¬ SingleCause g i u) ↔
      ¬ Alternative (fun h P => ∃ a, Allowed K s h a ∧ P a) s g i)

/-- Exact group test at any budget, before requiring minimality. -/
def GroupTest : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V},
  IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
  ∀ {g : List V → Bool}, g (List.ofFn s) = false →
  ∀ (C : Finset (Fin T)) (k : ℕ),
    (Sure K s (Within g C k) ↔ Force K s g C T [] k) ∧
    (Sure K s (fun u => ¬ Within g C k u) ↔ ¬ Can K s g C T [] k)

/-- The exact joint verdicts. The old model has one variable per step, every
token is an admissible intervention, and each step has an alternative value.
A group is judged as the whole minimal cause, not by membership in some cause. -/
def JointVerdicts : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] [Nontrivial V] {T : ℕ} {K : TokenKernel V},
  IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
  ∀ {g : List V → Bool}, g (List.ofFn s) = false →
  ∀ {C : Finset (Fin T)}, C.Nonempty → ∀ v : Version,
    (Sure K s (Fixed v g C true) ↔ C.card = 1 ∧ Force K s g C T [] 1) ∧
    (Sure K s (Fixed v g C false) ↔ 1 < C.card ∧
      match v with
      | .modified => Force K s g C T [] (C.card - 1)
      | .updated => Force K s g C T [] C.card
      | .original => True)

end WhichStep.Joint
