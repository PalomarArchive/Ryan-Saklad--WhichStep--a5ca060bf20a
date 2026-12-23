module

public import WhichStep.Joint.NessGroupStatement
public import WhichStep.Joint.RowLawStatement

/-! # Two small examples for lists of NESS causes

The run has three bits, or two bits in the last example. All recorded bits are zero.

* `NessProduct`: one list needs two rare answers, and its greatest probability is a product.
* `NessGain`: clearing one step is easier than any single list that clears it, because the list may
  change with the response table.
* `NoCommonRefinement`: each of two steps can be cleared for certain, but never both at once.

Steps are counted from zero. So the bits `A`, `B` and `C` are the steps `0`, `1` and `2`.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability Structural

variable {V : Type} {T : ℕ}

/-- The conditional probabilities of a NESS verdict `E` given the recorded run `s`. The sampler
ranges over all samplers with independent steps for the kernel `K`. The model ranges over all
refinements in which every variable has finite reasons. -/
def nessValues [Inhabited V] (K : TokenKernel V) (s : Fin T → V) (g : List V → Bool)
    (E : ∀ {ν : Type} {W : ν → Type},
      Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W) → (List V → V) → Prop) :
    Set ℝ :=
  {p | ∃ (ν : Type) (W : ν → Type)
      (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
    Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧ (∀ u, FiniteReasons N u) ∧
      p ∈ attainable K s (E N)}

/-- **Two rare answers.** The recorded bits are `0, 0, 0`, and a run succeeds if its second or its
third bit is one. The proposed list has these two steps. The chance of a zero is `2 / 3` at each
step along the record and `1 / 3` after the histories `1` and `1, 0`. The other rows are arbitrary.

* Fixing both listed bits at zero forces failure.
* Each listed step needs a zero on exactly two histories. They have probabilities `2 / 3` and
  `1 / 3`.
* At each listed step the greatest conditional probability of both zeros is `1 / 2`.
* The greatest conditional probability that these two steps are the complete list of NESS causes
  is `1 / 4`. -/
def NessProduct : Prop :=
  ∀ {K : TokenKernel Bool}, IsRowStochastic K →
    let s : Fin 3 → Bool := fun _ => false
    let g : List Bool → Bool := fun h => h.getD 1 false || h.getD 2 false
    (∀ i, K (before [] s i) false = 2 / 3) →
    K [true] false = 1 / 3 → K [true, false] false = 1 / 3 →
      FixesFailure s g {1, 2} ∧
      (∀ h, Requested s {1, 2} 1 h ↔ h = [false] ∨ h = [true]) ∧
      (∀ h, Requested s {1, 2} 2 h ↔ h = [false, false] ∨ h = [true, false]) ∧
      (∀ i ∈ ({1, 2} : Finset (Fin 3)), IsGreatest
        (attainable K s fun u => ∀ h, Requested s {1, 2} i h → u h = false) (1 / 2)) ∧
      IsGreatest (nessValues K s g fun N => NessList N {1, 2}) (1 / 4)

/-- **Changing the list with the table.** The recorded bits are `0, 0, 0`, and a run succeeds if
its second and its third bit are both one. The question is whether the first step can be cleared.
The chance of a zero is `2 / 3` on each recorded prefix and on `1, 1`, and `1 / 3` on every other
prefix.

* The complete lists `{B}`, `{C}` and `{B, C}` have greatest probabilities `1 / 2`, `1 / 2` and
  `1 / 4`. The empty list is impossible.
* In the scan the first step is skipped. The second step is kept with probability `1 / 2`. If it is
  missed, the third step is kept with probability `1 / 2`. Fixing either of them forces failure.
* The greatest probability of clearing the first step is `3 / 4`. -/
def NessGain : Prop :=
  ∀ {K : TokenKernel Bool}, IsRowStochastic K →
    let s : Fin 3 → Bool := fun _ => false
    let g : List Bool → Bool := fun h => h.getD 1 false && h.getD 2 false
    (∀ i, K (before [] s i) false = 2 / 3) → K [true, true] false = 2 / 3 →
    K [true] false = 1 / 3 → K [false, true] false = 1 / 3 → K [true, false] false = 1 / 3 →
      IsGreatest (nessValues K s g fun N => NessList N {1}) (1 / 2) ∧
      IsGreatest (nessValues K s g fun N => NessList N {2}) (1 / 2) ∧
      IsGreatest (nessValues K s g fun N => NessList N {1, 2}) (1 / 4) ∧
      ¬ RealizesNess g (∅ : Finset (Fin 3)) (PossibleOnRun K s) ∧
      (∀ b : Finset (Fin 3) → Fin 3 → ℝ, (∀ S, RowMinima K s S (b S)) →
        keepProb K s {0} b 0 ∅ = 0 ∧ keepProb K s {0} b 1 ∅ = 1 / 2 ∧
          keepProb K s {0} b 2 ∅ = 1 / 2) ∧
      FixesFailure s g {1} ∧ FixesFailure s g {2} ∧
      IsGreatest (nessValues K s g fun N => NessClear N {0}) (3 / 4)

/-- **One sampler, but no common refinement.** Two steps always give zero, whatever the history. A
run succeeds only with two ones.

* Each step can be cleared for certain. One refinement surely lists only the other step.
* No refinement clears both steps with positive probability, since the empty list is impossible. -/
def NoCommonRefinement : Prop :=
  let s : Fin 2 → Bool := fun _ => false
  let g : List Bool → Bool := fun h => h.getD 0 false && h.getD 1 false
  let K : TokenKernel Bool := fun _ b => if b then 0 else 1
  (∀ i j : Fin 2, i ≠ j → RealizesNess g {j} (Sure K s) ∧ CanClear g {i} (Sure K s)) ∧
    ¬ RealizesNess g (∅ : Finset (Fin 2)) (PossibleOnRun K s) ∧
    ¬ CanClear g (Finset.univ : Finset (Fin 2)) (PossibleOnRun K s)

end WhichStep.Joint
