module

public import WhichStep.Joint.EarlyComponentsDepths
public import WhichStep.Joint.EarlyLabelsCostStatement
public import WhichStep.Joint.EarlyPrefixStatement
public import WhichStep.Joint.EarlySlotsCodes
public import WhichStep.Joint.FrequencyCertificate

/-! # Finite search over schedules and rounded tuple probabilities -/

@[expose] public section

namespace WhichStep.Joint.EarlyLabels

open Basic.Sequence Basic.Probability
open EarlySlots EarlyComponents PassGrid
open scoped Classical

noncomputable section

set_option synthInstance.maxSize 512

variable {V : Type} [Fintype V] {T m M N Q : ℕ} {τ : ℝ}

/-- One list for the root, a guess for each site, and rounded masses for every
tuple at every occupied depth. Only sites at that depth read entries from the tuple. -/
abbrev Guess (m M N Q : ℕ) (τ : ℝ) (P : CutTree V T) :=
  (Fin M → Grid m) ×
    (↥P.sites → PrefixGuess ↥P.special (Fin (N + 1)) (Fin M → Grid m) ⌊1 / τ⌋₊) ×
    (↥P.depths → (↥P.sites → Label m M N ↥P.special) → Fin (Q + 1))

/-- The cap on each answer at a site, truncated at probability one. -/
def cap (K : TokenKernel V) (P : CutTree V T) (i : ↥P.sites) (x : V) : ℝ :=
  min 1 (answerCap K P.s i.val.1 (i.val.2, x))

/-- Linear feasibility at fixed guessed entries. Nonzero cells must respect the
penalty vector and tag, and any guessed list. Other answers have total mass at most
`τ`. All conditions on support are zero constraints on forbidden cells. -/
def feasible (K : TokenKernel V) (P : CutTree V T)
    (pen : ↥P.sites → V → (Fin M → Grid m) → Fin (N + 1)) (g : Guess m M N Q τ P) : Prop :=
  ∃ (u : ↥P.depths → (↥P.sites → Label m M N ↥P.special) → ℝ)
    (p : ↥P.sites → V → ℝ) (J : ↥P.sites → V → Label m M N ↥P.special → ℝ),
    (∀ j, IsProbVec (u j)) ∧
    (∀ j a, 0 ≤ ((g.2.2 j a).val : ℝ) / Q ∧
      ((g.2.2 j a).val : ℝ) / Q ≤ u j a ∧ u j a ≤ ((g.2.2 j a).val : ℝ) / Q + 1 / Q) ∧
    (∀ i, IsCoupling (p i) (pushMass (fun a => a i) (u (P.depth i))) (J i)) ∧
    (∀ i x, p i x ≤ cap K P i x) ∧
    (∀ i x y, J i x y ≠ 0 → y = encode P.tag pen i x y.1) ∧
    ∀ i x, match prefixSchedule (P.tag i) (pen i) (cap K P i) (g.2.1 i) x with
      | none => p i x ≤ τ
      | some l => ∀ y, J i x y ≠ 0 → y.1 = l

/-- The guessed entries alone determine the score. -/
def value (P : CutTree V T) (d : Group V T → (Fin M → Grid m) → ℝ)
    (g : Guess m M N Q τ P) : ℝ :=
  ∑ z : ↥P.depths → ↥P.sites → Label m M N ↥P.special,
    tensor (fun j a => ((g.2.2 j a).val : ℝ) / Q) z *
    tupleScore P.liveTags (fun y : Label m M N ↥P.special => y.2.2) g.1 (fun y => y.1)
      (d none g.1) fee
      (fun i => z (P.depth i) i)

/-- The scores of the feasible guesses. -/
def guessScores (K : TokenKernel V) (P : CutTree V T)
    (d : Group V T → (Fin M → Grid m) → ℝ)
    (pen : ↥P.sites → V → (Fin M → Grid m) → Fin (N + 1)) (Q : ℕ) (τ : ℝ) : Set ℝ :=
  {v | ∃ g : Guess m M N Q τ P, feasible K P pen g ∧ value P d g = v}

end

end WhichStep.Joint.EarlyLabels
