module

public import WhichStep.Basic.Testing
public import WhichStep.Joint.EarlyLabelsGuess

/-! # One linear program per depth for the feasibility of a guessed schedule -/

@[expose] public section

namespace WhichStep.Joint.EarlyLabels

open Basic.Sequence Basic.Probability
open Basic.Feasibility Basic.Testing
open EarlySlots EarlyComponents PassGrid
open scoped Classical

noncomputable section

set_option synthInstance.maxSize 512

variable {I X Y L A : Type}

/-- A cell can carry mass only when its label matches the answer's rounded fee and
identity, and its list agrees with any guessed list. -/
def accepts (code : X → L → Y) (list : Y → L) (forced : X → Option L)
    (y : Y) (x : X) : Prop := y = code x (list y) ∧ ∀ l, forced x = some l → list y = l

/-- A remaining ordinary answer has the additional cap `τ`. -/
def limit (b : X → ℝ) (forced : X → Option L) (τ : ℝ) (x : X) : ℝ :=
  if forced x = none then min (b x) τ else b x

/-- Total available mass for a set of labels. An answer supporting several labels
contributes only once. -/
def supply [Fintype X] (b : X → ℝ) (code : X → L → Y) (list : Y → L)
    (forced : X → Option L) (τ : ℝ) (S : Finset Y) : ℝ :=
  ∑ x ∈ relationImage (accepts code list forced) S, limit b forced τ x

/-- Two rows per tuple bound its probability. A row per site and label subset bounds
the probability requiring those labels. At sites assigned to other depths this row
is the trivial inequality between zeros. -/
abbrev DepthInequality (I Y A : Type) := A ⊕ A ⊕ I × Finset Y

/-- The variables are just the tuple masses. There is a single normalization equation.
Answer variables have been eliminated by the weighted Hall inequalities. -/
def depthProgram [DecidableEq Y] (t : A → ℝ) (s : ℝ) (use : I → Prop) (read : I → A → Y)
    (b : I → Finset Y → ℝ) : LinearProgram A Unit (DepthInequality I Y A) ℝ where
  eqRow _ _ := 1
  eqRhs _ := 1
  leRow j a := match j with
    | .inl x => if x = a then -1 else 0
    | .inr (.inl x) => if x = a then 1 else 0
    | .inr (.inr (i, S)) => if use i ∧ read i a ∈ S then 1 else 0
  leRhs j := match j with
    | .inl x => -t x
    | .inr (.inl x) => t x + s
    | .inr (.inr (i, S)) => if use i then b i S else 0
  cost _ := 0

variable {V : Type} [Fintype V] {T m M N Q : ℕ} {τ : ℝ}

/-- Coefficients of the program at one occupied depth for an actual schedule guess. -/
def guessProgram (K : TokenKernel V) (P : CutTree V T)
    (pen : ↥P.sites → V → (Fin M → Grid m) → Fin (N + 1))
    (g : Guess m M N Q τ P) (j : ↥P.depths) :
    let Y := Label m M N ↥P.special
    LinearProgram (↥P.sites → Y) Unit (DepthInequality ↥P.sites Y (↥P.sites → Y)) ℝ :=
  depthProgram (fun a => ((g.2.2 j a).val : ℝ) / Q) (1 / Q)
    (fun i => P.depth i = j) (fun i a => a i)
    (fun i => supply (cap K P i) (encode P.tag pen i) Prod.fst
      (prefixSchedule (P.tag i) (pen i) (cap K P i) (g.2.1 i)) τ)

/-- **Eliminating answer allocations.** A schedule guess is feasible exactly when
the separate tuple programs at the occupied depths all have solutions. The program
dimensions are independent of the number of ordinary answers. -/
def GuessPrograms : Prop :=
  ∀ {V : Type} [Fintype V] {T m M N Q : ℕ} {τ : ℝ} {K : TokenKernel V},
    IsRowStochastic K → ∀ (P : CutTree V T), Observed K P.s → 0 ≤ τ →
    ∀ (pen : ↥P.sites → V → (Fin M → Grid m) → Fin (N + 1))
      (g : Guess m M N Q τ P),
      feasible K P pen g ↔ ∀ j, (guessProgram K P pen g j).IsSolvable

end

end WhichStep.Joint.EarlyLabels
