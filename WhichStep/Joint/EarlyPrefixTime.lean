module

public import WhichStep.Joint.EarlyLabelsTimeStatement
public import WhichStep.Joint.EarlyPrefixTimeRank

/-! # Preparing offer lists for a guessed prefix

Rank each answer within its class of tags and penalty vectors. The capped rank
selects the prescribed schedule, if any, and determines the extra cutoff and
the compatible labels.
-/

@[expose] public section

namespace WhichStep.Joint.EarlyLabels.PrefixInput

open scoped Classical

set_option synthInstance.maxSize 512

abbrev Key (S L P : Type) := Option S × (L → P)
abbrev Answer (S L P : Type) := Raw (Key S L P)
abbrev Choice (S L P : Type) := L × P × Option S

variable {S L P : Type} {d : ℕ}

noncomputable section

/-- An index at or above the prefix bound selects the unused final cell. -/
def slot (d j : ℕ) : Fin (d + 1) := ⟨min j d, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- Select the prescribed schedule at a given tag, penalty vector and capped rank. -/
def forced (g : PrefixGuess S P L d) (c : Key S L P) (j : Fin (d + 1)) : Option L :=
  match c.1 with
  | some s => some (g.1 s)
  | none =>
    let a := g.2 c.2
    if h : j.val < a.1.val then some (a.2 ⟨j.val, h.trans_le (Nat.le_of_lt_succ a.1.isLt)⟩)
    else none

/-- A tag and penalty vector determine the label for each schedule. -/
def fits (g : PrefixGuess S P L d) (c : Key S L P) (j : Fin (d + 1))
    (y : Choice S L P) : Prop :=
  y = (y.1, c.2 y.1, c.1) ∧ ∀ l, forced g c j = some l → y.1 = l

/-- Build the answer's compatibility bits after scanning the answer table. -/
def makeOffer (g : PrefixGuess S P L d) (xs : List (Answer S L P)) (x : Answer S L P) :
    Offer (Choice S L P) :=
  let j := slot d (position xs x)
  (x.1, decide (forced g x.2.2 j = none), fun y => decide (fits g x.2.2 j y))

end

abbrev Site (S L P : Type) (d : ℕ) :=
  PrefixGuess S P L d × List (Answer S L P)

/-- Raw data for one depth. The four scalars, active bits and tuple cells are
unchanged. Each site supplies a guessed prefix and answer records. -/
abbrev Data (I S L P A : Type) (d : ℕ) :=
  ((ℕ × ℕ) × ℕ × ℕ) × (I → Bool) × (I → Site S L P d) × (A → ℕ)

variable {I A : Type} [Fintype I] [Fintype S] [Fintype L] [Fintype P] [Fintype A]

noncomputable section

/-- Prepare all answer lists of a depth from the fixed-size prefix tables. -/
def prepare (a : Data I S L P A d) : DepthInput I (Choice S L P) A where
  alpha := a.1.1.1
  a := a.1.1.2
  R := a.1.2.1
  Q := a.1.2.2
  active := a.2.1
  offers i :=
    let p := a.2.2.1 i
    p.2.map (makeOffer p.1 p.2)
  t := a.2.2.2

end

end WhichStep.Joint.EarlyLabels.PrefixInput
