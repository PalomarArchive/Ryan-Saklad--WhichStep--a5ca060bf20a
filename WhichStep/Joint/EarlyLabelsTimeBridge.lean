module

public import WhichStep.Joint.EarlyLabelsProgramStatement
public import WhichStep.Joint.EarlyLabelsTimeStatement

/-! # Encoding a guessed tuple test at one depth

The input records the active sites, the allowed labels at each answer and
the lower bounds on tuple masses.
-/

@[expose] public section

namespace WhichStep.Joint.EarlyLabels

open Basic.Sequence
open EarlySlots EarlyComponents PassGrid Matrix Finset
open scoped Classical

set_option synthInstance.maxSize 512

variable {V : Type} [Fintype V] {T m M N Q F R a : ℕ}

noncomputable section

/-- The answer table records the capped numerator, the need for the extra cutoff,
and the allowed labels at the fixed guess. -/
def offersAt {X L Y : Type} (num : X → ℕ) (code : X → L → Y) (list : Y → L)
    (forced : X → Option L) (x : X) : Offer Y :=
  (num x, decide (forced x = none), fun y => decide (accepts code list forced y x))

/-- Encode one depth's test. Only the sites at that depth supply constraints. -/
def depthData (K : TokenKernel V) (P : CutTree V T)
    (pen : ↥P.sites → V → (Fin M → Grid m) → Fin (N + 1))
    (g : Guess m M N Q ((a : ℝ) / R) P)
    (k : Fin T → ℕ) (num : ↥P.sites → V → ℕ) (j : ↥P.depths) :
    DepthInput ↥P.sites (Label m M N ↥P.special)
      (↥P.sites → Label m M N ↥P.special) where
  alpha := k j.val
  a := a
  R := R
  Q := Q
  active i := decide (P.depth i = j)
  offers i := Finset.univ.toList.map (offersAt (num i) (encode P.tag pen i) Prod.fst
    (prefixSchedule (P.tag i) (pen i) (cap K P i) (g.2.1 i)))
  t z := (g.2.2 j z).val

end

end WhichStep.Joint.EarlyLabels
