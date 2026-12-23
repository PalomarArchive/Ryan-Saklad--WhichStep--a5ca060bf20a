module

public import Mathlib.Analysis.SumIntegralComparisons
public import WhichStep.Joint.EarlyDefaultsStatement
public import WhichStep.Joint.PassPropagateStatement
public import WhichStep.Joint.QuantilePassStatement

/-! # The histories entering the last three variable depths

Rows before the cut can be arbitrary, even after some answers have been forced.
A singleton profile therefore takes all descendants of its own history, independently
of whether a natural run can reach the history. The incoming set selects which profiles count.
-/

@[expose] public section

namespace WhichStep.Joint.EarlyProfiles

open Basic.Sequence

variable {V : Type} [Fintype V] {T : ℕ}

open Classical in
/-- Histories reachable under the supplied rows at depths strictly before the cut. -/
noncomputable def incoming (s : Fin T → V) (D : Finset (Fin T))
    (z : (i : Fin T) → StepRow V i) : (n : ℕ) → Finset (Fin n → V)
  | 0 => {Fin.elim0}
  | n + 1 => if h : n < T then
      nextStarts s D ⟨n, h⟩ (z ⟨n, h⟩) (incoming s D z n) else ∅

/-- The realized table with the specified default answers in place. -/
noncomputable def earlyRows (A : (i : Fin T) → Finset (Fin i → V))
    (d : (i : Fin T) → StepRow V i) (I : Finset (Fin T))
    (z : (i : Fin T) → StepRow V i) (i : Fin T) : StepRow V i :=
  if i ∈ I then EarlyDefaults.force (A i) (d i) (z i) else z i

open Classical in
/-- The largest quantile across the descendants of a single incoming history. -/
noncomputable def profile [Nonempty V] (K : TokenKernel V) (s : Fin T → V)
    (g : List V → Bool) (D : Finset (Fin T)) (r u : Fin T) (h : Fin r → V) (b : V) (t : ℝ) : ℝ :=
  let B := propagate K s D u.val (nextStarts s D r (fun _ => b) {h})
  if ne : B.Nonempty then
    B.sup' ne fun y => rowQuantile K s u (answerScore K s g D u) y t
  else 0

end WhichStep.Joint.EarlyProfiles
