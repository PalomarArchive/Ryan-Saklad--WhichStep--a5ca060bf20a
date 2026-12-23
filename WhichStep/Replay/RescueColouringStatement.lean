module

public import Mathlib.Data.Fintype.Card

/-! # Colourings in the rescue constructions

The five-step and long-run experiments count monochromatic edges with `badEdges`.
-/

@[expose] public section

namespace WhichStep.Replay

open scoped Finset

universe u

variable {n q : ℕ} {E : Type u} [Fintype E]

/-- The number of edges whose two ends have the same colour. -/
def badEdges (first second : E → Fin n) (χ : Fin n → Fin q) : ℕ :=
  #{e | χ (first e) = χ (second e)}

end WhichStep.Replay
