module

public import WhichStep.Joint.FrequencyHardStatement

/-! # Relative accuracy for the pass probability in four steps

After each vertex or edge and its answer, the agent chooses a triple with geometrically
decreasing mass. Its chance of success doubles with each rank, and doubles again if claimed.
The cost per claimed triple is constant, including at the two extreme ranks.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability
open Replay HardToken

variable {P : Type} {n N : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- The third step puts twice as much mass on each index as on its successor. -/
noncomputable def weightedVec (rank : P ≃ Fin N) (t : P) : ℝ :=
  (2 : ℝ) ^ (N - 1 - (rank t : ℕ)) / (2 ^ N - 1)

/-- Number of winning fourth-step tickets out of `2 ^ N`. -/
def weightedLevel [DecidableEq P] (rank : P ≃ Fin N) (S : Finset P) (t : P) : ℕ :=
  2 ^ ((rank t : ℕ) + if t ∈ S then 1 else 0)

/-- The graph agent with geometric probabilities at its last two variable steps. -/
noncomputable def weightedKernel (first second : E → Fin n) (rank : EndColour E ≃ Fin N) :
    TokenKernel (HardToken n E)
  | [vertex _] => pushMass colour (uniformVec (Fin 3))
  | [edge _] => pushMass colours (uniformVec (Fin 2 ↪ Fin 3))
  | [vertex _, colour _] => pushMass triple (weightedVec rank)
  | [edge _, colours _] => pushMass triple (weightedVec rank)
  | [a, b, triple t] =>
      pushMass (fun good => if good then success else zero) (bernoulliVec
        ((weightedLevel rank (claimed first second a b) t : ℝ) / 2 ^ N))
  | _ => Pi.single zero 1

/-- Among independent samplers the least probability of a pass after a first-step edit is
`(8k + b)/(2(2^(6k)-1))` where `k` counts edges and `b` is the fewest monochromatic
edges in a three-colouring. Further steps after the fourth have deterministic answers. -/
def WeightedFrequency : Prop :=
  ∀ {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (first second : E → Fin n)
    (rank : EndColour E ≃ Fin (6 * Fintype.card E)) (j : ℕ),
    let k := Fintype.card E
    let K := weightedKernel first second rank
    let s : Fin (j + 4) → HardToken n E := fun _ => zero
    IsRowStochastic K ∧ (∀ i, K (before [] s i) (s i) = 1) ∧ hardGrade (List.ofFn s) = false ∧
    ∃ b : ℕ, IsLeast (Set.range (badEdges (q := 3) first second)) b ∧
      IsLeast (attainable K s (Pass (T := j + 4) hardGrade {0}))
        ((8 * k + b : ℝ) / (2 * (2 ^ (6 * k) - 1)))

end WhichStep.Joint
