module

public import WhichStep.Replay.RescueColouringStatement
public import WhichStep.Replay.UnlikelyTokensStatement

/-! # Statements: with five or more later steps the exact range encodes colourings

How often does a change save a failed run? If only the kernel is known, the answer depends on the
sampler, and `pairValues` is the set of all answers. The statement here says that already with five
later steps this set encodes a hard question about graphs: can the vertices get three colours such
that no edge has two ends of the same colour? The same holds for every larger number of later steps.

* `HasThreeColouring`, `fewestBadEdges`: the question about a graph, given as a list of its edges.
* `RescueEncodesColourings`: the construction, with the size of its tables, the least answer and the
  answer of the recursion over pairs of histories.
-/

@[expose] public section

namespace WhichStep.Replay

open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel)

section Definitions

variable {n e : ℕ}

/-- The graph has the vertices `0, …, n - 1`, and `G` lists the two ends of its `e` edges. Some
assignment of three colours to the vertices gives the two ends of every edge different colours. -/
def HasThreeColouring (G : Fin e → Fin n × Fin n) : Prop :=
  ∃ χ : Fin n → Fin 3, ∀ i, χ (G i).1 ≠ χ (G i).2

/-- The least number of edges whose two ends have the same colour, over all assignments of three
colours to the vertices. -/
noncomputable def fewestBadEdges (G : Fin e → Fin n × Fin n) : ℕ :=
  ⨅ χ : Fin n → Fin 3, badEdges (fun i => (G i).1) (fun i => (G i).2) χ

end Definitions

/-- **From five later steps on, the exact range encodes colourings with three colours.** Let `k`,
`n` and `e` be numbers with `0 < e`. There are `15 + 4 n + e` tokens, two different tokens `a` and
`b`, and two outcomes `g` and `g'` with the values `0` and `1`. And for every graph `G` with `n`
vertices and a list of `e` edges there is a kernel `K G`. The run starts with the token `a`, the
change puts `b` in its place, and `k + 5` more tokens follow. They have these properties.

* All probabilities of `K G` are multiples of `1 / (6 n e)`, and each row of `K G` depends on one
  edge of `G` only. So for fixed `k` the tables of the kernel and of the outcome have a size that is
  a polynomial in `n` and `e`.
* For the outcome `g`: some sampler with the kernel `K G` makes the change save the run with
  probability zero, if and only if three colours are enough for `G`.
* For the outcome `g'`: some sampler with the kernel `K G` makes the change save all failed runs, if
  and only if three colours are enough for `G`. Here `1 - value` is the chance that the run fails.
* The least chance that the change saves the run is the least number of edges with two ends of the
  same colour, divided by `9 n ^ 3 e`.
* The recursion over pairs of histories returns the lower bound `0`, for every graph in which each
  edge has two different ends. -/
def RescueEncodesColourings : Prop :=
  ∀ (k : ℕ) {n e : ℕ}, 0 < e →
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (K : (Fin e → Fin n × Fin n) → TokenKernel V) (g g' : List V → ℝ) (a b : V),
      Fintype.card V = 15 + 4 * n + e ∧ a ≠ b ∧
      (∀ h, g h = 0 ∨ g h = 1) ∧ (∀ h, g' h = 0 ∨ g' h = 1) ∧
      (∀ G, IsRowStochastic (K G) ∧
        ∀ h c, ∃ j : ℕ, j ≤ 6 * n * e ∧ K G h c = j / (6 * n * e)) ∧
      (∀ h, ∃ i, ∀ G G' : Fin e → Fin n × Fin n, G i = G' i → K G h = K G' h) ∧
      ∀ G,
        (0 ∈ pairValues (K G) (rescues g) (k + 5) [a] [b] ↔ HasThreeColouring G) ∧
        (1 - value (K G) g' (k + 5) [a] ∈ pairValues (K G) (rescues g') (k + 5) [a] [b] ↔
          HasThreeColouring G) ∧
        IsLeast (pairValues (K G) (rescues g) (k + 5) [a] [b])
          (fewestBadEdges G / (9 * n ^ 3 * e)) ∧
        ((∀ i, (G i).1 ≠ (G i).2) →
          pairLow (fun h => {K G h}) (fun h => {K G h}) (rescues g) (k + 5) [a] [b] = 0)

end WhichStep.Replay
