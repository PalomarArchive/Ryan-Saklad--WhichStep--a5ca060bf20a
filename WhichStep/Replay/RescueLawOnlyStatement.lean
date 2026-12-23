module

public import WhichStep.Replay.RescuePaddingStatement

/-! # Statements: samplers that read only the next-token law are no easier

Most samplers in use are one fixed function of the next-token law and the noise. They do not look at
the history, and two histories with the same law get the same answer. Is the exact range for these
samplers easier to compute than the range for all samplers? The statement here says that it is not:
with five or more later steps it encodes the same question about graphs.

* `lawValues`: the answers to a question that occur under such samplers.
* `LawRescueEncodesColourings`: the construction and the size of its tables.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open Basic.Probability (IsProbVec IsRowStochastic)
open Basic.Sampling (IsCalibratedOn MeasurableFibres)
open Basic.Sequence (TokenKernel)

universe u

/-- **The values that a question has under samplers that read only the next-token law.** Such a
sampler is one function `S` of a law and a noise. For every law its answers have this law. At every
step it gets the law of the kernel at the present history, and a new noise with the law `μ`. The
other definitions are those of `pairValues`: two runs start from the histories `h` and `h'` and draw
`m` more tokens on the same noise, and the question is the mean of `c` at the two complete runs. -/
def lawValues {V : Type u} [Fintype V] (K : TokenKernel V) (c : List V → List V → ℝ) (m : ℕ)
    (h h' : List V) : Set ℝ :=
  {r | ∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (S : (V → ℝ) → U → V),
    IsProbabilityMeasure μ ∧ (∀ p, MeasurableFibres (S p)) ∧
      IsCalibratedOn {p | IsProbVec p} μ S ∧ pairMean μ (fun g => S (K g)) c m h h' = r}

/-- **Samplers that read only the next-token law: the range encodes colourings with three colours.**
Let `k`, `n` and `e` be numbers with `0 < e`. There are `2 (15 + 4 n + e)` tokens, two different
tokens `a` and `b`, and two outcomes `g` and `g'` with the values `0` and `1`. And for every graph
`G` with `n` vertices and a list of `e` edges there is a kernel `K G`. The run starts with the token
`a`, the change puts `b` in its place, and `k + 5` more tokens follow. They have these properties.

* All probabilities of `K G` are multiples of `1 / (6 n e)`, and each row of `K G` depends on one
  edge of `G` only.
* For the outcome `g`: some sampler that reads only the next-token law makes the change save the run
  with probability zero, if and only if three colours are enough for `G`.
* For the outcome `g'`: some sampler that reads only the next-token law makes the change save all
  failed runs, if and only if three colours are enough for `G`.
* The least chance that the change saves the run is the least number of edges with two ends of the
  same colour, divided by `9 n ^ 3 e`. It is the same for these samplers and for all samplers. -/
def LawRescueEncodesColourings : Prop :=
  ∀ (k : ℕ) {n e : ℕ}, 0 < e →
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (K : (Fin e → Fin n × Fin n) → TokenKernel V) (g g' : List V → ℝ) (a b : V),
      Fintype.card V = 2 * (15 + 4 * n + e) ∧ a ≠ b ∧
      (∀ h, g h = 0 ∨ g h = 1) ∧ (∀ h, g' h = 0 ∨ g' h = 1) ∧
      (∀ G, IsRowStochastic (K G) ∧
        ∀ h c, ∃ j : ℕ, j ≤ 6 * n * e ∧ K G h c = j / (6 * n * e)) ∧
      (∀ h, ∃ i, ∀ G G' : Fin e → Fin n × Fin n, G i = G' i → K G h = K G' h) ∧
      ∀ G,
        (0 ∈ lawValues (K G) (rescues g) (k + 5) [a] [b] ↔ HasThreeColouring G) ∧
        (1 - value (K G) g' (k + 5) [a] ∈ lawValues (K G) (rescues g') (k + 5) [a] [b] ↔
          HasThreeColouring G) ∧
        IsLeast (lawValues (K G) (rescues g) (k + 5) [a] [b])
          (fewestBadEdges G / (9 * n ^ 3 * e)) ∧
        IsLeast (pairValues (K G) (rescues g) (k + 5) [a] [b])
          (fewestBadEdges G / (9 * n ^ 3 * e))

end WhichStep.Replay
