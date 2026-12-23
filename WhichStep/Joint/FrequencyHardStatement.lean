module

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Data.Fin.Tuple.Embedding
public import WhichStep.Joint.RowLawStatement
public import WhichStep.Replay.RescueColouringStatement

/-! # The smallest probability of a pass can encode a graph

A graph has the vertices `0, …, n - 1` and a finite nonempty set `E` of edges. Every edge has a
first and a second end. The agent `hardKernel` writes four tokens, and only its steps 2, 3 and 4
can vary.

| step | after a vertex `v` | after an edge `e` |
|---|---|---|
| 2 | a uniform colour `x` | a uniform ordered pair `y` of different colours |
| 3 | a uniform triple `t` of an edge, an end and a colour | the same |
| 4 | success with probability `(r + φ) / N` | the same |

There are three colours and `N = 6 k` triples for `k` edges. The number of the triple `t` is `r`,
from `0` to `N - 1`. The mark `φ` is one if the first two tokens say that this end of this edge has
this colour (`claimed`), and zero otherwise. The recorded run writes the token `zero` at every step.
So step 1 passes exactly if the run after some vertex or after some edge succeeds.

* `FrequencyHard`: the smallest probability that step 1 passes, over all samplers with independent
  steps, is `1 / 2 - 1 / (36 k) + b / (36 k ^ 2)`. Here `b` is the least number of edges with two
  ends of one colour.
* `FrequencyColouring`: so one number separates the graphs with a proper colouring with three
  colours from all others.
* `BlameHard`: both statements hold for the probability that step 1 is blamed, over all samplers
  with independent steps and all refinements.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Replay Structural
open scoped Finset

/-! ### The agent built from a graph -/

/-- A triple `(e, i, c)` of an edge, one of its two ends and one of three colours. -/
abbrev EndColour (E : Type) : Type := E × Fin 2 × Fin 3

/-- The tokens for a graph with `n` vertices and the edges `E`: the recorded token `zero`, a vertex,
an edge, a colour, an ordered pair of different colours, a triple, or the token `success`. -/
inductive HardToken (n : ℕ) (E : Type) : Type
  | zero
  | vertex (v : Fin n)
  | edge (e : E)
  | colour (x : Fin 3)
  | colours (y : Fin 2 ↪ Fin 3)
  | triple (t : EndColour E)
  | success
  deriving DecidableEq

deriving noncomputable instance Fintype for HardToken

open HardToken

instance (n : ℕ) (E : Type) : Inhabited (HardToken n E) := ⟨zero⟩

variable {n N : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- The triples that the first two tokens of a run claim.

* A vertex `v` with the colour `x` claims `(e, i, x)` for every edge `e` whose end `i` is `v`.
* An edge `e` with the pair `y` claims `(e, 0, y 0)` for its first end and `(e, 1, y 1)` for its
  second end. -/
def claimed (first second : E → Fin n) : HardToken n E → HardToken n E → Finset (EndColour E)
  | vertex v, colour x => {t | ![first t.1, second t.1] t.2.1 = v ∧ t.2.2 = x}
  | edge e, colours y => {t | t.1 = e ∧ t.2.2 = y t.2.1}
  | _, _ => ∅

/-- The agent. The function `rank` numbers the triples from `0` to `N - 1`.

* After a vertex, one of three colours, with probability `1 / 3` each.
* After an edge, one of six ordered pairs of different colours, with probability `1 / 6` each.
* After a vertex and a colour, or an edge and a pair, one of the `N` triples, with probability
  `1 / N` each.
* After three tokens `a`, `b` and the triple `t`, the token `success` with probability
  `(rank t + φ) / N`, and otherwise `zero`. The mark `φ` is one if `a` and `b` claim `t`.
* In all other cases `zero`. -/
noncomputable def hardKernel (first second : E → Fin n) (rank : EndColour E ≃ Fin N) :
    TokenKernel (HardToken n E)
  | [vertex _] => pushMass colour (uniformVec (Fin 3))
  | [edge _] => pushMass colours (uniformVec (Fin 2 ↪ Fin 3))
  | [vertex _, colour _] => pushMass triple (uniformVec (EndColour E))
  | [edge _, colours _] => pushMass triple (uniformVec (EndColour E))
  | [a, b, triple t] =>
      pushMass (fun good => if good then success else zero) (bernoulliVec
        ((rank t + if t ∈ claimed first second a b then 1 else 0) / N))
  | _ => Pi.single zero 1

/-- A run succeeds if its fourth token is `success`. -/
def hardGrade (h : List (HardToken n E)) : Bool := decide (h[3]? = some success)

/-! ### The statements -/

/-- **Three variable steps encode a graph.** Take any graph with `n` vertices and `k ≥ 1` edges, any
numbering of the `6 k` triples, and any number `j` of further steps. The agent has `n + 7 k + 11`
tokens and `j + 4` steps.

* Its rows are probability vectors, and all their entries are multiples of `1 / (6 k)`. The first
  token, and every token after the fourth, is `zero` for certain.
* The recorded run writes `zero` at every step. It is certain, and it fails.
* Let `b` be the least number of edges with two ends of one colour, over all colourings of the
  vertices with three colours. The smallest probability that step 1 passes, over all samplers with
  independent steps, is `1 / 2 - 1 / (36 k) + b / (36 k ^ 2)`. -/
def FrequencyHard : Prop :=
  ∀ {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (first second : E → Fin n)
    (rank : EndColour E ≃ Fin (6 * Fintype.card E)) (j : ℕ),
    let k := Fintype.card E
    let K := hardKernel first second rank
    let s : Fin (j + 4) → HardToken n E := fun _ => zero
    Fintype.card (HardToken n E) = n + 7 * k + 11 ∧
    IsRowStochastic K ∧ (∀ h a, ∃ m : ℕ, K h a = m / (6 * k)) ∧
    (∀ h, h.length = 0 ∨ 4 ≤ h.length → K h zero = 1) ∧
    (∀ i, K (before [] s i) (s i) = 1) ∧ hardGrade (List.ofFn s) = false ∧
    ∃ b : ℕ, IsLeast (Set.range (badEdges (q := 3) first second)) b ∧
      IsLeast (attainable K s (Pass (T := j + 4) hardGrade {0}))
        (1 / 2 - 1 / (36 * k) + b / (36 * k ^ 2))

/-- **One number separates the graphs with a proper colouring.** Let `G` be a graph on the vertices
`0, …, n - 1` with `k ≥ 1` edges, and give every edge a first and a second end. Take the agent and
the run of `FrequencyHard`.

* Some sampler with independent steps lets step 1 pass with a probability of at most
  `1 / 2 - 1 / (36 k)` exactly if `G` has a proper colouring with three colours.
* Otherwise the probability is larger by at least `1 / (36 k ^ 2)` for every such sampler. -/
def FrequencyColouring : Prop :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj], G.edgeSet.Nonempty →
    ∀ {first second : G.edgeSet → Fin n}, (∀ e, s(first e, second e) = e.1) →
    ∀ (rank : EndColour G.edgeSet ≃ Fin (6 * Fintype.card G.edgeSet)) (j : ℕ),
    let k := #G.edgeFinset
    let chances := attainable (hardKernel first second rank) (fun _ : Fin (j + 4) => zero)
      (Pass (T := j + 4) hardGrade {0})
    ((∃ p ∈ chances, p ≤ 1 / 2 - 1 / (36 * k)) ↔ G.Colorable 3) ∧
    (¬ G.Colorable 3 → ∀ p ∈ chances, 1 / 2 - 1 / (36 * k) + 1 / (36 * k ^ 2) ≤ p)

/-- The conditional probabilities of blaming step `i` given the run, over all samplers with
independent steps and all refinements. The flag `member` counts a step that belongs to some cause.
Without it the step must be a cause on its own. -/
def stepChances {V : Type} {T : ℕ} [Inhabited V] (K : TokenKernel V) (s : Fin T → V)
    (g : List V → Bool) (i : Fin T) (v : Version) (member : Bool) : Set ℝ :=
  {p | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (f : List V → Ω → V)
    (ν : Type) (W : ν → Type)
    (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
    IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧
    Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧
    onRun μ f s (StepVerdict N i v member) = p}

/-- **The same for the probability of blame.** Take any kernel with at least two tokens, any run,
any grade and any step. For each of the three definitions, and for both ways to count, the smallest
probability that the step is blamed is the smallest probability that it passes. The first minimum is
over all samplers with independent steps and all refinements.

So for step 1 in `FrequencyHard` the smallest probability of blame is
`1 / 2 - 1 / (36 k) + b / (36 k ^ 2)`. It is at most `1 / 2 - 1 / (36 k)` exactly if some colouring
with three colours gives the two ends of every edge different colours. -/
def BlameHard : Prop :=
  (∀ {V : Type} [Inhabited V] [Nontrivial V] {T : ℕ} (K : TokenKernel V) (s : Fin T → V)
    (g : List V → Bool) (i : Fin T) (v : Version) (member : Bool) (lo : ℝ),
    IsLeast (stepChances K s g i v member) lo ↔ IsLeast (attainable K s (Pass g {i})) lo) ∧
  ∀ {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (first second : E → Fin n)
    (rank : EndColour E ≃ Fin (6 * Fintype.card E)) (j : ℕ) (v : Version) (member : Bool),
    let k := Fintype.card E
    let chances := stepChances (hardKernel first second rank) (fun _ : Fin (j + 4) => zero)
      hardGrade 0 v member
    (∃ b : ℕ, IsLeast (Set.range (badEdges (q := 3) first second)) b ∧
      IsLeast chances (1 / 2 - 1 / (36 * k) + b / (36 * k ^ 2))) ∧
    ((∃ p ∈ chances, p ≤ 1 / 2 - 1 / (36 * k)) ↔
      ∃ χ : Fin n → Fin 3, ∀ e, χ (first e) ≠ χ (second e))

end WhichStep.Joint
