module

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Data.Fin.Tuple.Embedding
public import WhichStep.Joint.ViewStatement

/-! # Samplers that see an arbitrary part of the history

The visible states of `View` need not determine the next state or the grade. Two histories in one
state share their natural answer, and nothing else.

* `ViewCan`: the possible test is still exact.
* `ViewHard`: the certain test can encode a graph. An agent with three steps passes for certain
  exactly if the graph has no proper colouring with three colours.

In the second statement step 1 writes an ordered pair `(v, w)` of vertices when it is changed. Then
step 2 sees only `v` and step 3 sees only `w`. Each of them writes one of three colours. So a table
that respects the view consists of two colourings of the vertices.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability
open scoped Finset

/-- **The possible test is exact for every view.** Let the recorded run have positive probability
and fail. For every view, every group `C` and every budget `k` the following are the same.

* Some possible table with equal answers at histories in one state lets at most `k` steps of `C`
  pass.
* This has positive conditional probability for some sampler that respects the view.
* The backward test `can` succeeds. Its natural answers are the tokens of positive probability. At
  a history that shares its state with a recorded history, only the recorded token is an answer. -/
def ViewCan : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V},
    IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
    ∀ (q : View K) {g : List V → Bool}, g (List.ofFn s) = false →
    ∀ (C : Finset (Fin T)) (k : ℕ),
      ((∃ u, Legal K s u ∧ q.respects u ∧ Within g C k u) ↔ q.can s g C T [] k) ∧
      (q.possible s (Within g C k) ↔ q.can s g C T [] k)

/-! ### A pair of vertices and two colours -/

/-- The tokens for a graph with `n` vertices: the recorded token `zero`, an ordered pair of
vertices, or one of three colours. -/
inductive ViewToken (n : ℕ) : Type
  | zero
  | pair (v w : Fin n)
  | colour (x : Fin 3)
  deriving DecidableEq, Fintype

open ViewToken

instance (n : ℕ) : Inhabited (ViewToken n) := ⟨zero⟩

variable {n : ℕ}

/-- After a pair of vertices, step 2 and step 3 each write one of three colours, with probability
`1 / 3` each. In all other cases the token is `zero` for certain. -/
noncomputable def viewKernel (n : ℕ) : TokenKernel (ViewToken n)
  | [pair _ _] => pushMass colour (uniformVec (Fin 3))
  | [pair _ _, _] => pushMass colour (uniformVec (Fin 3))
  | _ => Pi.single zero 1

/-- The representative of a visible state. After the pair `(v, w)` the state of step 2 is `v` and
the state of step 3 is `w`. All other histories are visible. -/
def visiblePart : List (ViewToken n) → List (ViewToken n)
  | [pair v _] => [pair v v]
  | [pair _ w, _] => [pair w w, zero]
  | h => h

/-- The view in which step 2 sees only the first vertex and step 3 only the second one. -/
noncomputable def oneVertexEach (n : ℕ) : View (viewKernel n) where
  rep := visiblePart
  len h := by rcases h with _ | ⟨_ | _ | _, _ | ⟨_, _ | _⟩⟩ <;> rfl
  fixed h := by rcases h with _ | ⟨_ | _ | _, _ | ⟨_, _ | _⟩⟩ <;> rfl
  law h := by rcases h with _ | ⟨_ | _ | _, _ | ⟨_, _ | _⟩⟩ <;> rfl

/-- The grade for the graph `G`. After the pair `(v, v)` a run succeeds if the two colours differ.
After a pair of neighbours it succeeds if the two colours are equal. Every other run fails. -/
def viewGrade (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List (ViewToken n) → Bool
  | [pair v w, colour x, colour y] => decide (v = w ∧ x ≠ y ∨ G.Adj v w ∧ x = y)
  | _ => false

/-- **The certain test for an arbitrary view is as hard as colouring a graph.** Let `G` be a graph
on the vertices `0, …, n - 1`. The agent `viewKernel n` has three steps and `n ^ 2 + 4` tokens.

* After every history one token is certain, or three tokens have probability `1 / 3` each.
* The recorded run `zero, zero, zero` is certain. It fails.
* In the view `oneVertexEach` step 1 fails at some possible table exactly if `G` has a proper
  colouring with three colours. These tables are the legal ones that respect the view.
* So step 1 passes for certain, for all samplers that respect the view, exactly if `G` has no
  proper colouring with three colours. -/
def ViewHard : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    let K := viewKernel n
    let s : Fin 3 → ViewToken n := fun _ => zero
    Fintype.card (ViewToken n) = n ^ 2 + 4 ∧
    (∀ h, ∃ S : Finset (ViewToken n), (#S = 1 ∨ #S = 3) ∧
      ∀ a, K h a = if a ∈ S then 1 / (#S : ℝ) else 0) ∧
    (∀ i, K (before [] s i) (s i) = 1) ∧
    viewGrade G (List.ofFn s) = false ∧
    ((∃ u, Legal K s u ∧ (oneVertexEach n).respects u ∧ ¬ Pass (T := 3) (viewGrade G) {0} u) ↔
      G.Colorable 3) ∧
    ((oneVertexEach n).sure s (Pass (T := 3) (viewGrade G) {0}) ↔ ¬ G.Colorable 3)

end WhichStep.Joint
