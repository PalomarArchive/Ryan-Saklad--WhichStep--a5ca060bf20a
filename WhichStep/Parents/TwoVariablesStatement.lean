module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import WhichStep.Basic.Sequence

/-! # Statements: inequalities between probabilities of counterfactuals, with two variables

A structural causal model with `n` variables has an order of the variables, one noise with a
probability law, and one equation for each variable. The equation computes the variable from the
noise and from the variables that come earlier in the order. All equations read the same noise.
No independence is assumed. Setting a variable replaces its equation with a constant and
leaves the other equations unchanged.

An event about such a model is a Boolean combination of statements "after these variables are set to
these values, the variable `X` has the value `x`". One event may speak about several settings. The
question is whether finitely many linear inequalities between probabilities of events have a common
model. Neither the order nor the equations nor the noise are given.

* `CounterfactualEvent`, `CounterfactualInequality`: the events and the inequalities. The
  coefficients are integers. Inequalities with rational coefficients become integral if both sides
  are multiplied by a common denominator.
* `HasCommonModel`: some model satisfies all inequalities of a list.
* `colouringDemands`: the inequalities that belong to a graph. They speak about two variables, `A`
  and `B`.
* `TwoVariablesEncodeColourings`: these inequalities have a common model if and only if the graph
  has a proper colouring with three colours.
* `TwoVariablesOrder`: which models they have if `A` comes before `B`, and if `B` comes before `A`.
-/

@[expose] public section

namespace WhichStep.Parents

open MeasureTheory
open scoped Finset
open Basic.Execution (Program)
open Basic.Sampling (MeasurableFibres)
open Basic.Sequence (Intervention clamp)

universe u v

/-! ### Events, inequalities and models -/

/-- An event about `n` variables with values in `D`: a Boolean combination of statements "after the
setting, the variable `X` has the value `x`". A setting gives some of the variables a value and
leaves the others to their equations. It may also leave all variables alone. -/
inductive CounterfactualEvent (n : ℕ) (D : Type u) : Type u
  /-- After the setting, the variable `X` has the value `x`. -/
  | after (setting : Intervention fun _ : Fin n => D) (X : Fin n) (x : D)
  /-- The event `e` does not happen. -/
  | not (e : CounterfactualEvent n D)
  /-- Both events happen. -/
  | and (e f : CounterfactualEvent n D)

/-- At least one of two events happens. -/
def CounterfactualEvent.or {n : ℕ} {D : Type u} (e f : CounterfactualEvent n D) :
    CounterfactualEvent n D :=
  .not (.and (.not e) (.not f))

/-- A linear inequality between probabilities of events. -/
structure CounterfactualInequality (n : ℕ) (D : Type u) : Type u where
  /-- The terms of the sum: a coefficient and an event. -/
  terms : List (ℤ × CounterfactualEvent n D)
  /-- The right side. -/
  bound : ℤ

/-- A structural causal model with `n` variables whose values are in `D`. There is one noise for all
variables. The variables have an order, and each variable is computed from the noise and from the
variables before it. -/
structure SharedNoiseModel (n : ℕ) (D : Type u) where
  /-- The possible values of the noise. -/
  Noise : Type v
  /-- The events of the noise. -/
  [measurableSpace : MeasurableSpace Noise]
  /-- The law of the noise. -/
  law : Measure Noise
  /-- The law is a probability law. -/
  [isProbabilityMeasure : IsProbabilityMeasure law]
  /-- The place of each variable in the order. -/
  place : Equiv.Perm (Fin n)
  /-- The equations. The equation at the place `i` reads the values at the places before `i` and the
  noise, and it gives the value of the variable at this place. -/
  equations : Program Noise fun _ : Fin n => D
  /-- For fixed earlier values, the result of an equation is a measurable function of the noise. -/
  fibres : ∀ i before, MeasurableFibres (equations.step i before)

attribute [instance] SharedNoiseModel.measurableSpace SharedNoiseModel.isProbabilityMeasure

namespace SharedNoiseModel

variable {n : ℕ} {D : Type u} (M : SharedNoiseModel.{u, v} n D)

/-- The value of the variable `X` after a setting, for the noise `ω`. The equations of the variables
that are set are replaced by their new values. The other equations and the noise stay the same. -/
def value (setting : Intervention fun _ : Fin n => D) (X : Fin n) (ω : M.Noise) : D :=
  (clamp M.equations fun i => setting (M.place.symm i)).eval ω (M.place X)

/-- The event happens for the noise `ω`. -/
def Happens (ω : M.Noise) : CounterfactualEvent n D → Prop
  | .after setting X x => M.value setting X ω = x
  | .not e => ¬ Happens ω e
  | .and e f => Happens ω e ∧ Happens ω f

/-- The probability of an event. -/
noncomputable def chance (e : CounterfactualEvent n D) : ℝ := M.law.real {ω | M.Happens ω e}

/-- The model satisfies the inequality. -/
def Satisfies (I : CounterfactualInequality n D) : Prop :=
  (I.terms.map fun t => (t.1 : ℝ) * M.chance t.2).sum ≤ I.bound

end SharedNoiseModel

/-- Some model with `n` variables satisfies all inequalities of the list. -/
def HasCommonModel {n : ℕ} {D : Type u} (L : List (CounterfactualInequality n D)) : Prop :=
  ∃ M : SharedNoiseModel.{u, 0} n D, ∀ I ∈ L, M.Satisfies I

/-! ### The demands of a graph

There are two variables: `A` is variable `0`, and `B` is variable `1`. Their values are the `n`
vertices of the graph and three colours. -/

section Graph

variable {n : ℕ}

/-- The vertex `v` as a value: the first `n` of the `n + 3` values are the vertices. -/
def vertexValue (v : Fin n) : Fin (n + 3) := v.castAdd 3

/-- The colour `c` as a value: the last three of the `n + 3` values are the colours. -/
def colourValue (n : ℕ) (c : Fin 3) : Fin (n + 3) := c.natAdd n

/-- The setting that sets `A` to the vertex `v` and leaves `B` alone. -/
def setVertex (v : Fin n) : Intervention fun _ : Fin 2 => Fin (n + 3) :=
  ![some (vertexValue v), none]

/-- The event that `B` is the colour `c` after `A` is set to the vertex `v`. -/
def hasColour (v : Fin n) (c : Fin 3) : CounterfactualEvent 2 (Fin (n + 3)) :=
  .after (setVertex v) 1 (colourValue n c)

/-- The demand of a vertex `v`: the probability that `B` is one of the three colours after `A` is
set to `v` is at least one. As an inequality with an upper bound, minus the probability is at most
minus one. -/
def vertexDemand (v : Fin n) : CounterfactualInequality 2 (Fin (n + 3)) where
  terms := [(-1, (hasColour v 0).or ((hasColour v 1).or (hasColour v 2)))]
  bound := -1

/-- The demand of an edge `v w` and a colour `c`: the probability that `B` is `c` after `A` is set
to `v` and that `B` is also `c` after `A` is set to `w` is at most zero. -/
def edgeDemand (v w : Fin n) (c : Fin 3) : CounterfactualInequality 2 (Fin (n + 3)) where
  terms := [(1, (hasColour v c).and (hasColour w c))]
  bound := 0

/-- The demands of a graph with `n` vertices and a list `E` of edges: one for each vertex, and three
for each edge. -/
def colouringDemands (E : List (Fin n × Fin n)) :
    List (CounterfactualInequality 2 (Fin (n + 3))) :=
  (List.finRange n).map vertexDemand ++
    E.flatMap fun e => (List.finRange 3).map (edgeDemand e.1 e.2)

/-- The edges of a graph. Each edge is listed once, with its smaller vertex first. -/
def edgeList (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List (Fin n × Fin n) :=
  (List.finRange n ×ˢ List.finRange n).filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2

end Graph

/-- **Two variables are enough for colourings.** Let `G` be a graph with `n` vertices and `m` edges.
The demands of `G` have a common model with the two variables `A` and `B` if and only if `G` has a
proper colouring with three colours. There are `n + 3 * m` demands. Each of them says that one event
has probability at least one or that one event has probability at most zero, so all coefficients are
`1` or `-1`. The graph may be without edges. In this case it has a proper colouring, and its demands
have a model. -/
def TwoVariablesEncodeColourings : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (HasCommonModel (colouringDemands (edgeList G)) ↔ G.Colorable 3) ∧
    (colouringDemands (edgeList G)).length = n + 3 * #G.edgeFinset ∧
    ∀ I ∈ colouringDemands (edgeList G),
      ∃ e, I = { terms := [(-1, e)], bound := -1 } ∨ I = { terms := [(1, e)], bound := 0 }

/-- **The two orders.** A model with either order of `A` and `B` satisfies the demands of `G` if and
only if for almost every noise the answers of `B` to the vertices are a proper colouring of `G` with
three colours. The answer to `v` is the value of `B` after `A` is set to `v`.

A model in which `A` comes before `B` exists if and only if `G` has a proper colouring with three
colours. A model in which `B` comes before `A` exists if and only if `G` has no edge: such a `B` has
the same value after every setting of `A`. -/
def TwoVariablesOrder : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ M : SharedNoiseModel.{0, v} 2 (Fin (n + 3)),
      (∀ I ∈ colouringDemands (edgeList G), M.Satisfies I) ↔
        ∀ᵐ ω ∂M.law, ∃ χ : G.Coloring (Fin 3),
          ∀ v, M.value (setVertex v) 1 ω = colourValue n (χ v)) ∧
    ((∃ M : SharedNoiseModel.{0, v} 2 (Fin (n + 3)), M.place 0 < M.place 1 ∧
      ∀ I ∈ colouringDemands (edgeList G), M.Satisfies I) ↔ G.Colorable 3) ∧
    ((∃ M : SharedNoiseModel.{0, v} 2 (Fin (n + 3)), M.place 1 < M.place 0 ∧
      ∀ I ∈ colouringDemands (edgeList G), M.Satisfies I) ↔ G = ⊥)

end WhichStep.Parents
