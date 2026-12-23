module

public import WhichStep.Basic.Sequence

/-! # Claims about a colouring in two roles

A graph has the vertices `0, …, n - 1` and a finite nonempty set `E` of edges. Every edge has a
first and a second end. Different edges may have the same ends, so a list of edges with repetitions
is allowed. There are `c ≥ 2` colours.

An agent makes claims about a colouring in three steps. After a change its replay makes other
claims. Every edge `e` with the ends `a` and `b` has two tests. A test has a first and a second
place with one vertex each.

| test | first place | second place | the colours of the two places |
|---|---|---|---|
| `(e, false)` | `a` | `b` | must be different |
| `(e, true)` | `b` | `b` | must be equal |

| step | the run | the replay |
|---|---|---|
| 1 | a fair bit `s`, which names a place | a blank token |
| 2 | the vertex `v` at the place `s` of a uniform test | a uniform test `i` |
| 3 | a uniform colour `x` | a uniform pair `y` of colours that the test allows |

The two claims fit if `v` is the vertex at the place `s` of the test `i` and `x` is the colour that
`y` gives to this place. The run and the replay read the same noise. How often do their claims not
fit? The answer is `RoleColouringMinimum` in `LongRunsNPHardStatement.lean`: if a best colouring
leaves `b` of the `k` edges with two ends of one colour, the least chance is `b / (4 k)`.

The run never says whether its vertex has to be different from another one or equal to itself. This
is why it cannot use one colouring for the first places and an unrelated one for the second places.
-/

@[expose] public section

namespace WhichStep.Replay

open Basic.Probability (fairCoin pushMass uniformVec)
open Basic.Sequence (TokenKernel)

universe u

/-- The tokens of the claims: a blank token, a bit, a vertex, a test, a colour, and a pair of
colours. A bit is the token of the change or the name of a place. -/
inductive RoleToken (n c : ℕ) (E : Type u) : Type u
  | blank
  | bit (b : Bool)
  | vertex (v : Fin n)
  | test (i : E × Bool)
  | colour (x : Fin c)
  | colours (y : Fin c × Fin c)
  deriving DecidableEq, Fintype

variable {n c : ℕ} {E : Type u}

/-- The vertex at the place `s` of the test `i`. The first place is `false`, and the second is
`true`. The test `(e, false)` has the first end of the edge `e` at its first place and the second
end at its second place. The test `(e, true)` has the second end at both places. -/
def placeVertex (first second : E → Fin n) (i : E × Bool) (s : Bool) : Fin n :=
  if i.2 || s then second i.1 else first i.1

/-- The colour that a pair of colours gives to the place `s`. -/
def placeColour (y : Fin c × Fin c) (s : Bool) : Fin c := if s then y.2 else y.1

/-- The pairs of colours that a test allows. For `same = false` these are the ordered pairs of two
different colours, and for `same = true` they are the pairs of one colour with itself. -/
abbrev AllowedColours (c : ℕ) (same : Bool) : Type :=
  {y : Fin c × Fin c // y.1 = y.2 ↔ same = true}

open RoleToken

/-- The question whether the claims do not fit. The run claims that the vertex `v` has the colour
`x` at the place `s`. The replay claims that the places of the test `i` have the colours `y`. The
answer is `0` if the test has the vertex `v` at the place `s` and `y` gives this place the colour
`x`, and otherwise it is `1`. -/
def misfit (first second : E → Fin n) : List (RoleToken n c E) → List (RoleToken n c E) → ℝ
  | [_, bit s, vertex v, colour x], [_, _, test i, colours y] =>
      if v = placeVertex first second i s ∧ x = placeColour y s then 0 else 1
  | _, _ => 0

variable [Fintype E] [DecidableEq E]

/-- The kernel of the claims. The step of the change draws a fair bit, `false` in the run and `true`
in the replay. Three steps of claims follow.

* After the bit `false` come a fair bit `s`, the vertex at the place `s` of a uniform test, and a
  uniform colour.
* After the bit `true` come a blank token, a uniform test, and a uniform pair of colours among those
  that this test allows.

Everywhere else the next token is blank. -/
noncomputable def roleKernel (first second : E → Fin n) : TokenKernel (RoleToken n c E)
  | [] => pushMass bit fairCoin
  | [bit false] => pushMass bit fairCoin
  | [bit false, bit s] =>
      pushMass (fun i => vertex (placeVertex first second i s)) (uniformVec (E × Bool))
  | [bit true, _] => pushMass test (uniformVec (E × Bool))
  | [_, _, vertex _] => pushMass colour (uniformVec (Fin c))
  | [_, _, test i] => pushMass (fun y => colours y.1) (uniformVec (AllowedColours c i.2))
  | _ => Pi.single blank 1

end WhichStep.Replay
