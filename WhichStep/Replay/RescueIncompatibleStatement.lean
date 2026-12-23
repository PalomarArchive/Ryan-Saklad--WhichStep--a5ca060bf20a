module

public import WhichStep.Replay.OrderedChancesStatement
public import WhichStep.Replay.UnlikelyTokensStatement

/-! # Statements: few tokens in only one of the first two later steps

A run and its replay after a change read the same noise. The change saves the run if the run fails
and the replay succeeds. The probability `R` of this depends on the sampler. If the first two steps
after the change have few possible tokens, all values of `R` can be found. These statements say
that few tokens in only one of these two steps are not enough. Then already the question whether
some sampler has `R = 0` contains a hard problem: to find a perfect matching in a list of triples,
or to colour the vertices of a graph.

Both constructions have two parts. In the first three steps after the change the run makes a claim,
and so does the replay. Some pairs of claims are incompatible. The last two steps check the pair.
They make `R = 0` possible exactly if incompatible claims never have to meet.

* `checkKernel`: the agent that makes claims with a given kernel and is then checked against a
  list of incompatible pairs. `RescueChecksPairs` says what the check does, for every such agent.
* `matchingKernel`: built from a list of triples. At most two tokens are possible in the second
  step after the change. `RescueEncodesMatching`: some sampler has `R = 0` if and only if the list
  contains a perfect matching. `MatchingKernelSize`: the number of tokens and the denominators.
* `endsKernel`: built from a graph. At most two tokens are possible in the first step after the
  change. `RescueEncodesColouring`: some sampler has `R = 0` if and only if the graph has a proper
  colouring, for instance with three colours. `EndsKernelSize`: the number of tokens and the
  denominators.

A history is a list of tokens. The step of the change draws its first token. So the histories with
two tokens are those before the second step after the change.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open scoped Finset
open Basic.Probability (IsRowStochastic bernoulliVec pushMass uniformVec)
open Basic.Sequence (TokenKernel)

universe u

/-! ### Two steps that check a pair of claims -/

section Check

/-- The tokens of an agent that makes a claim and is then checked. The claim consists of tokens
`claim v`. The check draws a number `r` from `0` to `N - 1` and then a verdict. -/
inductive CheckToken (V : Type u) (N : ℕ) : Type u
  | claim (v : V)
  | number (r : Fin N)
  | verdict (b : Bool)
  deriving DecidableEq, Fintype

variable {V : Type u} {N : ℕ}

/-- The part `v` of the claim that the token `claim v` states. All other tokens state the default
value. -/
def CheckToken.content [Inhabited V] : CheckToken V N → V
  | claim v => v
  | _ => default

/-- The success of a run: `1` if the token at position `k`, counted from `0`, is the verdict
`true`, and `0` otherwise. -/
def verdictAt [DecidableEq V] (k : ℕ) (h : List (CheckToken V N)) : ℝ :=
  if h[k]? = some (.verdict true) then 1 else 0

variable [DecidableEq V]

/-- The mark `φ` of the number `r` at the history `w`. Entry `r` of the list `pairs` is a pair of a
history of the run and a history of the replay. The histories of the run are those that begin with
`start`. In the run the mark is `0` if pair `r` contains `w`, and `1` otherwise. In the replay it is
`1` if pair `r` contains `w`, and `0` otherwise. -/
def pairMark (start : List V) (pairs : Fin N → List V × List V) (w : List V) (r : Fin N) : Bool :=
  if start <+: w then decide ((pairs r).1 ≠ w) else decide ((pairs r).2 = w)

/-- **An agent that makes a claim and is then checked.** It draws its first `L` tokens with the
kernel `K`. The list `pairs` contains `N` pairs of a history of the run and a history of the replay,
which count as incompatible. The next step draws a number `r` from `0` to `N - 1`, and all numbers
are equally likely. The step after it gives the verdict `true` with probability `(r + φ) / N`, where
`φ` is the mark of `r` at the history before the number (`pairMark`). Everywhere else the next token
is the verdict `false`. This holds for all later steps, and for the two steps of the check if the
list is empty. -/
noncomputable def checkKernel [Fintype V] [Inhabited V] (K : TokenKernel V) (start : List V)
    (L : ℕ) (pairs : Fin N → List V × List V) : TokenKernel (CheckToken V N) := fun h =>
  if h.length < L then pushMass .claim (K (h.map CheckToken.content))
  else if h.length = L ∧ 0 < N then pushMass .number (uniformVec (Fin N))
  else match h.getLast? with
    | some (.number r) => pushMass .verdict (bernoulliVec
        ((r + (pairMark start pairs (h.dropLast.map CheckToken.content) r).toNat) / N))
    | _ => Pi.single (.verdict false) 1

/-- The question whether two histories form one of the listed pairs: `1` if they do, and `0`
otherwise. -/
def meetsPair (pairs : Fin N → List V × List V) (w w' : List V) : ℝ :=
  if ∃ r, pairs r = (w, w') then 1 else 0

end Check

/-- **Two more steps check a pair of claims.** A run and its replay start from two different
histories `h` and `h'` of equal length. Both make claims for `k` steps with the kernel `K`. A list
of `N` different pairs of histories counts as incompatible. Two more steps check the claims
(`checkKernel`), and success means that the second of them gives the verdict `true`. More steps may
follow.

For a sampler for the claims let `s` be the probability that the two claims are an incompatible
pair. For a sampler for the whole agent let `r` be the probability that the run fails and the replay
succeeds. Then every value `r` has a value `s` with `s / N ^ 2 ≤ r`, and for every value `s` the
number `s / N ^ 2` is a value `r`. So `r = 0` is possible if and only if some sampler for the claims
never produces an incompatible pair. This includes the empty list, for which every run fails. -/
def RescueChecksPairs : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] [Inhabited V] {K : TokenKernel V},
    IsRowStochastic K →
    ∀ {N : ℕ} {pairs : Fin N → List V × List V}, Function.Injective pairs →
    ∀ {h h' : List V}, h.length = h'.length → h ≠ h' → ∀ {k m : ℕ}, k + 2 ≤ m →
      (∀ r ∈ pairValues (checkKernel K h (h.length + k) pairs)
          (rescues (verdictAt (h.length + k + 1))) m (h.map .claim) (h'.map .claim),
        ∃ s ∈ pairValues K (meetsPair pairs) k h h', s / N ^ 2 ≤ r) ∧
      (∀ s ∈ pairValues K (meetsPair pairs) k h h',
        s / N ^ 2 ∈ pairValues (checkKernel K h (h.length + k) pairs)
          (rescues (verdictAt (h.length + k + 1))) m (h.map .claim) (h'.map .claim)) ∧
      (0 ∈ pairValues (checkKernel K h (h.length + k) pairs)
          (rescues (verdictAt (h.length + k + 1))) m (h.map .claim) (h'.map .claim) ↔
        0 ∈ pairValues K (meetsPair pairs) k h h')

/-! ### A perfect matching in a list of triples -/

section Matching

variable {q n : ℕ}

/-- The list `τ` of triples from three sets with `q` elements each contains a **perfect
matching**: some of its triples contain every element of each of the three sets exactly once. -/
def HasPerfectMatching (τ : Fin n → Fin q × Fin q × Fin q) : Prop :=
  ∃ S : Finset (Fin n), (∀ x, ∃! i, i ∈ S ∧ (τ i).1 = x) ∧ (∀ y, ∃! i, i ∈ S ∧ (τ i).2.1 = y) ∧
    ∀ z, ∃! i, i ∈ S ∧ (τ i).2.2 = z

/-- The tokens of the claims about a matching: a blank token, two bits, the elements `x` of the
first set, the elements `y` of the second and of the third set, and the numbers `i` from `0` to
`n - 1`. -/
inductive MatchingToken (q n : ℕ)
  | blank
  | bit (b : Bool)
  | first (x : Fin q)
  | other (y : Fin q ⊕ Fin q)
  | index (i : Fin n)
  deriving DecidableEq, Fintype

instance : Inhabited (MatchingToken q n) := ⟨.blank⟩

open MatchingToken

/-- The first tokens of the agent for a list of `n` triples. The step of the change draws a fair
bit: `0` in the run and `1` in the replay.

* The run then draws an element `x` of the first set, a fair bit `c` and a number `i` below `n`.
* The replay draws an element `y` of the second or third set, a blank token and a number `j`
  below `n`.

In each case all possible tokens are equally likely. The last line of the definition gives the blank
token of the replay. It also covers the histories that do not occur. -/
noncomputable def matchingClaims (q n : ℕ) : TokenKernel (MatchingToken q n)
  | [] => pushMass bit (uniformVec Bool)
  | [bit false] => pushMass first (uniformVec (Fin q))
  | [bit true] => pushMass other (uniformVec (Fin q ⊕ Fin q))
  | [bit false, first _] => pushMass bit (uniformVec Bool)
  | [_, _, _] => pushMass index (uniformVec (Fin n))
  | _ => Pi.single blank 1

/-- The history of the run with the claim `(x, c, i)`. -/
abbrev matchingRun (a : Fin q × Bool × Fin n) : List (MatchingToken q n) :=
  [bit false, first a.1, bit a.2.1, index a.2.2]

/-- The history of the replay with the claim `(y, j)`. -/
abbrev matchingReplay (b : (Fin q ⊕ Fin q) × Fin n) : List (MatchingToken q n) :=
  [bit true, other b.1, blank, index b.2]

/-- Whether the claims `(x, c, i)` of the run and `(y, j)` of the replay are compatible. For `c = 0`
they are if `i = j`. For `c = 1` they are if the triple with the number `i - j`, taken modulo `n`,
contains `x` and `y`. -/
def matchingFits (τ : Fin n → Fin q × Fin q × Fin q) :
    Fin q × Bool × Fin n → (Fin q ⊕ Fin q) × Fin n → Bool
  | (_, false, i), (_, j) => i = j
  | (x, true, i), (.inl y, j) => (τ (i - j)).1 = x ∧ (τ (i - j)).2.1 = y
  | (x, true, i), (.inr z, j) => (τ (i - j)).1 = x ∧ (τ (i - j)).2.2 = z

/-- The incompatible pairs of a history of the run and a history of the replay. -/
def matchingClash (τ : Fin n → Fin q × Fin q × Fin q) :
    Finset (List (MatchingToken q n) × List (MatchingToken q n)) :=
  ({p | matchingFits τ p.1 p.2 = false} :
    Finset ((Fin q × Bool × Fin n) × (Fin q ⊕ Fin q) × Fin n)).image
      fun p => (matchingRun p.1, matchingReplay p.2)

/-- **The agent for a list of triples.** The run claims `(x, c, i)` and the replay claims `(y, j)`
(`matchingClaims`). Then two steps check the claims (`checkKernel`). The incompatible pairs are
numbered from `0` to `N - 1` by `number`, in any order. -/
noncomputable def matchingKernel (τ : Fin n → Fin q × Fin q × Fin q) {N : ℕ}
    (number : matchingClash τ ≃ Fin N) : TokenKernel (CheckToken (MatchingToken q n) N) :=
  checkKernel (matchingClaims q n) [bit false] 4 fun r => (number.symm r).1

end Matching

/-- **Two tokens at the second step after the change: perfect matchings.** Take a nonempty list of
`n` triples and the agent `matchingKernel` for it. After every history with two tokens at most two
next tokens are possible. Let `m ≥ 5` steps follow the change. The chances of success are ordered at
all histories with at least five tokens. Some sampler for this agent has the rescue probability `0`
if and only if the list contains a perfect matching.

The rescue probability is the probability that the run fails and the replay succeeds on the same
noise. Success means that the sixth token is the verdict `true`. -/
def RescueEncodesMatching : Prop :=
  ∀ {q n N : ℕ} (τ : Fin n → Fin q × Fin q × Fin q) (number : matchingClash τ ≃ Fin N), 0 < n →
    IsRowStochastic (matchingKernel τ number) ∧
    (∀ h, h.length = 2 → #{a | matchingKernel τ number h a ≠ 0} ≤ 2) ∧
    ∀ m, 5 ≤ m →
      OrderedChances (matchingKernel τ number) (verdictAt 5) (1 + m) univ 5 ∧
      (0 ∈ pairValues (matchingKernel τ number) (rescues (verdictAt 5)) m
          [.claim (.bit false)] [.claim (.bit true)] ↔ HasPerfectMatching τ)

/-- **The size of the agent for a list of triples.** There are `N = 4 q² n² - 2 q² n - 2 n²`
incompatible pairs and `5 + 3 q + n + N` tokens. Every probability is a fraction with one of the
denominators `2`, `q`, `2 q`, `n` and `N`. -/
def MatchingKernelSize : Prop :=
  ∀ {q n N : ℕ} (τ : Fin n → Fin q × Fin q × Fin q) (number : matchingClash τ ≃ Fin N),
    N + 2 * q ^ 2 * n + 2 * n ^ 2 = 4 * q ^ 2 * n ^ 2 ∧
    Fintype.card (CheckToken (MatchingToken q n) N) = 5 + 3 * q + n + N ∧
    ∀ h a, ∃ d ∈ ({2, q, 2 * q, n, N} : Finset ℕ), ∃ j ≤ d,
      matchingKernel τ number h a = (j : ℝ) / d

/-! ### A proper colouring of a graph -/

section Ends

variable {n q : ℕ} {E : Type u}

/-- The tokens of the claims about a colouring: a blank token, two bits, the vertices, the edges,
the edges with one of their two ends, the colours, and the ordered pairs of different colours. -/
inductive EndsToken (n q : ℕ) (E : Type u)
  | blank
  | bit (b : Bool)
  | vertex (v : Fin n)
  | edge (e : E)
  | chosen (d : E × Bool)
  | colour (x : Fin q)
  | colours (y : {y : Fin q × Fin q // y.1 ≠ y.2})
  deriving DecidableEq, Fintype

instance : Inhabited (EndsToken n q E) := ⟨.blank⟩

open EndsToken

/-- The chosen end of an edge: the first for the bit `0` and the second for the bit `1`. -/
def chosenEnd (first second : E → Fin n) (d : E × Bool) : Fin n :=
  if d.2 then second d.1 else first d.1

/-- The first tokens of the agent for a graph. The step of the change draws a fair bit: `0` in the
run and `1` in the replay.

* The run then draws a fair bit. After the bit `0` it draws a vertex and a colour for it, and after
  the bit `1` an edge and two different colours, one for each end.
* The replay draws a blank token, then an edge with one of its two ends, and then a colour.

The vertex is one of the two ends of a uniform edge, so its probability is proportional to the
number of its edges. Otherwise all possible tokens are equally likely. The last line of the
definition gives the blank token of the replay. It also covers the histories that do not occur. -/
noncomputable def endsClaims [Fintype E] [DecidableEq E] (first second : E → Fin n) :
    TokenKernel (EndsToken n q E)
  | [] => pushMass bit (uniformVec Bool)
  | [bit false] => pushMass bit (uniformVec Bool)
  | [bit false, bit false] =>
      pushMass (fun d => vertex (chosenEnd first second d)) (uniformVec (E × Bool))
  | [bit false, bit true] => pushMass edge (uniformVec E)
  | [bit true, _] => pushMass chosen (uniformVec (E × Bool))
  | [_, _, edge _] => pushMass colours (uniformVec {y : Fin q × Fin q // y.1 ≠ y.2})
  | [_, _, _] => pushMass colour (uniformVec (Fin q))
  | _ => Pi.single blank 1

/-- The history of the run with a claim. Either the vertex `v` has the colour `x`, or the ends of
the edge `e` have the colours `y`. -/
def endsRun : (Fin n × Fin q) ⊕ (E × {y : Fin q × Fin q // y.1 ≠ y.2}) → List (EndsToken n q E)
  | .inl (v, x) => [bit false, bit false, vertex v, colour x]
  | .inr (e, y) => [bit false, bit true, edge e, colours y]

/-- The history of the replay with the claim that the chosen end of an edge has the colour `x`. -/
abbrev endsReplay (b : (E × Bool) × Fin q) : List (EndsToken n q E) :=
  [bit true, blank, chosen b.1, colour b.2]

/-- Whether two claims are compatible. A claim of the run about a vertex is compatible with the
replay if the replay chose this vertex as an end and gives it the same colour. A claim of the run
about an edge is compatible with the replay if the replay chose an end of this edge and both give
it the same colour. -/
def endsFits [DecidableEq E] (first second : E → Fin n) :
    (Fin n × Fin q) ⊕ (E × {y : Fin q × Fin q // y.1 ≠ y.2}) → (E × Bool) × Fin q → Bool
  | .inl (v, x), (d, y) => v = chosenEnd first second d ∧ x = y
  | .inr (e, p), (d, y) => e = d.1 ∧ (if d.2 then p.1.2 else p.1.1) = y

/-- The incompatible pairs of a history of the run and a history of the replay. -/
def endsClash [Fintype E] [DecidableEq E] (first second : E → Fin n) :
    Finset (List (EndsToken n q E) × List (EndsToken n q E)) :=
  ({p | endsFits first second p.1 p.2 = false} : Finset
    (((Fin n × Fin q) ⊕ (E × {y : Fin q × Fin q // y.1 ≠ y.2})) × (E × Bool) × Fin q)).image
      fun p => (endsRun p.1, endsReplay p.2)

/-- **The agent for a graph.** The graph has the vertices `Fin n`, and its edges `e` have the ends
`first e` and `second e`. The run and the replay make claims about colours (`endsClaims`). Then two
steps check the claims (`checkKernel`). The incompatible pairs are numbered from `0` to `N - 1` by
`number`, in any order. -/
noncomputable def endsKernel [Fintype E] [DecidableEq E] (first second : E → Fin n) {N : ℕ}
    (number : endsClash (q := q) first second ≃ Fin N) :
    TokenKernel (CheckToken (EndsToken n q E) N) :=
  checkKernel (endsClaims first second) [bit false] 4 fun r => (number.symm r).1

end Ends

/-- **Two tokens at the first step after the change: colourings.** Take a graph with at least one
edge, a number `q ≥ 2` of colours, and the agent `endsKernel` for them. After every history with one
token at most two next tokens are possible. Let `m ≥ 5` steps follow the change. The chances of
success are ordered at all histories with at least five tokens. Some sampler for this agent has the
rescue probability `0` if and only if the graph has a proper colouring with `q` colours. For `q = 3`
this is the question whether three colours are enough.

The rescue probability is the probability that the run fails and the replay succeeds on the same
noise. Success means that the sixth token is the verdict `true`. -/
def RescueEncodesColouring : Prop :=
  ∀ {n q N : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {first second : G.edgeSet → Fin n},
    2 ≤ q → G.edgeSet.Nonempty → (∀ e, s(first e, second e) = e.1) →
    ∀ number : endsClash (q := q) first second ≃ Fin N,
      IsRowStochastic (endsKernel first second number) ∧
      (∀ h, h.length = 1 → #{a | endsKernel first second number h a ≠ 0} ≤ 2) ∧
      ∀ m, 5 ≤ m →
        OrderedChances (endsKernel first second number) (verdictAt 5) (1 + m) univ 5 ∧
        (0 ∈ pairValues (endsKernel first second number) (rescues (verdictAt 5)) m
            [.claim (.bit false)] [.claim (.bit true)] ↔ G.Colorable q)

/-- **The size of the agent for a graph.** Let the graph have `n` vertices and `k` edges, and let
there be `q ≥ 2` colours. There are `N = 2 k q² (n + k (q - 1) - 1)` incompatible pairs and
`5 + n + 3 k + q² + N` tokens. Every probability is a fraction with one of the denominators `2`,
`k`, `2 k`, `q`, `q (q - 1)` and `N`. For three colours `N = 18 k (n + 2 k - 1)`. -/
def EndsKernelSize : Prop :=
  ∀ {n q N : ℕ} {E : Type u} [Fintype E] [DecidableEq E] (first second : E → Fin n)
    (number : endsClash (q := q) first second ≃ Fin N),
    N + 2 * Fintype.card E * q ^ 2 =
      2 * Fintype.card E * q ^ 2 * (n + Fintype.card E * (q - 1)) ∧
    Fintype.card (CheckToken (EndsToken n q E) N) = 5 + n + 3 * Fintype.card E + q ^ 2 + N ∧
    ∀ h a, ∃ d ∈ ({2, Fintype.card E, 2 * Fintype.card E, q, q * (q - 1), N} : Finset ℕ),
      ∃ j ≤ d, endsKernel first second number h a = (j : ℝ) / d

end WhichStep.Replay
