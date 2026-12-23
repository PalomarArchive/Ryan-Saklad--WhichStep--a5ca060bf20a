module

public import WhichStep.Replay.UnlikelyTokensStatement

/-! # Statements: finitely many plans give the range of the rescue probability

Two runs start from different histories of equal length and read the same noise. After `m` more
steps each of them fails or succeeds. How likely is it that the first run fails and the second
succeeds? The answer depends on the sampler, and all possible answers form an interval. Its two ends
are hard to compute exactly. This file states that a list of plans gives them up to a small error.
The length of this list depends on `m` and on the error only, and not on the number of tokens.

A plan of depth `0` is an outcome. A plan of depth `l + 1` is a list of `q (l + 1)` plans of depth
`l`. It stands for a history of which `l + 1` tokens are still missing: one place of the list is
drawn, all places are equally likely, and the token that comes next leads to a history that follows
the plan at this place. Two histories always draw the same place.

* `Plan`, `planCost`: the plans, and the chance that the first of two plans ends in a failure and
  the second one in a success when both draw the same places.
* `Follows`: a history can follow a plan up to `η` at every step. The next token may have every law
  below given bounds `k`. For one change these bounds are the kernel itself.
* `draws`, `planCount`: numbers of places that are large enough, and the number of plans.
* `PlansGiveTheRange`: take all plans that the two histories can follow up to `1 / M`, and possibly
  some more that they can follow up to `2 / M`. Then the least and the greatest cost of two such
  plans differ from the two ends of the range by at most `4 * m / M`.
-/

@[expose] public section

namespace WhichStep.Replay

open Set
open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel)
open scoped Finset

universe u

section Plans

variable (q : ℕ → ℕ)

/-- A plan of depth `0` says whether the run succeeds. A plan of depth `l + 1` is a list of
`q (l + 1)` plans of depth `l`. -/
def Plan : ℕ → Type
  | 0 => Bool
  | l + 1 => Fin (q (l + 1)) → Plan l

/-- One can decide whether two plans are equal. -/
instance instDecidableEqPlan : (l : ℕ) → DecidableEq (Plan q l)
  | 0 => inferInstanceAs (DecidableEq Bool)
  | l + 1 => by
    have := instDecidableEqPlan l
    exact inferInstanceAs (DecidableEq (Fin (q (l + 1)) → Plan q l))

/-- There are finitely many plans of each depth. -/
instance instFintypePlan : (l : ℕ) → Fintype (Plan q l)
  | 0 => inferInstanceAs (Fintype Bool)
  | l + 1 => by
    have := instFintypePlan l
    exact inferInstanceAs (Fintype (Fin (q (l + 1)) → Plan q l))

variable {q} in
/-- The outcome that a plan of depth `0` stands for. -/
def Plan.outcome (a : Plan q 0) : Bool := a

variable {q} in
/-- The plan at the place `j` of a plan of depth `l + 1`. -/
def Plan.place {l : ℕ} (a : Plan q (l + 1)) (j : Fin (q (l + 1))) : Plan q l := a j

/-- The number of plans of depth `l`. -/
def planCount : ℕ → ℕ
  | 0 => 2
  | l + 1 => planCount l ^ q (l + 1)

/-- Two histories follow the plans `a` and `b` and draw the same place at every step. The cost is
the chance that the first one fails and the second one succeeds. -/
noncomputable def planCost : (l : ℕ) → Plan q l → Plan q l → ℝ
  | 0, a, b => if a.outcome = false ∧ b.outcome = true then 1 else 0
  | l + 1, a, b => (∑ j, planCost l (a.place j) (b.place j)) / q (l + 1)

/-- After the history `h` the next token may have every law that gives each token `b` at most the
probability `k h b`, and `g` is the outcome of a complete history. The history `h` *can follow* the
plan `a` up to `η` if one can give some tokens `b` a plan `β b` with two properties. The history
`h ++ [b]` can follow `β b` up to `η`. And if `x` runs through the plans of depth `l`, the smaller
of two numbers has a sum of at least `1 - η`: the bound on the probability of the tokens with the
plan `x`, and the share of the places of `a` at which `x` stands. With no token left, `a` has to be
the outcome of `h`. -/
def Follows {V : Type u} [Fintype V] (k : TokenKernel V) (g : List V → ℝ) (η : ℝ) :
    (l : ℕ) → List V → Plan q l → Prop
  | 0, h, a => g h = if a.outcome then 1 else 0
  | l + 1, h, a => ∃ β : V → Option (Plan q l),
      (∀ b x, β b = some x → Follows k g η l (h ++ [b]) x) ∧
      1 - η ≤ ∑ x, min (∑ b with β b = some x, k h b) ((#{j | a.place j = x} : ℝ) / q (l + 1))

end Plans

section Numbers

/-- For `m` steps and the error `1 / M` at every step: the number of places in a plan of depth `l`,
and the number of plans of depth `l`. Depth `0` has no places, and the number `1` stands there. -/
def drawsAndPlans (m M : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 2)
  | l + 1 =>
    let places := (drawsAndPlans m M l).2 * M ^ 4 * (2 * M) ^ (2 * (m - (l + 1)))
    (places, (drawsAndPlans m M l).2 ^ places)

/-- The number of places in a plan of depth `l` that is large enough for `m` steps and the error
`1 / M` at every step. If `P` is the number of plans of depth `l`, then a plan of depth `l + 1` has
`P * M ^ 4 * (2 * M) ^ (2 * (m - (l + 1)))` places. These numbers do not depend on the agent. -/
def draws (m M l : ℕ) : ℕ := (drawsAndPlans m M l).1

end Numbers

/-- **Plans give the range up to a small error.** Two runs start from different histories of equal
length, and `m` tokens follow. Let `low` and `high` be the least and the greatest probability that
the first run fails and the second succeeds, over all samplers for the kernel `K`. Let `A` contain
all plans that the first history can follow up to `1 / M`, and only plans that it can follow up to
`2 / M`, and let `A'` be such a set for the second history. Then the least and the greatest cost of
a plan in `A` with a plan in `A'` differ from `low` and `high` by at most `4 * m / M`. The numbers
of places `draws m M` depend on `m` and `M` only. -/
def PlansGiveTheRange : Prop :=
  ∀ (m M : ℕ), 4 ≤ M →
    ∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ {g : List V → ℝ}, (∀ h, g h = 0 ∨ g h = 1) →
    ∀ {h h' : List V}, h.length = h'.length → h ≠ h' →
    ∀ A A' : Set (Plan (draws m M) m),
      {a | Follows (draws m M) K g (1 / M) m h a} ⊆ A →
      A ⊆ {a | Follows (draws m M) K g (2 / M) m h a} →
      {a | Follows (draws m M) K g (1 / M) m h' a} ⊆ A' →
      A' ⊆ {a | Follows (draws m M) K g (2 / M) m h' a} →
      ∃ low high least greatest : ℝ,
        IsLeast (pairValues K (rescues g) m h h') low ∧
        IsGreatest (pairValues K (rescues g) m h h') high ∧
        IsLeast (image2 (planCost (draws m M) m) A A') least ∧
        IsGreatest (image2 (planCost (draws m M) m) A A') greatest ∧
        |least - low| ≤ 4 * m / M ∧ |greatest - high| ≤ 4 * m / M

end WhichStep.Replay
