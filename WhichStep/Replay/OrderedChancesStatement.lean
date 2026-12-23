module

public import WhichStep.Replay.TwoWorldsStatement

/-! # Statements: a better chance stays a better chance

How many failed runs would a change have saved? `TwoWorldsStatement` compares each run with its
replay on the same noise. A recursion over pairs of histories (`pairLow`, `pairHigh`) bounds the
answer for every sampler with the given kernel. If at most four tokens are drawn after the change,
all values between the two bounds occur, and with five tokens this can fail. This file states a
condition under which it holds for every number of later tokens.

Every history has a chance of success: the probability that an agent who goes on from there ends
with success. The condition says that this number orders the histories (`OrderedChances`). If one
history has a better chance than another one of equal length, then after one more token it still
has the better chance, in the sense that every level is reached with at least the same
probability. Examples are a counter of correct steps, a distance to a goal, and every agent whose
state has only two values.

* `RescueRangeOfOrderedChances`: all values between the two bounds occur if the histories after
  the run and the histories after the change are ordered, each for themselves, from the third later
  token on.
* `LeastRescueOfOrderedChances`: if all these histories are ordered together, the lower bound is
  the gain in the chance of success, or zero if there is no gain. A sampler that reads one uniform
  number per step attains it, and with it a change to a better chance never ruins a run.
* `TwoChangesRangeOfOrderedChances`: the same for two changes in one run.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Probability (IsRowStochastic eventMass)
open Basic.Sampling (uniformRank)
open Basic.Sequence (TokenKernel before)

universe u

section Definitions

variable {V : Type u}

/-- The histories that an agent with the kernel `K` can reach from `h`: every token after `h` has
positive probability. -/
inductive Reaches (K : TokenKernel V) (h : List V) : List V → Prop
  | start : Reaches K h h
  | next {w : List V} {b : V} : Reaches K h w → 0 < K w b → Reaches K h (w ++ [b])

variable [Fintype V]

/-- **Ordered chances.** Runs have `N` tokens, and `W` is a set of histories. Take two histories in
`W` of equal length, at least `q` and less than `N`. If the second has at least the chance of
success of the first, then for every number `z` it is at least as likely after the second as after
the first that the next token leads to a chance of at least `z`. -/
def OrderedChances (K : TokenKernel V) (g : List V → ℝ) (N : ℕ) (W : Set (List V)) (q : ℕ) :
    Prop :=
  ∀ h ∈ W, ∀ h' ∈ W, h.length = h'.length → q ≤ h.length → h.length < N →
    value K g (N - h.length) h ≤ value K g (N - h.length) h' → ∀ z : ℝ,
      eventMass (K h) {b | z ≤ value K g (N - h.length - 1) (h ++ [b])} ≤
        eventMass (K h') {b | z ≤ value K g (N - h.length - 1) (h' ++ [b])}

end Definitions

/-- **How often, any number of steps.** Two different histories of equal length are both continued
for `m` tokens. If the histories that can be reached from the first are ordered from the third
later token on, and also those that can be reached from the second, then all values between the two
ends of the recursion are the chance, under some sampler with this kernel, that the first run fails
and the second succeeds on the same noise. -/
def RescueRangeOfOrderedChances : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ {g : List V → ℝ}, (∀ h, g h = 0 ∨ g h = 1) →
    ∀ {m : ℕ} {h h' : List V}, h.length = h'.length → h ≠ h' →
    OrderedChances K g (h.length + m) {w | Reaches K h w} (h.length + 3) →
    OrderedChances K g (h.length + m) {w | Reaches K h' w} (h.length + 3) →
    ∀ r ∈ Icc (pairLow (fun g => {K g}) (fun g => {K g}) (rescues g) m h h')
        (pairHigh (fun g => {K g}) (fun g => {K g}) (rescues g) m h h'),
      ∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
        IsProbabilityMeasure μ ∧ IsSampler K (h.length + m) μ f ∧
          pairMean μ f (rescues g) m h h' = r

/-- **The least share of rescued runs.** If all histories that can be reached from `h` or from `h'`
are ordered together, then the least chance that the run from `h` fails and the run from `h'`
succeeds is the difference of the two chances of success, or zero if it is negative. One sampler
that reads one uniform number per step attains it. If `h'` has at least the chance of `h`, then
with this sampler the run from `h'` never fails where the run from `h` succeeds. -/
def LeastRescueOfOrderedChances : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ {g : List V → ℝ}, (∀ h, g h = 0 ∨ g h = 1) →
    ∀ {m : ℕ} {h h' : List V}, h.length = h'.length →
    OrderedChances K g (h.length + m) {w | Reaches K h w ∨ Reaches K h' w} h.length →
    pairLow (fun g => {K g}) (fun g => {K g}) (rescues g) m h h' =
        max 0 (value K g m h' - value K g m h) ∧
      ∃ f : List V → ℝ → V, IsSampler K (h.length + m) uniformRank f ∧
        pairMean uniformRank f (rescues g) m h h' = max 0 (value K g m h' - value K g m h) ∧
        (value K g m h ≤ value K g m h' →
          pairMean uniformRank f (fun w w' => rescues g w' w) m h h' = 0)

/-- **Two changes in one run, any number of steps.** Take a run of positive probability and two
changes of it, the first at step `t` and the second at the same or a later step. If the histories
that can be reached after the first change are ordered from the third token after step `t` on, and
also those that can be reached after the second change, then all values between the two ends of the
recursion are the chance, under some sampler with this kernel, that the replay of the first change
fails and the replay of the second succeeds. -/
def TwoChangesRangeOfOrderedChances : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ {g : List V → ℝ}, (∀ h, g h = 0 ∨ g h = 1) →
    ∀ {T : ℕ} (s : Fin T → V), (∀ r, 0 < K (before [] s r) (s r)) →
    ∀ (t t' : Fin T) (a a' : V), a ≠ s t → a' ≠ s t' → (t, a) ≠ (t', a') → t ≤ t' →
      OrderedChances K g T {w | Reaches K (before [] s t ++ [a]) w} (t.val + 3) →
      OrderedChances K g T {w | Reaches K (before [] s t' ++ [a']) w} (t.val + 3) →
    ∀ r ∈ Icc (pairLow (replayRows K s t a) (replayRows K s t' a') (rescues g) T [] [])
        (pairHigh (replayRows K s t a) (replayRows K s t' a') (rescues g) T [] []),
      ∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
        IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧
          pairBlame μ f (rescues g) s t a t' a' = r

end WhichStep.Replay
