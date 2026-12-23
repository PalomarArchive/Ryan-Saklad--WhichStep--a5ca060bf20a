module

public import WhichStep.Basic.Feasibility
public import WhichStep.Basic.Testing
public import WhichStep.Replay.RevivalStatement

/-! # Statements: the cheapest mix of looks at a run whose random numbers are lost

A *trial* of step `r` shows one fresh noise of this step to the history that the run had before step
`r`. It *fits* if the answer is the token of the run. A *look* is a finite recipe of trials. After
each trial the recipe may stop or choose the step of the next trial, and for this it uses only which
of its trials have fitted. Looks of finitely many kinds are for sale. What does it cost to name a
blame within `ε`?

* `Look`, `Look.brings`: a look, and the mean number of noises of step `r` that it shows to the
  history of the run. `LookMeans` gives these means for a draw, for a call that returns `k` tokens,
  for a sweep and for a run that goes on.
* `LookMethod`, `carryOut`, `pays`: a method buys looks one by one. It sees the answers of every
  shown noise to all histories of its step. It may also pass over a noise for free.
* `OffRecord`, `offRecord`: the answers of all noises to the histories that were not recorded. In
  the lower bounds the method knows all of them before it buys anything.
* `CollectingPrice`, `CollectingDraws`: what it costs to collect `N` fitting noises at every step.
* `LooksEnough`: a method that is right for all samplers, and its price.
* `NeededForSomeAgent`, `NeededForEveryAgent`, `NeededForLawSamplers`: every method that is right
  for all samplers pays at least as much, up to a constant.
* `NeededIfUnknown`: the same for a method that does not know the agent after the change. Here the
  probabilities of the tokens may be arbitrary.
* `PricesClose`: for `δ = 0.05` and small `ε` the constant in `NeededForSomeAgent` is at most `30`
  if no later token had a probability above `1 / 2`, and at most `15` if all later tokens were rare.
  In `NeededIfUnknown` it is at most `10`.
* `RerunsOrMoves`: either plain reruns settle the blame, or some later step moves the expected
  outcome and was not certain.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory ProbabilityTheory Set
open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel before tapeLaw)
open Basic.Feasibility (leastPrice)
open Basic.Testing (AskingMethod seen asked NamesNear testingCost)
open scoped ENNReal

universe u v w z

section Definitions

/-! ### Looks -/

/-- A look is a finite recipe of trials. `done` stops. `trial r next` shows the next fresh noise of
step `r` to the history of the run. It goes on with `next true` if the noise fits, that is, if the
answer is the token of the run, and with `next false` if it does not. -/
inductive Look (T : ℕ) : Type
  | done : Look T
  | trial (r : Fin T) (next : Bool → Look T) : Look T

namespace Look

variable {T : ℕ}

/-- The mean number of noises of step `r` that a look shows to the history of the run, if a noise of
step `i` fits with probability `α i`. -/
noncomputable def brings (α : Fin T → ℝ) : Look T → Fin T → ℝ
  | done, _ => 0
  | trial i next, r =>
    (if i = r then 1 else 0) + α i * (next true).brings α r + (1 - α i) * (next false).brings α r

/-- A *draw* at step `r`: one trial. -/
def draw (r : Fin T) : Look T := trial r fun _ => done

/-- A call that returns `k` tokens for the history of the run before step `r`: `k` trials. -/
def tokens (r : Fin T) : ℕ → Look T
  | 0 => done
  | k + 1 => trial r fun _ => tokens r k

/-- One trial at every step of the list, whatever the answers are. -/
def each : List (Fin T) → Look T
  | [] => done
  | r :: l => trial r fun _ => each l

/-- A *sweep*: one trial at every step after step `t`. -/
def sweep (t : Fin T) : Look T := each ((List.finRange T).filter (t < ·))

/-- One trial at every step of the list, until a noise does not fit. -/
def whileFits : List (Fin T) → Look T
  | [] => done
  | r :: l => trial r fun fits => if fits then whileFits l else done

/-- The recorded run goes on from step `i` on fresh noises. The look ends when the run leaves the
record. -/
def goOn (i : Fin T) : Look T := whileFits ((List.finRange T).filter (i ≤ ·))

end Look

/-! ### What a look shows -/

variable {V : Type u} {U : Type v} {T : ℕ}

/-- The history of the run `s` before step `r`. -/
def recorded (s : Fin T → V) (r : Fin T) : List.Vector V r := ⟨before [] s r, by simp [before]⟩

/-- A step `r` and the answers of one of its noises to all histories that step `r` can have. -/
abbrev Table (V : Type u) (T : ℕ) : Type u := (r : Fin T) × (List.Vector V r → V)

/-- The answers of the noise `z` of step `r` under the sampler `f`. -/
def tableOf (f : List V → U → V) (r : Fin T) (z : U) : Table V T := ⟨r, fun h => f h.1 z⟩

/-- `ω r k` is the noise number `k` of step `r`. All these noises are independent. -/
noncomputable abbrev supply [MeasurableSpace U] (μ : Measure U) (T : ℕ) :
    Measure (Fin T → ℕ → U) :=
  tapeLaw (freshNoise μ) T

/-- The supply that is left if the next noise of step `r` is used up. -/
def useUp (r : Fin T) (ω : Fin T → ℕ → U) : Fin T → ℕ → U :=
  Function.update ω r fun k => ω r (k + 1)

/-- Carry out a look. Every trial takes the next noise of its step. The first part of the result is
what the method sees: the answers of every shown noise to all histories of its step. The second part
is the supply that is left. -/
def Look.read [DecidableEq V] (f : List V → U → V) (s : Fin T → V) :
    Look T → (Fin T → ℕ → U) → List (Table V T) × (Fin T → ℕ → U)
  | .done, ω => ([], ω)
  | .trial r next, ω =>
    let rest := (next (decide (f (before [] s r) (ω r 0) = s r))).read f s (useUp r ω)
    (tableOf f r (ω r 0) :: rest.1, rest.2)

/-! ### Methods that buy looks -/

/-- A method that buys looks of the kinds `w` in `ι`. It looks at everything that it has seen so
far. Then it buys a look of kind `w` (`Sum.inl (Sum.inl w)`), or it passes over the next noise of
step `r` without showing it to the history of the run (`Sum.inl (Sum.inr r)`), or it stops and names
a number `x` (`Sum.inr x`). Nothing forces it to stop. -/
abbrev LookMethod (V : Type u) (T : ℕ) (ι : Type w) := AskingMethod (ι ⊕ Fin T) (List (Table V T))

/-- What one step of a method shows and what supply it leaves. To pass over a noise shows nothing.
-/
def carryOut [DecidableEq V] {ι : Type w} (menu : ι → Look T) (f : List V → U → V) (s : Fin T → V) :
    ι ⊕ Fin T → (Fin T → ℕ → U) → List (Table V T) × (Fin T → ℕ → U)
  | .inl w, ω => (menu w).read f s ω
  | .inr r, ω => ([], useUp r ω)

/-- What the method pays, if a look of kind `w` costs `c w`. To pass over a noise is free. -/
noncomputable def pays [DecidableEq V] {ι : Type w} [Fintype ι] (menu : ι → Look T) (c : ι → ℝ)
    (f : List V → U → V) (s : Fin T → V) (M : LookMethod V T ι) (ω : Fin T → ℕ → U) : ℝ≥0∞ :=
  ∑ w, ENNReal.ofReal (c w) * asked (carryOut menu f s) M (.inl w) ω

/-- The number of tables of step `r` in the list that fit the run `s`. -/
def fitCount [DecidableEq V] (s : Fin T → V) (r : Fin T) (l : List (Table V T)) : ℕ :=
  l.countP fun τ => τ.1 = r ∧ τ.2 (recorded s τ.1) = s τ.1

/-! ### Methods that know the answers to all other histories in advance -/

/-- For every noise of every step, its answers to the histories that were not recorded. -/
abbrev OffRecord (s : Fin T → V) : Type u :=
  (r : Fin T) → ℕ → {h : List.Vector V r // h ≠ recorded s r} → V

/-- The answers of the supply `ω` to the histories that were not recorded. -/
def offRecord (f : List V → U → V) (s : Fin T → V) (ω : Fin T → ℕ → U) : OffRecord s :=
  fun r k h => f h.1.1 (ω r k)

/-- A method that knows the answers `o` to all unrecorded histories in advance has to use them in a
measurable way: after everything that it can have seen, what it does next is a measurable function
of `o`. Tokens and kinds of looks carry the σ-algebra of all sets. A method that does not use `o`
is allowed. -/
def IsMeasurableMethod {ι : Type w} {s : Fin T → V} (M : OffRecord s → LookMethod V T ι) : Prop :=
  letI : MeasurableSpace V := ⊤
  letI : MeasurableSpace ι := ⊤
  ∀ past, Measurable fun o => M o past

/-- The method `M` is *right* for the sampler `f`: with probability at least `1 - δ` it stops and
names a number within `ε` of `b`. It may toss coins `x` of law `κ`, and it knows the answers to all
unrecorded histories in advance. -/
def IsRight [DecidableEq V] [MeasurableSpace U] {ι : Type w} {C : Type z} [MeasurableSpace C]
    (menu : ι → Look T) (f : List V → U → V) (s : Fin T → V) (μ : Measure U) (κ : Measure C)
    (M : C → OffRecord s → LookMethod V T ι) (b ε δ : ℝ) : Prop :=
  1 - δ ≤ ∫ x, (supply μ T).real
    {ω | NamesNear (carryOut menu f s) (M x (offRecord f s ω)) b ε ω} ∂κ

/-- What such a method pays on average. -/
noncomputable def meanPrice [DecidableEq V] [MeasurableSpace U] {ι : Type w} [Fintype ι]
    {C : Type z} [MeasurableSpace C] (menu : ι → Look T) (c : ι → ℝ) (f : List V → U → V)
    (s : Fin T → V) (μ : Measure U) (κ : Measure C) (M : C → OffRecord s → LookMethod V T ι) :
    ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ ω, pays menu c f s (M x (offRecord f s ω)) ω ∂supply μ T ∂κ

/-! ### How far a step moves the expected outcome -/

variable [Fintype V]

/-- How far step `r` moves the expected outcome, on average over plain reruns after the change of
step `t` to `a`. If `h` is the history before step `r` and `b` its token, this is the mean of
`|V (h ++ [b]) - V h|`, where `V h` is the expected outcome after `h`. -/
noncomputable def meanMove (K : TokenKernel V) (g : List V → ℝ) (s : Fin T → V) (t : Fin T) (a : V)
    (r : Fin T) : ℝ :=
  value K (fun h => ∑ b, K h b * |value K g (T - (r + 1)) (h ++ [b]) - value K g (T - r) h|)
    (r - (t + 1)) (before [] s t ++ [a])

/-- The number of noises that step `r` needs in `NeededForEveryAgent`: `μ ^ 2 * (1 - α) / α` for a
step after `t` that moves the expected outcome by `μ` and gave the run its token with probability
`α`. The steps up to `t` need nothing. -/
noncomputable def moveNeed (K : TokenKernel V) (g : List V → ℝ) (s : Fin T → V) (t : Fin T) (a : V)
    (r : Fin T) : ℝ :=
  if t < r then meanMove K g s t a r ^ 2 * (1 - taken K s r) / taken K s r else 0

end Definitions

/-- **The means of the usual looks.** A draw shows one noise of its step. A call that returns `k`
tokens shows `k`. A sweep after step `t` shows one noise at every later step. If the run goes on
from step `i`, it reaches a step `r ≥ i` with probability `α i * ⋯ * α (r - 1)`, and only then a
noise of step `r` is shown to the history of the run. -/
def LookMeans : Prop :=
  ∀ {T : ℕ} (α : Fin T → ℝ) (i r : Fin T),
    (Look.draw i).brings α r = (if r = i then 1 else 0) ∧
    (∀ k : ℕ, (Look.tokens i k).brings α r = if r = i then (k : ℝ) else 0) ∧
    (Look.sweep i).brings α r = (if i < r then 1 else 0) ∧
    (Look.goOn i).brings α r = if i ≤ r then ∏ j ∈ Finset.Ico i r, α j else 0

/-! ### Copies of the lost noises -/

/-- **The price of `N` copies.** For a copy one has to find a fitting noise at every step in `S`.
For the blame of step `t` these are the later steps. Suppose that a method almost surely sees `N`
fitting noises at every step in `S`. Then it pays on average at least `N` times the least price of a
mix of looks that shows `1 / α r` noises of every step `r` in `S` to the history of the run on
average. Here `α r` is the probability that step `r` gave to its token. The method may choose each
look by what it has seen, toss coins `x` and pass over noises. But it takes the noises as they come:
it sees the answers of a noise only when it shows it to the history of the run. -/
def CollectingPrice : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V} {T : ℕ} {s : Fin T → V},
    (∀ r, 0 < K (before [] s r) (s r)) →
    ∀ {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
      {f : List V → U → V}, IsSampler K T μ f →
    ∀ {ι : Type w} [Fintype ι] {menu : ι → Look T} {c : ι → ℝ}, (∀ w, 0 < c w) →
    ∀ (S : Finset (Fin T)) (N : ℕ) {C : Type z} [MeasurableSpace C] {κ : Measure C}
      [IsProbabilityMeasure κ] {M : C → LookMethod V T ι},
      (∀ᵐ x ∂κ, ∀ᵐ ω ∂supply μ T, ∃ n, ∀ r ∈ S,
        N ≤ fitCount s r ((seen (carryOut menu f s) (M x) [] ω n).flatMap Prod.snd)) →
      N * leastPrice c (fun w => (menu w).brings fun r => taken K s r)
          (fun r => if r ∈ S then 1 / taken K s r else 0) ≤
        ∫⁻ x, ∫⁻ ω, pays menu c f s (M x) ω ∂supply μ T ∂κ

/-- **No way to collect a copy needs fewer draws.** Suppose that a method that takes single draws
almost surely finds a fitting noise at every step in `S`, in any order. Then it takes on average at
least the sum of the `1 / α r` over the steps in `S`. `MeanDraws` says that this number is enough.
-/
def CollectingDraws : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V} {T : ℕ} {s : Fin T → V},
    (∀ r, 0 < K (before [] s r) (s r)) →
    ∀ {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
      {f : List V → U → V}, IsSampler K T μ f →
    ∀ (S : Finset (Fin T)) {M : LookMethod V T (Fin T)},
      (∀ᵐ ω ∂supply μ T, ∃ n, ∀ r ∈ S,
        1 ≤ fitCount s r ((seen (carryOut Look.draw f s) M [] ω n).flatMap Prod.snd)) →
      ENNReal.ofReal (∑ r ∈ S, 1 / taken K s r) ≤
        ∫⁻ ω, ∑ r, asked (carryOut Look.draw f s) M (.inl r) ω ∂supply μ T

/-! ### The price of one blame -/

/-- **Enough.** Let a draw be for sale at every step after `t`, and let `α` be the probabilities of
the tokens of the run. There is a constant `B` such that for every `N ≥ 1`, every outcome in
`[0, 1]`, every run `s` and every token `a` there is a method with the following properties.

* It is right for all samplers of all agents that can produce the run: if
  `N ≥ log (2 / δ) / (2 ε ^ 2)`, it names the blame within `ε` with probability at least `1 - δ`.
* If the tokens of the run had the probabilities `α`, it pays on average at most `N` times the least
  price of a mix that shows `1 / α r` noises of every later step `r` to the history of the run on
  average, plus `B * √N`.

The method collects `N` fitting noises at every later step and takes the mean outcome of one replay
on each of the `N` copies. It does not know anything in advance. -/
def LooksEnough : Prop :=
  ∀ {ι : Type w} [Fintype ι] {T : ℕ} {menu : ι → Look T} {c : ι → ℝ}, (∀ w, 0 < c w) →
    ∀ {t : Fin T}, (∀ r, t < r → ∃ w, menu w = Look.draw r) →
    ∀ {α : Fin T → ℝ}, (∀ r, α r ∈ Ioc (0 : ℝ) 1) →
    ∃ B : ℝ, ∀ N : ℕ, 0 < N →
      ∀ {V : Type u} [Fintype V] [DecidableEq V] {g : List V → ℝ}, (∀ h, g h ∈ Icc (0 : ℝ) 1) →
      ∀ (s : Fin T → V) (a : V), ∃ M : LookMethod V T ι,
        ∀ {K : TokenKernel V}, (∀ r, 0 < K (before [] s r) (s r)) →
        ∀ {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
          {f : List V → U → V}, IsSampler K T μ f →
          (∀ {ε δ : ℝ}, 0 < ε → δ ∈ Ioo (0 : ℝ) 1 → Real.log (2 / δ) / (2 * ε ^ 2) ≤ N →
            1 - δ ≤ (supply μ T).real
              {ω | NamesNear (carryOut menu f s) M (blame μ f g s t a) ε ω}) ∧
          ((∀ r, K (before [] s r) (s r) = α r) →
            ∫⁻ ω, pays menu c f s M ω ∂supply μ T ≤
              N * leastPrice c (fun w => (menu w).brings α)
                  (fun r => if t < r then 1 / α r else 0) +
                ENNReal.ofReal (B * √N))

/-- **Needed for some agent.** Take any menu of looks with positive prices and any numbers `α r`
strictly between `0` and `1`. Let `Λ` be the least price of a mix that shows `(1 - α r) / α r`
noises of every step `r` after the first one to the history of the run on average, and let it be
finite. There are an agent with two tokens, a failed run in which step `r` gave its token the
probability `α r`, a change of the first step to `a` and one sampler `f₀` of this agent with the
following property. Let `ε ≤ 1 / 24` and `24 * ε ≤ (1 - α r) / α r` for every step after the first
one. Then every method that is right for all samplers of this agent pays under `f₀` on average at
least `(1 - 2 δ) log ((1 - δ) / δ) * Λ / (21 * ε ^ 2)`.

The method may be made for this agent. It may toss coins, it may choose each look by what it has
seen, it knows the answers of all noises to all unrecorded histories before it buys anything, and it
may pass over noises. The blame of `f₀` is the success rate of plain reruns. -/
def NeededForSomeAgent : Prop :=
  ∀ {m : ℕ} {α : Fin (m + 1) → ℝ}, (∀ r, α r ∈ Ioo (0 : ℝ) 1) →
    ∀ {ι : Type w} [Fintype ι] {menu : ι → Look (m + 1)} {c : ι → ℝ}, (∀ w, 0 < c w) →
    leastPrice c (fun w => (menu w).brings α) (fun r => if 0 < r then (1 - α r) / α r else 0) ≠ ∞ →
    ∃ (K : TokenKernel Bool) (g : List Bool → ℝ) (s : Fin (m + 1) → Bool) (a : Bool) (U₀ : Type)
      (_ : MeasurableSpace U₀) (μ₀ : Measure U₀) (f₀ : List Bool → U₀ → Bool),
      IsRowStochastic K ∧ (∀ r, K (before [] s r) (s r) = α r) ∧ (∀ h, g h = 0 ∨ g h = 1) ∧
      g (List.ofFn s) = 0 ∧ a ≠ s 0 ∧ IsProbabilityMeasure μ₀ ∧ IsSampler K (m + 1) μ₀ f₀ ∧
      blame μ₀ f₀ g s 0 a = rerunBlame K g s 0 a ∧
      ∀ {ε δ : ℝ}, 0 < ε → ε ≤ 1 / 24 → (∀ r, 0 < r → 24 * ε ≤ (1 - α r) / α r) →
        δ ∈ Ioo (0 : ℝ) (1 / 2) →
      ∀ {C : Type z} [MeasurableSpace C] {κ : Measure C} [IsProbabilityMeasure κ]
        {M : C → OffRecord s → LookMethod Bool (m + 1) ι}, (∀ x, IsMeasurableMethod (M x)) →
        (∀ {U : Type} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
          {f : List Bool → U → Bool}, IsSampler K (m + 1) μ f →
          IsRight menu f s μ κ M (blame μ f g s 0 a) ε δ) →
        ENNReal.ofReal (testingCost δ / (21 * ε ^ 2)) *
            leastPrice c (fun w => (menu w).brings α)
              (fun r => if 0 < r then (1 - α r) / α r else 0) ≤
          meanPrice menu c f₀ s μ₀ κ M

/-- **Needed if the agent is not known after the change.** Take any menu of looks with positive
prices and any probabilities `α r > 0` of the tokens of the run. They may be `1`. Let `Λ` be the
least price of a mix that shows `1 / α r` noises of every step `r` after the first one to the
history of the run on average, as in `LooksEnough`. There are an agent `K` with two tokens, a failed
run in which step `r` gave its token the probability `α r`, a change of the first step to `a` and
one sampler `f₀` of `K` with the following property. For every `ε ≤ 1 / 16` there is an agent `K'`
that differs from `K` only after histories that begin with `a`, such that every method that is right
for all samplers of `K` and of `K'` pays under `f₀` on average at least
`(1 - 2 δ) log ((1 - δ) / δ) * Λ / (14 * ε ^ 2)`. If `Λ` is infinite, so is this price.

The method may be made for these two agents. But it learns only from the looks that it buys, which
show every noise to all histories of its step, and it knows no answer in advance. -/
def NeededIfUnknown : Prop :=
  ∀ {m : ℕ} {α : Fin (m + 1) → ℝ}, (∀ r, α r ∈ Ioc (0 : ℝ) 1) →
    ∀ {ι : Type w} [Fintype ι] {menu : ι → Look (m + 1)} {c : ι → ℝ}, (∀ w, 0 < c w) →
    ∃ (K : TokenKernel Bool) (g : List Bool → ℝ) (s : Fin (m + 1) → Bool) (a : Bool) (U₀ : Type)
      (_ : MeasurableSpace U₀) (μ₀ : Measure U₀) (f₀ : List Bool → U₀ → Bool),
      IsRowStochastic K ∧ (∀ r, K (before [] s r) (s r) = α r) ∧ (∀ h, g h = 0 ∨ g h = 1) ∧
      g (List.ofFn s) = 0 ∧ a ≠ s 0 ∧ IsProbabilityMeasure μ₀ ∧ IsSampler K (m + 1) μ₀ f₀ ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 16 →
      ∃ K' : TokenKernel Bool, IsRowStochastic K' ∧ (∀ h, ¬ [a] <+: h → K' h = K h) ∧
      ∀ {δ : ℝ}, δ ∈ Ioo (0 : ℝ) (1 / 2) →
      ∀ {C : Type z} [MeasurableSpace C] {κ : Measure C} [IsProbabilityMeasure κ]
        {M : C → LookMethod Bool (m + 1) ι},
        (∀ {U : Type} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
          {f : List Bool → U → Bool}, IsSampler K (m + 1) μ f ∨ IsSampler K' (m + 1) μ f →
          IsRight menu f s μ κ (fun x _ => M x) (blame μ f g s 0 a) ε δ) →
        ENNReal.ofReal (testingCost δ / (14 * ε ^ 2)) *
            leastPrice c (fun w => (menu w).brings α) (fun r => if 0 < r then 1 / α r else 0) ≤
          meanPrice menu c f₀ s μ₀ κ fun x _ => M x

/-- **How far these prices are apart.** Let `enough` be the least price of a mix that shows
`1 / α r` noises of every later step `r` to the history of the run on average, as in `LooksEnough`.
Let `needed` be the least price for `(1 - α r) / α r` noises, as in `NeededForSomeAgent`. If no
later token had a probability above `η`, then `needed` is at least `1 - η` times `enough`. For
`η = 1 / 2` this is one half.

Let `δ = 0.05`, let there be a later step, let `copies ε` be the least number of copies that
`LooksEnough` allows, and let `B` be any constant. If no later token had a probability above
`1 / 2`, then for all small `ε` the price in `LooksEnough` is at most `30` times the bound in
`NeededForSomeAgent`. If none had a probability above `1 / 50`, it is at most `15` times this bound.
For any probabilities it is at most `10` times the bound in `NeededIfUnknown`. -/
def PricesClose : Prop :=
  ∀ {ι : Type w} [Fintype ι] {T : ℕ} (menu : ι → Look T) {c : ι → ℝ}, (∀ w, 0 < c w) →
    ∀ {t : Fin T} {α : Fin T → ℝ}, (∀ r, α r ∈ Ioc (0 : ℝ) 1) →
    let enough := leastPrice c (fun w => (menu w).brings α) fun r => if t < r then 1 / α r else 0
    let needed :=
      leastPrice c (fun w => (menu w).brings α) fun r => if t < r then (1 - α r) / α r else 0
    let copies := fun ε : ℝ => ⌈Real.log (2 / 0.05) / (2 * ε ^ 2)⌉₊
    needed ≤ enough ∧
    (∀ {η : ℝ}, η < 1 → (∀ r, t < r → α r ≤ η) → ENNReal.ofReal (1 - η) * enough ≤ needed) ∧
    ((∃ r, t < r) → ∀ B : ℝ,
      ((∀ r, t < r → α r ≤ 1 / 2) → ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
        copies ε * enough + ENNReal.ofReal (B * √(copies ε)) ≤
          30 * (ENNReal.ofReal (testingCost 0.05 / (21 * ε ^ 2)) * needed)) ∧
      ((∀ r, t < r → α r ≤ 1 / 50) → ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
        copies ε * enough + ENNReal.ofReal (B * √(copies ε)) ≤
          15 * (ENNReal.ofReal (testingCost 0.05 / (21 * ε ^ 2)) * needed)) ∧
      ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
        copies ε * enough + ENNReal.ofReal (B * √(copies ε)) ≤
          10 * (ENNReal.ofReal (testingCost 0.05 / (14 * ε ^ 2)) * enough))

/-- **Needed for every agent.** Take any agent, any outcome, any run and any change of a step `t` to
a token `a` that is not the token of the run. Let `μ r` say how far step `r` moves the expected
outcome (`meanMove`), let `α r` be the probability of the token of the run at step `r`, and let
`ρ r = μ r ^ 2 * (1 - α r) / α r` for every later step. The agent has one sampler `f₀`, whose blame
is the success rate of plain reruns, with the following property. Take any menu of looks with
positive prices and let `Λ` be the least price of a mix that shows `ρ r` noises of every later step
`r` to the history of the run on average. Let `16 ε < μ r * min 1 ((1 - α r) / α r)` whenever
`ρ r > 0`. If a method is right for all samplers of this agent, then `Λ` is finite, and the method
pays under `f₀` on average at least `(1 - 2 δ) log ((1 - δ) / δ) * Λ / (10 * ε ^ 2)`.

The method may do all that is allowed in `NeededForSomeAgent`. The outcome can be any function. -/
def NeededForEveryAgent : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ {g : List V → ℝ} {T : ℕ} {s : Fin T → V}, (∀ r, 0 < K (before [] s r) (s r)) →
    ∀ {t : Fin T} {a : V}, a ≠ s t →
    ∃ (U₀ : Type u) (_ : MeasurableSpace U₀) (μ₀ : Measure U₀) (f₀ : List V → U₀ → V),
      IsProbabilityMeasure μ₀ ∧ IsSampler K T μ₀ f₀ ∧
      blame μ₀ f₀ g s t a = rerunBlame K g s t a ∧
      ∀ {ι : Type w} [Fintype ι] {menu : ι → Look T} {c : ι → ℝ}, (∀ w, 0 < c w) →
      ∀ {ε δ : ℝ}, 0 < ε →
        (∀ r, 0 < moveNeed K g s t a r →
          16 * ε < meanMove K g s t a r * min 1 ((1 - taken K s r) / taken K s r)) →
        δ ∈ Ioo (0 : ℝ) (1 / 2) →
      ∀ {C : Type z} [MeasurableSpace C] {κ : Measure C} [IsProbabilityMeasure κ]
        {M : C → OffRecord s → LookMethod V T ι}, (∀ x, IsMeasurableMethod (M x)) →
        (∀ {U : Type u} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
          {f : List V → U → V}, IsSampler K T μ f →
          IsRight menu f s μ κ M (blame μ f g s t a) ε δ) →
        leastPrice c (fun w => (menu w).brings fun r => taken K s r) (moveNeed K g s t a) ≠ ∞ ∧
        ENNReal.ofReal (testingCost δ / (10 * ε ^ 2)) *
            leastPrice c (fun w => (menu w).brings fun r => taken K s r) (moveNeed K g s t a) ≤
          meanPrice menu c f₀ s μ₀ κ M

/-- **Samplers that read nothing but the next-token law.** Let different histories of the agent have
different next-token laws. Then `NeededForEveryAgent` holds with samplers `S` that see only the
next-token law and the noise: `f₀` can be such a sampler, and the method has to be right for such
samplers only. -/
def NeededForLawSamplers : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ {g : List V → ℝ} {T : ℕ} {s : Fin T → V}, (∀ r, 0 < K (before [] s r) (s r)) →
    (∀ h h' : List V, h.length < T → h'.length < T → K h = K h' → h = h') →
    ∀ {t : Fin T} {a : V}, a ≠ s t →
    ∃ (U₀ : Type u) (_ : MeasurableSpace U₀) (μ₀ : Measure U₀) (S₀ : (V → ℝ) → U₀ → V),
      IsProbabilityMeasure μ₀ ∧ IsSampler K T μ₀ (fun h => S₀ (K h)) ∧
      blame μ₀ (fun h => S₀ (K h)) g s t a = rerunBlame K g s t a ∧
      ∀ {ι : Type w} [Fintype ι] {menu : ι → Look T} {c : ι → ℝ}, (∀ w, 0 < c w) →
      ∀ {ε δ : ℝ}, 0 < ε →
        (∀ r, 0 < moveNeed K g s t a r →
          16 * ε < meanMove K g s t a r * min 1 ((1 - taken K s r) / taken K s r)) →
        δ ∈ Ioo (0 : ℝ) (1 / 2) →
      ∀ {C : Type z} [MeasurableSpace C] {κ : Measure C} [IsProbabilityMeasure κ]
        {M : C → OffRecord s → LookMethod V T ι}, (∀ x, IsMeasurableMethod (M x)) →
        (∀ {U : Type u} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
          {S : (V → ℝ) → U → V}, IsSampler K T μ (fun h => S (K h)) →
          IsRight menu (fun h => S (K h)) s μ κ M (blame μ (fun h => S (K h)) g s t a) ε δ) →
        leastPrice c (fun w => (menu w).brings fun r => taken K s r) (moveNeed K g s t a) ≠ ∞ ∧
        ENNReal.ofReal (testingCost δ / (10 * ε ^ 2)) *
            leastPrice c (fun w => (menu w).brings fun r => taken K s r) (moveNeed K g s t a) ≤
          meanPrice menu c (fun h => S₀ (K h)) s μ₀ κ M

/-- **Either reruns settle the blame, or it has a price.** Either all samplers of the agent have the
same blame, and it is the success rate of plain reruns, or some later step moves the expected
outcome and gave its token a probability below one. In the second case `moveNeed` is positive at
this step, so the bound of `NeededForEveryAgent` grows like `1 / ε ^ 2`. Exactly one of the two
holds. -/
def RerunsOrMoves : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ {g : List V → ℝ} {T : ℕ} {s : Fin T → V}, (∀ r, 0 < K (before [] s r) (s r)) →
    ∀ {t : Fin T} {a : V}, a ≠ s t →
      ((∀ {U : Type u} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
          {f : List V → U → V}, IsSampler K T μ f → blame μ f g s t a = rerunBlame K g s t a) ↔
        ¬ ∃ r, t < r ∧ 0 < meanMove K g s t a r ∧ taken K s r < 1)

end WhichStep.Replay
