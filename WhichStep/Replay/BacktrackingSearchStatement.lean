module

public import WhichStep.Replay.StepBlameStatement

/-! # Statements: a search for the point of no return that goes back

A run of `T` tokens failed. A rerun from the prefix of `m` tokens keeps the first `m` tokens of the
run and draws the later ones afresh. The run is lost after `t` tokens if no rerun from this prefix
can succeed, and `t` is the least such number. Let reruns from every shorter prefix succeed with
probability at least `v`. How many reruns find `t`, if the search may err with probability `δ`?

A success from the prefix of `m` tokens proves that `t` is larger than `m`. A failure proves
nothing. Bisection decides each of its `⌈log₂ T⌉` questions once. So it has to be nearly sure of
every single answer. A search that goes back when it meets a contradiction can be less careful.

* `SearchByBisection`: the number of reruns and the error of bisection.
* `SearchGoesBack`, `EnoughRounds`: a search that goes back, its number of reruns and its error.
* `SearchNeeds`: how many reruns every search with a fixed limit needs.
* `SearchNeedsWithoutLimit`: how many reruns every search needs on average, also without a limit.
* `SearchOrder`, `SearchOrderSmall`: both sides agree up to constant factors.
* `SearchNumbers`: a run of `50` tokens.
* `SearchForAgents`: the search with real reruns of any agent on fresh noises.
* `SearchAgents`: simple agents for which the lower bounds hold.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open scoped ENNReal
open Basic.Probability (IsRowStochastic bernoulliVec binomialMass)
open Basic.Sequence (QueryTree TokenKernel before rollout tapeLaw)

universe u v w

/-! ### Searches -/

section Searches

variable {O : Type*}

/-- The probability that a search names `x`. A question `m` is one rerun from the prefix of `m`
tokens. It succeeds (`true`) with probability `p m`, whatever happened before. -/
noncomputable def nameProb [DecidableEq O] (p : ℕ → ℝ) (x : O) : QueryTree ℕ Bool O → ℝ
  | .done y => if y = x then 1 else 0
  | .ask m next => p m * nameProb p x (next true) + (1 - p m) * nameProb p x (next false)

/-- The mean price of the reruns of a search, if a rerun from the prefix of `m` tokens costs `c m`.
If all prices are `1`, this is the mean number of reruns. -/
noncomputable def meanSearchPrice (p c : ℕ → ℝ) : QueryTree ℕ Bool O → ℝ
  | .done _ => 0
  | .ask m next =>
    c m + (p m * meanSearchPrice p c (next true) + (1 - p m) * meanSearchPrice p c (next false))

/-- The number `p m` is the chance that a rerun from the prefix of `m` tokens succeeds, for a run
that is lost after `t` tokens. This chance is at least `v` for every shorter prefix, and it is zero
from `t` on. -/
def LostAfter (v : ℝ) (t : ℕ) (p : ℕ → ℝ) : Prop :=
  (∀ m < t, p m ∈ Icc v 1) ∧ ∀ m, t ≤ m → p m = 0

/-- The simplest such chances: exactly `v` before `j`, and zero from `j` on. -/
noncomputable def chanceUntil (v : ℝ) (j m : ℕ) : ℝ := if m < j then v else 0

/-- A search without a limit on its reruns. It sees the answers so far, the newest one last. Then it
asks for one more rerun from the prefix of `m` tokens (`inl m`), or it stops and names a number `x`
(`inr x`). -/
abbrev OpenSearch := List Bool → ℕ ⊕ ℕ

/-- The next `n` reruns of a search without a limit, after the answers `h`. The output is `none` if
the search has not stopped by then. -/
def OpenSearch.first (σ : OpenSearch) : ℕ → List Bool → QueryTree ℕ Bool (Option ℕ)
  | 0, h => .done (σ h).getRight?
  | n + 1, h =>
    match σ h with
    | .inl m => .ask m fun answer => OpenSearch.first σ n (h ++ [answer])
    | .inr x => .done (some x)

/-- The probability that a search without a limit stops and names `x`. -/
noncomputable def openName (p : ℕ → ℝ) (x : ℕ) (σ : OpenSearch) : ℝ≥0∞ :=
  ⨆ n, ENNReal.ofReal (nameProb p (some x) (σ.first n []))

/-- The mean price of the reruns of a search without a limit. It can be infinite. -/
noncomputable def openPrice (p c : ℕ → ℝ) (σ : OpenSearch) : ℝ≥0∞ :=
  ⨆ n, ENNReal.ofReal (meanSearchPrice p c (σ.first n []))

/-- Carry out a search on a list of fresh noises, one for each rerun. The answer `wins m z` says
whether the rerun from the prefix of `m` tokens on the noise `z` succeeds. The output is `none` if
the noises run out. -/
def searchOn {Ω : Type*} (wins : ℕ → Ω → Bool) : QueryTree ℕ Bool O → List Ω → Option O
  | .done x, _ => some x
  | .ask _ _, [] => none
  | .ask m next, z :: ω => searchOn wins (next (wins m z)) ω

/-- The number of reruns that a search makes on a list of fresh noises. -/
def rerunsOn {Ω : Type*} (wins : ℕ → Ω → Bool) : QueryTree ℕ Bool O → List Ω → ℕ
  | .done _, _ => 0
  | .ask _ _, [] => 0
  | .ask m next, z :: ω => rerunsOn wins (next (wins m z)) ω + 1

end Searches

/-! ### Bisection and the search that goes back -/

/-- **Bisection.** Let `T ≥ 1`. Bisection asks at most `⌈log₂ T⌉` questions. For each of them it
makes up to `k` reruns from the prefix of `m` tokens, where `m` is the middle of its interval. After
a success it goes on above `m`, and after `k` failures up to `m`. It never goes back. So it names
the right number, except with probability at most `⌈log₂ T⌉ (1 - v) ^ k`. -/
def SearchByBisection : Prop :=
  ∀ {T : ℕ}, 0 < T → ∀ k : ℕ, ∃ search : QueryTree ℕ Bool ℕ,
    search.maxDepth ≤ k * Nat.clog 2 T ∧
    ∀ {v : ℝ}, v ∈ Icc (0 : ℝ) 1 → ∀ t ∈ Finset.Icc 1 T, ∀ {p : ℕ → ℝ}, LostAfter v t p →
      1 - Nat.clog 2 T * (1 - v) ^ k ≤ nameProb p t search

/-- **A search that goes back.** Let `T ≥ 1` and `L = ⌈log₂ T⌉`. For all `k` and `N` there is a
search with at most `k (3 N + L - 2) / 2` reruns. Let a run be lost after `t` tokens, where
`1 ≤ t ≤ T`, and let reruns from every shorter prefix succeed with probability at least `v`. Then
the search names `t` at least with the probability that `N` independent trials of chance
`(1 - v) ^ k` have at most `(N - L) / 2` successes.

The search has `N` rounds. It keeps an interval `(a, b]` of candidates and all intervals before it,
and it starts with `(0, T]`. In every round it does this.

1. If `b < T`, it makes up to `k` reruns from the prefix of `b` tokens. After a success it goes one
   step back, and the round ends.
2. Otherwise it goes one step forward. An interval of length `1` gets a vote. This is one more copy
   of the same interval. In a longer one the search makes up to `k` reruns from the prefix of `m`
   tokens, where `m` is the middle. It moves to `(m, b]` after a success and to `(a, m]` after `k`
   failures.

At the end it names the right end of its interval. -/
def SearchGoesBack : Prop :=
  ∀ {T : ℕ}, 0 < T → ∀ k N : ℕ, ∃ search : QueryTree ℕ Bool ℕ,
    search.maxDepth ≤ k * (3 * N + Nat.clog 2 T - 2) / 2 ∧
    ∀ {v : ℝ}, v ∈ Icc (0 : ℝ) 1 → ∀ t ∈ Finset.Icc 1 T, ∀ {p : ℕ → ℝ}, LostAfter v t p →
      ∑ w ∈ Finset.range (N + 1) with 2 * w + Nat.clog 2 T ≤ N,
        binomialMass N w ((1 - v) ^ k) ≤ nameProb p t search

open Real in
/-- **Enough rounds.** Let `T ≥ 2` and `L = ⌈log₂ T⌉`. If `(1 - v) ^ k ≤ 1 / 16`, then
`2 (L - 1) + 4 log (1 / δ) / (k log (1 / (1 - v)))` rounds, or more, bring the error of the search
in `SearchGoesBack` down to `δ`. -/
def EnoughRounds : Prop :=
  ∀ {T : ℕ}, 2 ≤ T → ∀ {v δ : ℝ}, v ∈ Ioo (0 : ℝ) 1 → 0 < δ → ∀ {k N : ℕ},
    (1 - v) ^ k ≤ 1 / 16 →
    2 * ((Nat.clog 2 T : ℝ) - 1) + 4 * (log (1 / δ) / (k * log (1 / (1 - v)))) ≤ N →
      1 - δ ≤ ∑ w ∈ Finset.range (N + 1) with 2 * w + Nat.clog 2 T ≤ N,
        binomialMass N w ((1 - v) ^ k)

/-! ### What every search needs -/

/-- **A fixed limit.** Let a search make at most `n` reruns. It may choose every rerun by the
answers so far, and it may toss coins: the coins `c` have the law `κ` and choose the search
`search c`. Let it be right for each of the `T` cases in which reruns from fewer than `j` tokens
succeed with probability exactly `v` and other reruns never do: it names `j` with probability at
least `1 - δ`. Then `(1 - δ) T ≤ (1 + v) ^ n`, and for `T ≥ 2` also `(1 - δ) (1 - v) ^ n ≤ δ`. -/
def SearchNeeds : Prop :=
  ∀ {T n : ℕ} {v δ : ℝ}, v ∈ Icc (0 : ℝ) 1 → δ < 1 →
    ∀ {C : Type u} [MeasurableSpace C] {κ : Measure C} [IsProbabilityMeasure κ]
      {search : C → QueryTree ℕ Bool ℕ}, (∀ c, (search c).maxDepth ≤ n) →
      (∀ j ∈ Finset.Icc 1 T, 1 - δ ≤ ∫ c, nameProb (chanceUntil v j) j (search c) ∂κ) →
        (1 - δ) * T ≤ (1 + v) ^ n ∧ (2 ≤ T → (1 - δ) * (1 - v) ^ n ≤ δ)

open Real in
/-- **The mean number of reruns.** Now let the search stop when it likes, without a limit. It may
again toss coins. Let it be right for the same `T` cases with probability at least `1 - δ`. Then its
mean numbers of reruns in these `T` cases have an average of at least
`(1 - δ) log ((1 - δ) T) / log (1 + v)`. And in every case `j < T` the mean number of its reruns
from the prefix of `j` tokens alone is at least
`(1 - δ) log ((1 - δ) / δ) / log (1 / (1 - v))`. -/
def SearchNeedsWithoutLimit : Prop :=
  ∀ {T : ℕ} {v δ : ℝ}, v ∈ Ioo (0 : ℝ) 1 → δ ∈ Ioo (0 : ℝ) 1 →
    ∀ {C : Type u} [MeasurableSpace C] {κ : Measure C} [IsProbabilityMeasure κ]
      {search : C → OpenSearch}, Measurable search →
      (∀ j ∈ Finset.Icc 1 T,
        ENNReal.ofReal (1 - δ) ≤ ∫⁻ c, openName (chanceUntil v j) j (search c) ∂κ) →
        ENNReal.ofReal (T * ((1 - δ) * log ((1 - δ) * T) / log (1 + v))) ≤
            ∑ j ∈ Finset.Icc 1 T, ∫⁻ c, openPrice (chanceUntil v j) 1 (search c) ∂κ ∧
          ∀ j ∈ Finset.Ico 1 T,
            ENNReal.ofReal ((1 - δ) * log ((1 - δ) / δ) / log (1 / (1 - v))) ≤
              ∫⁻ c, openPrice (chanceUntil v j) (Pi.single j 1) (search c) ∂κ

/-! ### Both sides together -/

open Real in
/-- **The number of reruns of the best search, up to constant factors.** Let `T ≥ 2`, `0 < v < 1`
and `0 < δ ≤ 1 / 3`. Some search with at most `16 log T / v + 6 log (1 / δ) / log (1 / (1 - v))`
reruns names the right number with probability at least `1 - δ`, whatever the chances of the reruns
are. Every search with a fixed limit needs a limit of at least one quarter of
`log T / v + log (1 / δ) / log (1 / (1 - v))`. And every search, also one without a limit, needs on
average at least one sixth of this number in one of the `T` cases of `SearchNeeds`. -/
def SearchOrder : Prop :=
  ∀ {T : ℕ}, 2 ≤ T → ∀ {v δ : ℝ}, v ∈ Ioo (0 : ℝ) 1 → δ ∈ Ioc (0 : ℝ) (1 / 3) →
    (∃ search : QueryTree ℕ Bool ℕ,
      (search.maxDepth : ℝ) ≤ 16 * (log T / v) + 6 * (log (1 / δ) / log (1 / (1 - v))) ∧
      ∀ t ∈ Finset.Icc 1 T, ∀ {p : ℕ → ℝ}, LostAfter v t p → 1 - δ ≤ nameProb p t search) ∧
    ∀ {C : Type u} [MeasurableSpace C] {κ : Measure C} [IsProbabilityMeasure κ],
      (∀ {n : ℕ} {search : C → QueryTree ℕ Bool ℕ}, (∀ c, (search c).maxDepth ≤ n) →
        (∀ j ∈ Finset.Icc 1 T, 1 - δ ≤ ∫ c, nameProb (chanceUntil v j) j (search c) ∂κ) →
          (log T / v + log (1 / δ) / log (1 / (1 - v))) / 4 ≤ n) ∧
      ∀ {search : C → OpenSearch}, Measurable search →
        (∀ j ∈ Finset.Icc 1 T,
          ENNReal.ofReal (1 - δ) ≤ ∫⁻ c, openName (chanceUntil v j) j (search c) ∂κ) →
          ∃ j ∈ Finset.Icc 1 T,
            ENNReal.ofReal ((log T / v + log (1 / δ) / log (1 / (1 - v))) / 6) ≤
              ∫⁻ c, openPrice (chanceUntil v j) 1 (search c) ∂κ

open Real in
/-- **The same for small chances.** For `v ≤ 1 / 2` all this holds with the number
`(log T + log (1 / δ)) / log (1 / (1 - v))`. Some search needs at most `20` times this number of
reruns. Every search with a fixed limit needs a limit of at least one quarter of it, and every
search needs on average at least one sixth of it in one of the `T` cases. -/
def SearchOrderSmall : Prop :=
  ∀ {T : ℕ}, 2 ≤ T → ∀ {v δ : ℝ}, v ∈ Ioc (0 : ℝ) (1 / 2) → δ ∈ Ioc (0 : ℝ) (1 / 3) →
    (∃ search : QueryTree ℕ Bool ℕ,
      (search.maxDepth : ℝ) ≤ 20 * ((log T + log (1 / δ)) / log (1 / (1 - v))) ∧
      ∀ t ∈ Finset.Icc 1 T, ∀ {p : ℕ → ℝ}, LostAfter v t p → 1 - δ ≤ nameProb p t search) ∧
    ∀ {C : Type u} [MeasurableSpace C] {κ : Measure C} [IsProbabilityMeasure κ],
      (∀ {n : ℕ} {search : C → QueryTree ℕ Bool ℕ}, (∀ c, (search c).maxDepth ≤ n) →
        (∀ j ∈ Finset.Icc 1 T, 1 - δ ≤ ∫ c, nameProb (chanceUntil v j) j (search c) ∂κ) →
          (log T + log (1 / δ)) / log (1 / (1 - v)) / 4 ≤ n) ∧
      ∀ {search : C → OpenSearch}, Measurable search →
        (∀ j ∈ Finset.Icc 1 T,
          ENNReal.ofReal (1 - δ) ≤ ∫⁻ c, openName (chanceUntil v j) j (search c) ∂κ) →
          ∃ j ∈ Finset.Icc 1 T,
            ENNReal.ofReal ((log T + log (1 / δ)) / log (1 / (1 - v)) / 6) ≤
              ∫⁻ c, openPrice (chanceUntil v j) 1 (search c) ∂κ

/-- **A run of 50 tokens.** Let `T = 50`, `v = 0.2` and `δ = 0.05`. Bisection asks at most `6`
questions. The least `k` with `6 (1 - v) ^ k ≤ δ` is `22`, so at most `132` reruns are enough. For
the search that goes back take `k = 11` and `N = 10` in `SearchGoesBack`. Its bound for the number
of reruns is then `187`, and its probability of the right name is at least `0.95`. -/
def SearchNumbers : Prop :=
  Nat.clog 2 50 = 6 ∧ ⌈Real.log (6 / 0.05) / Real.log (1 / (1 - 0.2))⌉₊ = 22 ∧
    (∃ search : QueryTree ℕ Bool ℕ, search.maxDepth ≤ 132 ∧
      ∀ t ∈ Finset.Icc 1 50, ∀ {p : ℕ → ℝ}, LostAfter 0.2 t p → 0.95 ≤ nameProb p t search) ∧
    11 * (3 * 10 + Nat.clog 2 50 - 2) / 2 = 187 ∧
    0.95 ≤ ∑ w ∈ Finset.range (10 + 1) with 2 * w + Nat.clog 2 50 ≤ 10,
      binomialMass 10 w ((1 - 0.2) ^ 11)

/-! ### Agents -/

section Agents

variable {V : Type u} {U : Type v}

open Classical in
/-- Whether a rerun succeeds, that is, whether its outcome is `1`. It keeps the first `m` tokens of
the run `s` and draws the others on the fresh noise `z`. -/
noncomputable def rerunWins (f : List V → U → V) (g : List V → ℝ) {T : ℕ} (s : Fin T → V) (m : ℕ)
    (z : Fin T → U) : Bool :=
  decide (g ((List.ofFn s).take m ++ List.ofFn (rollout f ((List.ofFn s).take m) (T - m)
    fun i => z ⟨m + i, by omega⟩)) = 1)

/-- An agent that writes bits. The bit of step `j`, counted from `1`, is `true` with probability
`v`. All other bits are `false`. -/
noncomputable def oneChance (v : ℝ) (j : ℕ) : TokenKernel Bool := fun h =>
  bernoulliVec (if h.length + 1 = j then v else 0)

end Agents

/-- **Real reruns.** Take an agent with a sampler, and an outcome with the values `0` and `1`. Take
a run `s` of positive probability. Let it be lost after `t` tokens: reruns from this prefix have the
success chance `0`, and reruns from every shorter prefix have a success chance of at least `v > 0`.
Then `t ≤ T`, and the success chances are as in `LostAfter`. Now let a search use a fresh noise for
each of its reruns.

* A search of at most `n` reruns names a number `x` with the probability `nameProb`.
* A search without a limit stops and names `x` with the probability `openName`. The mean number of
  its reruns is `openPrice` with the price `1` for each.

So all bounds above hold for real reruns. -/
def SearchForAgents : Prop :=
  ∀ {V : Type u} [Fintype V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ] {T : ℕ}
      {f : List V → U → V}, IsSampler K T μ f →
    ∀ {g : List V → ℝ}, (∀ h, g h = 0 ∨ g h = 1) →
    ∀ {s : Fin T → V}, (∀ r, 0 < K (before [] s r) (s r)) →
    ∀ {v : ℝ}, 0 < v → ∀ {t : ℕ}, value K g (T - t) ((List.ofFn s).take t) = 0 →
      (∀ m < t, v ≤ value K g (T - m) ((List.ofFn s).take m)) →
      let p (m : ℕ) : ℝ := value K g (T - m) ((List.ofFn s).take m)
      let supply : Measure (ℕ → Fin T → U) := Measure.infinitePi fun _ => tapeLaw μ T
      t ≤ T ∧ LostAfter v t p ∧
        (∀ (search : QueryTree ℕ Bool ℕ) {n : ℕ}, search.maxDepth ≤ n → ∀ x : ℕ,
          (Measure.pi fun _ : Fin n => tapeLaw μ T).real
            {ω | searchOn (rerunWins f g s) search (List.ofFn ω) = some x} = nameProb p x search) ∧
        ∀ σ : OpenSearch,
          (∀ x : ℕ, supply {ω | ∃ n, searchOn (rerunWins f g s) (σ.first n [])
            (List.ofFn fun i : Fin n => ω i) = some (some x)} = openName p x σ) ∧
          ∫⁻ ω, ⨆ n, (rerunsOn (rerunWins f g s) (σ.first n [])
            (List.ofFn fun i : Fin n => ω i) : ℝ≥0∞) ∂supply = openPrice p 1 σ

/-- **Agents for the lower bounds.** Let `0 ≤ v < 1`. A run is a success if it contains the bit
`true`. The run of `T` bits `false` is possible for each of the agents `oneChance v 1`, …,
`oneChance v T`, and it failed. A rerun of the agent `oneChance v j` that keeps the first `m` bits
of this run succeeds with probability `v` if `m < j`, and with probability zero otherwise. -/
def SearchAgents : Prop :=
  ∀ {T : ℕ} {v : ℝ}, v ∈ Ico (0 : ℝ) 1 → ∀ j ∈ Finset.Icc 1 T,
    IsRowStochastic (oneChance v j) ∧
    (∀ r : Fin T, 0 < oneChance v j (before [] (fun _ : Fin T => false) r) false) ∧
    ∀ m, value (oneChance v j) (fun h => if true ∈ h then 1 else 0) (T - m)
      ((List.ofFn fun _ : Fin T => false).take m) = chanceUntil v j m

end WhichStep.Replay
