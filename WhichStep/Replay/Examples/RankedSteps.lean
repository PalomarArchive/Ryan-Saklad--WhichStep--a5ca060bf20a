module

public import WhichStep.Replay.BlameRangeAttained

/-! # Two steps that reruns can rank

All tokens are bits and the first bit is fair. The run is `1, 1, 1` and it fails. The successful
runs are `1, 0, 1` and `0, 1, 1`. The later bits are `1` with these probabilities.

| bits so far | chance that the next bit is `1` |
|---|---|
| `1` | `3/4` |
| `1, 1` | `2/3` |
| `0` | `1/2` |
| `1, 0` | `1/2` |
| `0, 1` | `1/6` |

After `0, 0` the next bit is fair as well. This choice does not matter, because no run that starts
with `0, 0` succeeds.

| changed bit | plain reruns succeed with probability | the blame lies in |
|---|---|---|
| first | `1/12` | `[0, 1/6]` |
| second | `1/2` | `[1/4, 3/4]` |
| third | `0` | `{0}` |

So every sampler with this kernel blames the second step more than the first (`rankedSteps`).
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open MeasureTheory Set
open Basic.Bounds (lowerTail upperTail)
open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel before)

universe v

/-- The chance that the next bit is `1`. -/
noncomputable def rankChance (h : List (Fin 2)) : ℝ :=
  if h = [1] then 3 / 4
  else if h = [1, 1] then 2 / 3
  else if h = [0, 1] then 1 / 6
  else 1 / 2

/-- The kernel of the example: the next bit is `1` with the chance `rankChance`. -/
noncomputable def rankKernel : TokenKernel (Fin 2) := fun h => ![1 - rankChance h, rankChance h]

/-- The outcome of the example: `1` for the runs `1, 0, 1` and `0, 1, 1`, and `0` for all
others. -/
def rankOutcome (h : List (Fin 2)) : ℝ := if h ∈ [[1, 0, 1], [0, 1, 1]] then 1 else 0

/-- The failed run of the example. -/
def rankRun : Fin 3 → Fin 2 := ![1, 1, 1]

/-- The rows of the example are probability vectors. -/
theorem rankKernel_stochastic : IsRowStochastic rankKernel := by
  intro h
  have range : 0 ≤ rankChance h ∧ rankChance h ≤ 1 := by
    unfold rankChance
    split_ifs <;> norm_num
  refine ⟨fun a => ?_, by simp [rankKernel]⟩
  fin_cases a
  · simpa [rankKernel] using range.2
  · simpa [rankKernel] using range.1

/-- The run of the example has positive probability. -/
theorem rankRun_pos (r : Fin 3) : 0 < rankKernel (before [] rankRun r) (rankRun r) := by
  fin_cases r <;> simp [rankKernel, rankChance, before, rankRun]

/-- For two tokens: let the law `(1 - x, x)` be a part of `q` of mass `α` with mean `m`, and let no
part have a larger mean. Then the mean over the best part is `m`. -/
private theorem upperTail_bit {q w : Fin 2 → ℝ} {α m : ℝ} (x : ℝ)
    (part : (0 ≤ 1 - x ∧ 1 - x ≤ q 0 / α) ∧ 0 ≤ x ∧ x ≤ q 1 / α)
    (mean : (1 - x) * w 0 + x * w 1 = m)
    (top : ∀ y, 0 ≤ 1 - y → 1 - y ≤ q 0 / α → 0 ≤ y → y ≤ q 1 / α →
      (1 - y) * w 0 + y * w 1 ≤ m) : upperTail q α w = m := by
  refine IsGreatest.csSup_eq ⟨⟨![1 - x, x], ⟨by simpa [Fin.forall_fin_two] using part, by simp⟩,
    by simpa using mean⟩, ?_⟩
  rintro _ ⟨r, ⟨bound, sum⟩, rfl⟩
  rw [Fin.sum_univ_two] at sum
  have eq : r 0 = 1 - r 1 := by linarith
  have b0 := bound 0
  rw [eq] at b0
  simpa [Fin.sum_univ_two, eq] using top (r 1) b0.1 b0.2 (bound 1).1 (bound 1).2

/-- For two tokens: let the law `(1 - x, x)` be a part of `q` of mass `α` with mean `m`, and let no
part have a smaller mean. Then the mean over the worst part is `m`. -/
private theorem lowerTail_bit {q w : Fin 2 → ℝ} {α m : ℝ} (x : ℝ)
    (part : (0 ≤ 1 - x ∧ 1 - x ≤ q 0 / α) ∧ 0 ≤ x ∧ x ≤ q 1 / α)
    (mean : (1 - x) * w 0 + x * w 1 = m)
    (low : ∀ y, 0 ≤ 1 - y → 1 - y ≤ q 0 / α → 0 ≤ y → y ≤ q 1 / α →
      m ≤ (1 - y) * w 0 + y * w 1) : lowerTail q α w = m := by
  refine IsLeast.csInf_eq ⟨⟨![1 - x, x], ⟨by simpa [Fin.forall_fin_two] using part, by simp⟩,
    by simpa using mean⟩, ?_⟩
  rintro _ ⟨r, ⟨bound, sum⟩, rfl⟩
  rw [Fin.sum_univ_two] at sum
  have eq : r 0 = 1 - r 1 := by linarith
  have b0 := bound 0
  rw [eq] at b0
  simpa [Fin.sum_univ_two, eq] using low (r 1) b0.1 b0.2 (bound 1).1 (bound 1).2

private theorem taken_one : taken rankKernel rankRun 1 = 3 / 4 := by
  simp [taken, rankKernel, rankChance, before, rankRun]

private theorem taken_two : taken rankKernel rankRun 2 = 2 / 3 := by
  simp [taken, rankKernel, rankChance, before, rankRun]

/-- **The changed second bit.** The ends of the interval for the blame are `1/4` and `3/4`, and
plain reruns succeed with probability `1/2`. -/
theorem rankedSteps_second :
    worstBlame rankKernel rankOutcome rankRun 1 0 = 1 / 4 ∧
      bestBlame rankKernel rankOutcome rankRun 1 0 = 3 / 4 ∧
      rerunBlame rankKernel rankOutcome rankRun 1 0 = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · change lowerTail (rankKernel [1, 0]) (taken rankKernel rankRun 2)
      (fun b => rankOutcome [1, 0, b]) = 1 / 4
    rw [taken_two]
    apply lowerTail_bit (1 / 4) <;> norm_num [rankKernel, rankChance, rankOutcome]
    intros; linarith
  · change upperTail (rankKernel [1, 0]) (taken rankKernel rankRun 2)
      (fun b => rankOutcome [1, 0, b]) = 3 / 4
    rw [taken_two]
    apply upperTail_bit (3 / 4) <;> norm_num [rankKernel, rankChance, rankOutcome]
  · change value rankKernel rankOutcome 1 [1, 0] = 1 / 2
    simp only [value_one_step, value_at_end, Fin.sum_univ_two]
    norm_num [rankKernel, rankChance, rankOutcome]

private theorem worst_after_zero (b : Fin 2) :
    worst rankKernel (taken rankKernel rankRun) rankOutcome 1 [0, b] = 0 := by
  change lowerTail (rankKernel [0, b]) (taken rankKernel rankRun 2)
    (fun c => rankOutcome [0, b, c]) = 0
  rw [taken_two]
  fin_cases b
  · apply lowerTail_bit (1 / 2) <;> norm_num [rankKernel, rankChance, rankOutcome]
  · apply lowerTail_bit 0 <;> norm_num [rankKernel, rankChance, rankOutcome]
    intros; assumption

private theorem best_after_zero_zero :
    best rankKernel (taken rankKernel rankRun) rankOutcome 1 [0, 0] = 0 := by
  change upperTail (rankKernel [0, 0]) (taken rankKernel rankRun 2)
    (fun c => rankOutcome [0, 0, c]) = 0
  rw [taken_two]
  apply upperTail_bit (1 / 2) <;> norm_num [rankKernel, rankChance, rankOutcome]

private theorem best_after_zero_one :
    best rankKernel (taken rankKernel rankRun) rankOutcome 1 [0, 1] = 1 / 4 := by
  change upperTail (rankKernel [0, 1]) (taken rankKernel rankRun 2)
    (fun c => rankOutcome [0, 1, c]) = 1 / 4
  rw [taken_two]
  apply upperTail_bit (1 / 4) <;> norm_num [rankKernel, rankChance, rankOutcome]

/-- **The changed first bit.** The ends of the interval for the blame are `0` and `1/6`, and plain
reruns succeed with probability `1/12`. -/
theorem rankedSteps_first :
    worstBlame rankKernel rankOutcome rankRun 0 0 = 0 ∧
      bestBlame rankKernel rankOutcome rankRun 0 0 = 1 / 6 ∧
      rerunBlame rankKernel rankOutcome rankRun 0 0 = 1 / 12 := by
  refine ⟨?_, ?_, ?_⟩
  · change lowerTail (rankKernel [0]) (taken rankKernel rankRun 1)
      (fun b => worst rankKernel (taken rankKernel rankRun) rankOutcome 1 [0, b]) = 0
    rw [taken_one]
    apply lowerTail_bit (1 / 2) <;> norm_num [rankKernel, rankChance, worst_after_zero]
  · change upperTail (rankKernel [0]) (taken rankKernel rankRun 1)
      (fun b => best rankKernel (taken rankKernel rankRun) rankOutcome 1 [0, b]) = 1 / 6
    rw [taken_one]
    apply upperTail_bit (2 / 3) <;>
      norm_num [rankKernel, rankChance, best_after_zero_zero, best_after_zero_one]
    intros; linarith
  · change value rankKernel rankOutcome 2 [0] = 1 / 12
    simp only [value_one_step, value_at_end, Fin.sum_univ_two]
    norm_num [rankKernel, rankChance, rankOutcome]

/-- **The changed third bit.** The change never helps: both ends of the interval for the blame are
`0`, and plain reruns never succeed. -/
theorem rankedSteps_third :
    worstBlame rankKernel rankOutcome rankRun 2 0 = 0 ∧
      bestBlame rankKernel rankOutcome rankRun 2 0 = 0 ∧
      rerunBlame rankKernel rankOutcome rankRun 2 0 = 0 := by
  have fails : rankOutcome [1, 1, 0] = 0 := by simp [rankOutcome]
  exact ⟨fails, fails, (value_at_end _ _ _).trans fails⟩

/-- **Every sampler gives the same ranking.** Every sampler with the kernel of the example blames
the second step more than the first. -/
theorem rankedSteps {U : Type v} [MeasurableSpace U] {μ : Measure U}
    [IsProbabilityMeasure μ] {f : List (Fin 2) → U → Fin 2} (hf : IsSampler rankKernel 3 μ f) :
    blame μ f rankOutcome rankRun 0 0 < blame μ f rankOutcome rankRun 1 0 := by
  have range := blameRange rankKernel_stochastic rankOutcome rankRun rankRun_pos hf
  have first := (range 0 0 (by decide)).2
  have second := (range 1 0 (by decide)).1
  rw [rankedSteps_first.2.1] at first
  rw [rankedSteps_second.1] at second
  linarith

/-- **The kernel does not give the values.** Take any number `x` between `0` and `1/6` and any
number `y` between `1/4` and `3/4`. For some sampler with the kernel of the example, the blame of
the first step is `x` and the blame of the second step is `y`. -/
theorem rankedSteps_values {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) (1 / 6)) (hy : y ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    ∃ (U : Type) (_ : MeasurableSpace U) (μ : Measure U) (f : List (Fin 2) → U → Fin 2),
      IsProbabilityMeasure μ ∧ IsSampler rankKernel 3 μ f ∧
        blame μ f rankOutcome rankRun 0 0 = x ∧ blame μ f rankOutcome rankRun 1 0 = y := by
  obtain ⟨U, _, μ, f, prob, hf, eq⟩ := blameRangeAttained rankKernel_stochastic rankOutcome rankRun
    rankRun_pos (fun t _ => ![x, y, 0] t) fun t a ha => by
      have ha : a = 0 := by
        fin_cases t <;> fin_cases a <;> simp_all [rankRun]
      subst ha
      fin_cases t
      · simpa [rankedSteps_first] using hx
      · simpa [rankedSteps_second] using hy
      · simp [rankedSteps_third]
  exact ⟨U, _, μ, f, prob, hf, eq 0 0 (by decide), eq 1 0 (by decide)⟩

end WhichStep.Replay.Examples
