module

public import WhichStep.Replay.OneRunRemarksStatement
public import WhichStep.Replay.WideInterval

/-! # Opposite ends for two changes

Reruns give an interval for the blame of every change in a run. For two different changes one
sampler has the lower end for the first and the upper end for the second
(`exists_sampler_worst_best`). For an outcome with the values `0` and `1` both ends are far from
the success chances of reruns if the later tokens of the run were unlikely
(`oppositeEndsAtOnce`).
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel before)

universe u

/-- **One sampler with opposite ends.** Take two different changes in one run. One sampler has the
lower end of the interval as the blame of the first change and the upper end as the blame of the
second one. This holds for every outcome. -/
theorem exists_sampler_worst_best {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}
    (hK : IsRowStochastic K) (g : List V → ℝ) {T : ℕ} {s : Fin T → V}
    (pos : ∀ r, 0 < K (before [] s r) (s r)) {t t' : Fin T} {a a' : V} (ha : a ≠ s t)
    (ha' : a' ≠ s t') (ne : (t, a) ≠ (t', a')) :
    ∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
      IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧
        blame μ f g s t a = worstBlame K g s t a ∧
        blame μ f g s t' a' = bestBlame K g s t' a' := by
  obtain ⟨U, _, μ, f, prob, hf, eq⟩ := blameRangeAttained hK g s pos
    (fun r b => if (r, b) = (t, a) then worstBlame K g s r b else bestBlame K g s r b)
    fun r b _ => by
      have mem := rerunBlame_mem hK g pos r b
      split
      · exact left_mem_Icc.mpr (mem.1.trans mem.2)
      · exact right_mem_Icc.mpr (mem.1.trans mem.2)
  exact ⟨U, _, μ, f, prob, hf, (eq t a ha).trans (ite_eq_left rfl),
    (eq t' a' ha').trans (ite_eq_right ne.symm)⟩

/-- **Opposite ends at once.** Take two different changes in one run. Reruns after the first
succeed with probability `v`, and every token that the run took after it had probability at most
`1 / k`. For the second change let `v'` and `k'` be these numbers. One sampler gives the first
change a blame of at most `v ^ k` and at the same time the second change a blame of at least
`1 - (1 - v') ^ k'`. -/
theorem oppositeEndsAtOnce : OppositeEndsAtOnce.{u} := by
  intro V _ _ K hK g hg T s pos t t' a a' ha ha' ne k k' hk hk' small small'
  obtain ⟨U, _, μ, f, prob, hf, low, high⟩ := exists_sampler_worst_best hK g pos ha ha' ne
  exact ⟨U, _, μ, f, prob, hf, low.trans_le (blameIsFar hK hg s pos t a k hk small).1,
    (blameIsFar hK hg s pos t' a' k' hk' small').2.trans_eq high.symm⟩

end WhichStep.Replay
