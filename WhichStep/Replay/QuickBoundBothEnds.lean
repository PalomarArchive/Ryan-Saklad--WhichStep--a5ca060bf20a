module

public import WhichStep.Replay.OneRunRemarksStatement
public import WhichStep.Replay.QuickBound

/-! # The quick bound and both of its ends

Let `v` be the expected outcome of plain reruns after a change, and let `Π` be the product of the
probabilities that the run gave to its later tokens. Every blame lies between `1 - (1 - v) / Π` and
`v / Π`, and nothing better follows from `v` and the probabilities of the later tokens
(`quickBoundBothEnds`).
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set

universe u v

/-- **The quick bound and both of its ends.** Let `Π` be the product of the probabilities that a
run gave to its tokens after step `t`, and let `v` be the expected outcome of plain reruns after
the change. For an outcome in `[0, 1]` every sampler has a blame between `1 - (1 - v) / Π` and
`v / Π`, and at distance at most `1 - Π` from `v`. For all probabilities `α` of the later tokens (at
least one) and all `v` in `[0, 1]`, one agent with two tokens has the upper end `min 1 (v / Π)`, and
another one has the lower end `max 0 (1 - (1 - v) / Π)`. -/
theorem quickBoundBothEnds : QuickBoundBothEnds.{u, v} := by
  refine ⟨fun {V} _ _ K hK g hg T s pos U _ μ _ f hf t a ha => ⟨⟨?_, ?_⟩, ?_⟩,
    fun n α hα v hv => ?_⟩
  · have all : 0 < ∏ r ∈ Finset.Ico (t.val + 1) T, taken K s r :=
      Finset.prod_pos fun r _ => taken_pos pos r
    have low := prod_mul_one_sub_blame_le hK (fun h => (hg h).2) pos hf t a ha
    have := (le_div_iff₀' all).mpr low
    linarith
  · have all : 0 < ∏ r ∈ Finset.Ico (t.val + 1) T, taken K s r :=
      Finset.prod_pos fun r _ => taken_pos pos r
    exact (le_div_iff₀' all).mpr (prod_mul_blame_le_rerunBlame hK (fun h => (hg h).1) pos hf t a ha)
  · exact blameRerunError hK hg s pos hf t a ha
  · rintro (_ | _)
    · simpa using quickBoundAttained_lower n α hα hv
    · simpa using quickBoundAttained n α hα v hv

end WhichStep.Replay
