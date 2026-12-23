module

public import WhichStep.Joint.GroupOpenStatement
public import WhichStep.Joint.Support

/-! # Both answers to an open question about a group occur

If an answer is not final, some legal table and some refinement give the other answer. The
sampler that draws every answer independently gives this table positive probability.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory
open Structural

/-- The sampler with independent answers shows both answers to every open question. -/
theorem group_open : GroupOpen := by
  intro V _ _ T K hK
  obtain ⟨Ω, inst, μ, f, prob, hf, support⟩ := full_sampler hK T
  refine ⟨Ω, inst, μ, f, prob, hf, fun s g C v undecided b => ?_⟩
  have other := undecided (!b)
  rw [sure_iff hK] at other
  push Not at other
  obtain ⟨u, valid, bad⟩ := other
  unfold Fixed at bad
  push Not at bad
  obtain ⟨ν, W, N, ref, differs⟩ := bad
  refine ⟨ν, W, N, ref, (support s u valid).trans_le (measure_mono ?_)⟩
  rintro w (eq : response f w = u)
  change v.Cause N (response f w) (old (group C)) (.inl none) ↔ b = true
  rw [eq]
  cases b <;> simp_all

end WhichStep.Joint
