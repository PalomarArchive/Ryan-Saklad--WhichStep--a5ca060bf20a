module

public import WhichStep.Joint.LinkedPathsClear
public import WhichStep.Joint.MaximumStatement

/-! # One refinement attains the largest probability of a list and of a family

At each response table the refinement gives the prescribed list, or the prescribed family,
exactly if some refinement can give it there. The probabilities follow by comparing events.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence
open Linked

/-- The probability that the omitted steps do not pass is the largest probability of a list. -/
theorem list_maximum : ListMaximum := by
  intro V _ _ T g S
  obtain ⟨ν, W, N, ref, same⟩ := list_refinement g S
  refine ⟨ν, W, N, ref, fun s Ω _ μ _ K f _ => ⟨?_, fun v ν' W' N' ref' => ?_⟩⟩
  · exact congrArg (onRun μ f s) (funext fun u => propext (same u))
  · exact measureReal_mono fun w (h : BlamedList N' (S (response f w)) v (response f w)) =>
      list_excludes ref' h

/-- The probability of the edit test is the largest probability of a family. -/
theorem family_maximum : FamilyMaximum := by
  intro V _ _ T v g F good
  obtain ⟨must, ν, W, N, ref, same⟩ := family_range v g F good
  refine ⟨ν, W, N, ref, fun {s} fail Ω _ μ _ K f hf => ⟨?_, fun ν' W' N' ref' => ?_⟩⟩
  · exact onLinkedRun_congr (P := tapeLaw μ T) hf.fibres fun u fact =>
      (same u).trans (family_edits_iff fact.legal fail).symm
  · exact onLinkedRun_mono (P := tapeLaw μ T) hf.fibres fun u fact h =>
      (family_edits_iff fact.legal fail).mpr (must ν' W' N' ref' u h)

end WhichStep.Joint
