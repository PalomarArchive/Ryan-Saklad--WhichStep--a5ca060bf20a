module

public import WhichStep.Joint.Joint

/-! # The tests for a language model and any sampling rule

A language model gives a law for the next token after every history. A sampling rule turns the
history and one fresh random input into a token with this law. What is certain under every such rule
holds for one of them, almost surely given the recorded transcript (`decoder_sure`). `decoder_yes`
and `decoder_no` state this for the two final verdicts.

The implications go one way only. A rule that reads nothing but the next-token law gives the same
answer after two histories with the same law, so it can settle a verdict that the tests leave open.

If the model gives every token a positive probability after every history, as a softmax of finite
scores does (`softmax_pos`), then every token can follow a changed transcript (`allowed_of_pos`).
The test for one step then runs over all continuations (`alternative_of_pos`).
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Replay Structural

variable {V : Type} {T : ℕ} {K : TokenKernel V} {s : Fin T → V} {g : List V → Bool}

section Rule

variable [Fintype V] [Inhabited V] [Nontrivial V] {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {f : List V → Ω → V}

/-- Let `f` be any sampling rule for the next-token laws `K`. A property of the natural answers that
is certain under every sampling rule holds for `f`, almost surely given the transcript. -/
theorem decoder_sure (rule : IsSampler K T μ f) {P : (List V → V) → Prop} (sure : Sure K s P) :
    ∀ᵐ w ∂ProbabilityTheory.cond (tapeLaw μ T) {w | rollout f [] T w = s}, P (response f w) :=
  sure rule

/-- Let `f` be any sampling rule for the next-token laws `K`, and let the transcript `s` fail. If
some change of step `i` can be forced to succeed, then `i` is a cause under the version `v` in
every refinement at once, almost surely given the transcript. -/
theorem decoder_yes (hK : IsRowStochastic K) (rule : IsSampler K T μ f) (hs : Observed K s)
    (fail : g (List.ofFn s) = false) (i : Fin T) (v : Version)
    (child : Alternative (fun h P => ∀ a, Allowed K s h a → P a) s g i) :
    ∀ᵐ w ∂ProbabilityTheory.cond (tapeLaw μ T) {w | rollout f [] T w = s},
      Fixed v g {i} true (response f w) :=
  decoder_sure (P := Fixed v g {i} true) rule ((joint_single hK hs fail i v).1.mpr child)

/-- For the same rule and transcript, the three tests that exclude a group of at least two steps:
almost surely given the transcript, the group is no minimal cause in any refinement. -/
theorem decoder_no (hK : IsRowStochastic K) (rule : IsSampler K T μ f) (hs : Observed K s)
    (fail : g (List.ofFn s) = false) (C : Finset (Fin T)) (many : 1 < C.card) (v : Version)
    (test : match v with
      | .modified => Force K s g C T [] (C.card - 1)
      | .updated => Force K s g C T [] C.card
      | .original => True) :
    ∀ᵐ w ∂ProbabilityTheory.cond (tapeLaw μ T) {w | rollout f [] T w = s},
      Fixed v g C false (response f w) :=
  decoder_sure (P := Fixed v g C false) rule
    ((joint_verdicts hK hs fail (Finset.card_pos.mp (by omega)) v).2.mpr ⟨many, test⟩)

end Rule

/-- If every token has a positive probability after every history, then every token can come next
after a history that differs from the transcript at step `t`. -/
theorem allowed_of_pos (full : ∀ h a, 0 < K h a) {t : Fin T} {h : List V}
    (off : ∃ a, h[t.val]? = some a ∧ a ≠ s t) (b : V) : Allowed K s h b := by
  refine ⟨full h b, ?_⟩
  rintro i rfl
  obtain ⟨a, here, ne⟩ := off
  simp only [before, List.nil_append, List.getElem?_take, List.getElem?_ofFn, t.isLt, dite_true]
    at here
  split at here
  · exact (ne (Option.some.inj here).symm).elim
  · cases here

/-- If every token has a positive probability after every history, then the test for one step runs
over all continuations of the changed transcript. -/
theorem alternative_of_pos (full : ∀ h a, 0 < K h a) (t : Fin T) :
    Alternative (fun h P => ∀ a, Allowed K s h a → P a) s g t ↔
      Alternative (fun _ P => ∀ a, P a) s g t := by
  have same : ∀ (n : ℕ) (h : List V), (∃ a, h[t.val]? = some a ∧ a ≠ s t) →
      (backward (fun h P => ∀ a, Allowed K s h a → P a) s g {t} n h 0 ↔
        backward (fun _ P => ∀ a, P a) s g {t} n h 0) := by
    intro n
    induction n with
    | zero => exact fun _ _ => Iff.rfl
    | succ n ih =>
      intro h off
      have next (b : V) : ∃ a, (h ++ [b])[t.val]? = some a ∧ a ≠ s t := by
        obtain ⟨a, here, ne⟩ := off
        exact ⟨a, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp here).1, here], ne⟩
      simp only [backward, ih _ (next _), allowed_of_pos full off, true_imp_iff]
  refine exists_congr fun a => and_congr_right fun ne => same _ _ ⟨a, ?_, ne⟩
  simp [before]

/-- The softmax of finite scores gives every token a positive probability. -/
theorem softmax_pos [Fintype V] (z : V → ℝ) (a : V) : 0 < Real.exp (z a) / ∑ b, Real.exp (z b) :=
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨a, Finset.mem_univ a⟩)

end WhichStep.Joint
