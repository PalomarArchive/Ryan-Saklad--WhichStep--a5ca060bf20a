module

public import WhichStep.Joint.Single

/-! # What an open answer guarantees -/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Replay

variable {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V} {s : Fin T → V}

/-- A property that is neither certain nor excluded holds and fails with
positive posterior probability for one compatible implementation. -/
theorem open_cases (hK : IsRowStochastic K) (P : (List V → V) → Prop)
    (yes : ¬ Sure K s P) (no : ¬ Sure K s (fun u => ¬ P u)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (f : List V → Ω → V),
      IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧
      let law := ProbabilityTheory.cond (tapeLaw μ T) {w | rollout f [] T w = s}
      0 < law {w | P (response f w)} ∧ 0 < law {w | ¬ P (response f w)} := by
  classical
  rw [sure_iff hK] at yes no
  push Not at yes no
  obtain ⟨u, valid, np⟩ := yes
  obtain ⟨v, ok, p⟩ := no
  obtain ⟨Ω, inst, μ, f, prob, hf, support⟩ := full_sampler hK T
  refine ⟨Ω, inst, μ, f, prob, hf, ?_, ?_⟩
  · refine (support s v ok).trans_le (measure_mono ?_)
    rintro w (eq : response f w = v)
    change P (response f w)
    rwa [eq]
  · refine (support s u valid).trans_le (measure_mono ?_)
    rintro w (eq : response f w = u)
    change ¬ P (response f w)
    rwa [eq]

/-- The third outcome of the singleton test, before refinement. -/
theorem single_open (hK : IsRowStochastic K) (hs : Observed K s)
    {g : List V → Bool} (fail : g (List.ofFn s) = false) (i : Fin T)
    (possible : Alternative (fun h P => ∃ a, Allowed K s h a ∧ P a) s g i)
    (unforced : ¬ Alternative (fun h P => ∀ a, Allowed K s h a → P a) s g i) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (f : List V → Ω → V),
      IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧
      let law := ProbabilityTheory.cond (tapeLaw μ T) {w | rollout f [] T w = s}
      0 < law {w | SingleCause g i (response f w)} ∧
      0 < law {w | ¬ SingleCause g i (response f w)} :=
  open_cases hK (SingleCause g i) (mt (single_step hK hs fail i).1.mp unforced)
    (fun h => (single_step hK hs fail i).2.mp h possible)

end WhichStep.Joint
