module

public import WhichStep.Joint.PassEnvelope
public import WhichStep.Joint.PassEnvelopeGridStatement
public import WhichStep.Joint.PassGrid

/-! # A grid of envelopes incurs at most twice the mesh in additive error -/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence PassGrid

theorem passEnvelopeGrid : PassEnvelopeGrid := by
  classical
  intro V _ _ T K s r ne m hm f hf
  obtain ⟨valid, bound, upper⟩ := bounds hm hf
  obtain ⟨L, U, least, _, opt, gap⟩ := passEnvelope ne (fits f) area (mark m f) (value f)
    (2 / (m : ℝ)) valid (area_mark_le hm hf) (fun z => bound z _ (valid z)) upper
  refine ⟨card_le m, ⟨L, U, least, opt, gap⟩, ?_⟩
  intro w x lp
  obtain ⟨q, hq, le⟩ := lp.realize (value f) area bound
  exact ⟨_, ⟨q, hq, rfl⟩, le⟩

/-- Transfer a grid estimate to another set of costs. Each cost of the first set is attainable
in the second, and each cost of the second has a lower bound in the first. -/
theorem GridEstimate.transfer {V : Type} [Fintype V] {T : ℕ}
    {K : TokenKernel V} {s : Fin T → V} {r : Fin T} {m : ℕ} {f : (Fin r → V) → V → ℝ → ℝ}
    {A B : Set ℝ} (est : GridEstimate K s r m f A) (sub : A ⊆ B)
    (lower : ∀ b ∈ B, ∃ a ∈ A, a ≤ b) : GridEstimate K s r m f B := by
  obtain ⟨⟨L, U, hL, hU, le⟩, real⟩ := est
  refine ⟨⟨L, U, ⟨sub hL.1, ?_⟩, hU, le⟩, ?_⟩
  · intro b hb
    obtain ⟨a, ha, hab⟩ := lower b hb
    exact (hL.2 ha).trans hab
  · intro w x lp
    obtain ⟨a, ha, le⟩ := real w x lp
    exact ⟨a, sub ha, le⟩

end WhichStep.Joint
