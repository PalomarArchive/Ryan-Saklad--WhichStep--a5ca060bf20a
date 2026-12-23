module

public import WhichStep.Replay.LongRunsNPHardStatement
public import WhichStep.Replay.RoleColouring

/-! # The least probability of incompatible colour claims

For a graph with `k > 0` edges and at least two available colours, `roleColouringMinimum`
proves the exact minimum `b / (4 k)`, where `b` is the least number of edges with equally
coloured ends. A sampler with finite noise attains it.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory

universe u v

/-! ### The statement about the claims alone -/

/-- **The least chance that claims about a colouring in two roles do not fit.** -/
theorem roleColouringMinimum : RoleColouringMinimum.{u, v} := by
  intro n c E _ _ _ first second two
  refine ⟨isRowStochastic_roleKernel two, ?_⟩
  have _ : Nonempty (Fin c) := ⟨⟨0, by omega⟩⟩
  obtain ⟨b, ⟨χ, hχ⟩, least⟩ : ∃ b, IsLeast (Set.range (badEdges (q := c) first second)) b :=
    ⟨_, Nat.sInf_mem (Set.range_nonempty _), fun _ mem => Nat.sInf_le mem⟩
  refine ⟨b, ⟨⟨χ, hχ⟩, least⟩, ?_, fun hf => le_misfit hf fun χ' => least ⟨χ', rfl⟩⟩
  let _ : MeasurableSpace (RoleNoise c E) := ⊤
  have _ : MeasurableSingletonClass (RoleNoise c E) := ⟨fun _ => trivial⟩
  obtain ⟨ψ, hψ⟩ := exists_testColours two first second χ
  exact ⟨RoleNoise c E, inferInstance, roleLaw c E, roleSampler first second χ ψ, inferInstance,
    inferInstance, isSampler_roleSampler, by rw [misfit_roleSampler hψ, hχ]⟩

end WhichStep.Replay
