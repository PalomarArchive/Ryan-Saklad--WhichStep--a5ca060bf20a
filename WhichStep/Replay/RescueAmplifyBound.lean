module

public import WhichStep.Replay.AmplifiedCoins
public import WhichStep.Replay.RescueAmplifyTests
public import WhichStep.Replay.RescueIncompatibleKernel
public import WhichStep.Replay.WeightedGapAmplify

/-! # A lower bound for all samplers of the repeated graph test

After the shared choice of role each round costs two steps. At the beginning
of the coin phase a missing match for either role costs at least one eighth
in the sum of the two pair means.
-/

@[expose] public section

namespace WhichStep.Replay.Amplify

open MeasureTheory

universe v

variable {n r : ℕ} {E : List (ℕ × ℕ)} {β : ℝ}
  {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
  {f : List (Fin (roleTable n E).tokens) → U → Fin (roleTable n E).tokens}

local notation "M" => roleSize n E

/-- For any noise law and calibrated history sampler the graph gap gives a rescue
bound tending to one sixteenth as the number of rounds increases. -/
theorem lower (pos : 0 < E.length) (ends : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    (hf : IsSampler (table n E r).agent.kernel (2 + 2 * r + M ^ r) μ f)
    (hβ : 0 < β) (leβ : β ≤ 1)
    (bad : ∀ χ : Fin n → Fin 3,
      β * Fintype.card (Fin E.length) ≤ badEdges (firstEnd ends) (secondEnd ends) χ) :
    (1 - (1 - β / 4)^r) / 16 ≤ pairMean μ f (rescues (table n E r).agent.outcome)
      (1 + 2 * r + M ^ r) [recordedToken n E] [newToken n E] := by
  have : Nonempty (Fin E.length) := ⟨⟨0, pos⟩⟩
  have early : ¬ 2 + 2 * r ≤ 1 := by omega
  have nn : ∀ x y, 0 ≤ rescues (table n E r).agent.outcome x y := by
    intro x y
    unfold rescues StateAgent.outcome
    split_ifs <;> norm_num
  rw [show 1 + 2 * r + M ^ r = M ^ r + 2 * r + 1 by omega]
  refine (tests r pos ends).lower hf hβ leβ bad ?_ ?_ (by rw [List.length_singleton]; omega)
    (by rw [List.length_singleton]; omega)
    ⟨fun _ => 0, 0, 0, run_start r pos, replay_start r pos⟩ nn ?_
  · erw [(recorded_start (n := n) (E := E) r).kernel_eq]
    simp only [List.length_singleton, stage_one, ite_eq_right early]
    exact row_bit pos (.inr ⟨rfl, rfl⟩)
  · erw [(new_start (n := n) r pos).kernel_eq]
    simp only [List.length_singleton, stage_one, ite_eq_right early]
    exact row_blank pos one_ne_zero
  · rintro h k ⟨a, b, c, runs, replay⟩ fail
    have missing : ¬ ∀ s, a s = b ∨ a s = c := fun fit => fail ⟨a, b, c, runs, replay, fit⟩
    obtain ⟨s, hs⟩ := not_forall.mp missing
    obtain ⟨_, st⟩ := replay.2.2.2
    exact (price_le pos hf (runs s).2.2 st (runs s).1 replay.1
      (not_or.mp hs).1 (not_or.mp hs).2).trans
      (Finset.single_le_sum (fun _ _ => pairMean_nonneg nn _ _ _) (Finset.mem_univ s))

end WhichStep.Replay.Amplify
