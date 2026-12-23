module

public import WhichStep.Joint.NessGroupMaximum
public import WhichStep.Joint.NessOneSamplerStatement

/-! # One sampler for all NESS lists and all groups

The sampler puts the recorded token first at every history. It attains the bound for every list
(`NessMaximum`) and for every group (`NessGroupMaximum`).
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Replay Basic.Sampling

variable {V : Type} [Fintype V] [Inhabited V] [Nontrivial V] {T : ℕ} {K : TokenKernel V}
    {s : Fin T → V} {f : List V → ℝ → V}

/-- A sampler that puts the recorded token first attains the maximum for every list. -/
theorem attainsLists_of_first (hK : IsRowStochastic K) (hf : IsSampler K T uniformRank f)
    (first : ∀ i : Fin T, ∀ h : List V, h.length = i.val →
      ∀ z ∈ Set.Ico (0 : ℝ) (K h (s i)), f h z = s i) : AttainsLists K s f := by
  intro g fail S
  refine ⟨exists_row_minima K s S, fun b minima => ⟨?_, ?_⟩⟩
  · intro Ω inst μ prob d hd ν W M ref fin
    exact ness_rate_le hd fail minima ref fin
  obtain ⟨N, ref, fin, h⟩ := ness_list_refinement g S
  exact ⟨_, _, N, ref, fin, le_antisymm (ness_rate_le hf fail minima ref fin)
    (ness_rate_ge hK hf first fail minima fun u => (h u).1.mpr)⟩

/-- A sampler that puts the recorded token first attains the maximum for every group. -/
theorem attainsGroups_of_first (hK : IsRowStochastic K) (hs : Observed K s)
    (hf : IsSampler K T uniformRank f)
    (first : ∀ i : Fin T, ∀ h : List V, h.length = i.val →
      ∀ z ∈ Set.Ico (0 : ℝ) (K h (s i)), f h z = s i) : AttainsGroups K s f := by
  intro g fail D
  have exists_min := Classical.axiomOfChoice (exists_row_minima K s)
  refine ⟨exists_min, ?_⟩
  intro b minima
  dsimp only
  rw [← priority_rate hK hf first minima]
  constructor
  · intro Ω inst μ prob d hd ν W N ref fin
    refine le_trans (group_clear_le hd hs fail ref fin) ?_
    refine clearChance_le (fun _ _ => keepRate_nonneg) (fun _ _ => keepRate_le_one)
      (fun i A B sub => ?_) _ (Finset.Subset.refl _)
    apply le_trans (keepRate_mono sub)
    rw [priority_rate hK hf first minima]
    exact keepRate_bound hd minima
  · exact group_clear_eq hf hs fail D

/-- One sampler attains the maximum for every list and for every group. -/
theorem one_ness_sampler : OneNessSampler := by
  intro V _ _ _ T K hK s hs
  obtain ⟨f, hf, first⟩ := priority_sampler hK s
  exact ⟨f, hf, attainsLists_of_first hK hf first, attainsGroups_of_first hK hs hf first⟩

end WhichStep.Joint
