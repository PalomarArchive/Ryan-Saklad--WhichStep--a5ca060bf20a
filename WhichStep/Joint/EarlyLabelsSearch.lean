module

public import WhichStep.Joint.EarlyComponentsUpper
public import WhichStep.Joint.EarlyLabelsCount
public import WhichStep.Joint.EarlyLabelsLower
public import WhichStep.Joint.EarlyLabelsSearchStatement

/-! # The finite minimum and its relation to full posterior schedules -/

@[expose] public section

namespace WhichStep.Joint.EarlyLabels

open EarlySlots EarlyComponents PassGrid
open scoped Classical

theorem finiteSearch : FiniteSearch := by
  intro V _ _ T K hK P hs m M N Q τ δ A d hd hm hM hN hQ ht n L small fine
  obtain ⟨pen, codes, _⟩ := codeLabels hd hN (Function.Embedding.subtype (· ∈ P.sites)) P.tag
  have upper {c} (hc : c ∈ EarlyPass.scores K P d) :
      ∃ v ∈ guessScores K P d pen Q τ, v ≤ c :=
    guess_upper hK P hs hd hm hM hN hQ ht codes hc
  have nonempty : (guessScores K P d pen Q τ).Nonempty := by
    obtain ⟨q, hq⟩ := exists_posteriorRow hK hs
    let σ : Fin M → Group V T → Grid m := fun _ _ => ⟨fun _ => 0, monotone_const⟩
    obtain ⟨v, hv, _⟩ := upper ⟨q, hq, σ, rfl⟩
    exact ⟨v, hv⟩
  obtain ⟨v, least⟩ := guessScores_min nonempty
  refine ⟨v, ?_, ?_, pen, codes, least⟩
  · intro c hc
    obtain ⟨w, hw, wc⟩ := upper hc
    exact (least.2 hw).trans wc
  · obtain ⟨g, hg, rfl⟩ := least.1
    exact guess_lower hK P hs hd hm hM hN ht codes g hg small fine

end WhichStep.Joint.EarlyLabels
