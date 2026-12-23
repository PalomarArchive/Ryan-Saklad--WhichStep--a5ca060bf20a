module

public import WhichStep.Joint.EarlyAccuracy
public import WhichStep.Joint.EarlyBoundStatement
public import WhichStep.Joint.EarlyLabelsSearch
public import WhichStep.Joint.EarlyPass

/-! # Additive error for the minimum over compatible samplers -/

@[expose] public section

namespace WhichStep.Joint.EarlyPass

open EarlySlots EarlyLabels
open scoped Classical

set_option synthInstance.maxSize 4096 in
theorem boundedPass_of_search (search : FiniteSearch) : BoundedPass := by
  intro V _ _ T K hK s hs g fail D r u lt out between after A d I b before bud ε pos sum
    P n δ m M N Q τ
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨hm, hM, hN, hQ, ht, mesh, large, fine, heavy, mass⟩ :=
    accuracy (n := n) (Nat.succ_pos _) hδ
  obtain ⟨charge, p, hfee, best, recover, c, hc, cheap⟩ :=
    schedulePass hK hs fail D r u lt out between after A d I b before bud hm hM hN hδ large fine
  obtain ⟨v, low, ⟨a, ha, upper⟩, pen, codes, least⟩ :=
    search hK P hs hfee hm hM hN hQ ht heavy mass
  obtain ⟨w, hw, le⟩ := recover a ha
  refine ⟨guess_card_pow m M N Q τ P, charge, pen, v, p, w, chargeProgram hN hfee,
    codes, least, best, hw, best.2 hw, ?_, ?_, ?_⟩
  · linarith only [le, upper, show (∑ i ∈ I, b i) ≤ δ from sum]
  · linarith only [low c hc, cheap, mesh, hδ, show (∑ i ∈ I, b i) ≤ δ from sum]
  · unfold δ
    linarith only [pos]

/-- Finite search approximates the attainable minimum at the stated tolerance. -/
theorem boundedPass : BoundedPass := boundedPass_of_search finiteSearch

end WhichStep.Joint.EarlyPass
