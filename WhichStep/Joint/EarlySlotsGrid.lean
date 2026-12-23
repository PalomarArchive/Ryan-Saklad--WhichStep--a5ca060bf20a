module

public import WhichStep.Joint.EarlyGridTransfer
public import WhichStep.Joint.EarlySlots
public import WhichStep.Joint.EarlySlotsGridStatement

/-! # Composition of the shared grid and finite schedule estimates -/

@[expose] public section

namespace WhichStep.Joint.EarlySlots

open EarlyGrid
open Classical

theorem gridSchedules_of_transfers (bridge : Transfers) : GridSchedules := by
  intro X Z V _ _ _ _ _ _ T K s r m M N n δ ne hm hM hN pos large fine B f disj hf
  obtain ⟨d, hd, slots⟩ := commonSchedules (Z := Z) hM hN pos large fine (feasible K s r m B f)
    (feasible_nonempty (B := B) hm hf ne) (feasible_compact K s r m B f)
    (feasible_law K s r m B f)
  refine ⟨d, hd, ?_⟩
  intro S small p hp
  obtain ⟨fix, sample⟩ := slots S (cost m S) small (cost_range hm S) (cost_congr m S)
  obtain ⟨up, low⟩ := bridge (K := K) (s := s) hm hf disj S
  constructor
  · intro σ
    obtain ⟨w, hw, bound⟩ := fix σ
    obtain ⟨q, hq, cheap⟩ := low w hw p hp
    exact ⟨q, hq, cheap.trans (bound p hp)⟩
  · intro q hq
    obtain ⟨w, hw, bound⟩ := up q hq
    obtain ⟨σ, cheap⟩ := sample p hp w hw
    exact ⟨σ, cheap.trans (add_le_add_left (bound p hp) _)⟩

theorem gridSchedules : GridSchedules := gridSchedules_of_transfers EarlyGrid.transfers

end WhichStep.Joint.EarlySlots
