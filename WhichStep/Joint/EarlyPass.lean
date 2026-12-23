module

public import WhichStep.Joint.EarlyPassStatement
public import WhichStep.Joint.EarlyProfilesPass
public import WhichStep.Joint.EarlySlotsGrid

/-! # Error of the schedule problem at the actual conditional minimum -/

@[expose] public section

namespace WhichStep.Joint.EarlyPass

open Basic.Probability
open EarlyDefaults EarlySlots
open scoped Classical

theorem schedulePass_of_grid (grid : GridSchedules) : SchedulePass := by
  intro V _ _ T K hK s hs g fail D r u lt out between after A d I ε before bud P n m M N δ
    hm hM hN pos large fine
  obtain ⟨b, hb⟩ := exists_posteriorRow hK hs
  obtain ⟨fee, hf, sched⟩ := grid (Z := (i : Fin T) → StepRow V i)
    (K := K) (s := s) (r := r) ⟨b r, hb r⟩ hm hM hN pos large fine P.group
    (EarlyProfiles.profile K s g D r u) (fun _ _ ne => P.disjoint_groups ne)
    (EarlyProfiles.profile_valid hK hs)
  obtain ⟨⟨p, v, best, opt, bound⟩, recover⟩ := earlyDefaultPass hK hs fail D A d I ε bud
  refine ⟨fee, p, hf, best, ?_, ?_⟩
  · rintro _ ⟨q, hq, σ, rfl⟩
    obtain ⟨a, ha, le⟩ := (sched P.selected P.selected_bound (tensor q)
      (isProbVec_tensor fun i => (hq i).law)).1 σ
    obtain ⟨x, hx, eq⟩ := EarlyProfiles.realize_rowCost (g := g) hK hs lt out between
      after before hq (EarlyProfiles.groups_allowed hs hq) ha
    obtain ⟨w, hw, cheap⟩ := recover _ ⟨x, hx, eq⟩
    exact ⟨w, hw, cheap.trans (add_le_add_left le _)⟩
  · obtain ⟨q, hq, eq⟩ := opt.1
    obtain ⟨σ, cheap⟩ := (sched P.selected P.selected_bound (tensor q)
      (isProbVec_tensor fun i => (hq i).law)).2 (q r) (hq r)
    have le := EarlyProfiles.rowCost_le_wins (A := A) (d := d) (g := g) hK hs lt out
      between after before hq (EarlyProfiles.groups_allowed hs hq)
    refine ⟨_, ⟨q, hq, σ, rfl⟩, cheap.trans ?_⟩
    apply add_le_add_left
    apply add_le_add_left
    exact le.trans (eq.le.trans (by linarith [(abs_le.mp bound).1]))

/-- The pass bound with the transfer and rounding proofs supplied. -/
theorem schedulePass : SchedulePass := schedulePass_of_grid gridSchedules

end WhichStep.Joint.EarlyPass
