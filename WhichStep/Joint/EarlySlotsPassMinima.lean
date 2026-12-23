module

public import WhichStep.Joint.EarlyGridTransfer
public import WhichStep.Joint.EarlyProfilesPass
public import WhichStep.Joint.EarlySlotsMinima
public import WhichStep.Joint.EarlySlotsPassMinimaStatement

/-! # Attainment and comparison at the frozen early history tree -/

@[expose] public section

namespace WhichStep.Joint.EarlySlots

open Basic.Probability
open EarlyDefaults PassGrid EarlyGrid
open scoped Classical

theorem frozenMinima : FrozenMinima := by
  intro V _ _ T K hK s hs g D r u lt out between after A d I before P n m M N δ hm hM hN
    pos large fine F fee hf
  let B := wins s g D A d I
  obtain ⟨a, ha, best⟩ := EarlyDefaults.least hK hs B
  let Q : Set ((i : Fin T) → StepRow V i → ℝ) := {q | ∀ i, PosteriorRow K s i (q i)}
  have comp : IsCompact Q := by
    have eq : Q = Set.univ.pi fun i => {q | PosteriorRow K s i q} := by
      ext q
      simp [Q]
    rw [eq]
    exact isCompact_univ_pi fun _ => isCompact_posteriorRow
  have cont : Continuous (tensor (V := fun i : Fin T => StepRow V i)) := by
    refine continuous_pi fun z => ?_
    unfold tensor
    fun_prop
  have prob : ∀ p ∈ tensor '' Q, IsProbVec p := by
    rintro _ ⟨q, hq, rfl⟩
    exact isProbVec_tensor fun i => (hq i).law
  let f := EarlyProfiles.profile K s g D r u
  have valid (h b) : IsProfile (f h b) := EarlyProfiles.profile_valid hK hs h b
  have disj : Pairwise (fun x y => Disjoint (P.group x) (P.group y)) :=
    fun _ _ ne => P.disjoint_groups ne
  obtain ⟨W, W', gw, slot, lower, upper⟩ := scheduleMinima hM hN pos large fine F
    (feasible_nonempty (B := P.group) hm valid ⟨a r, ha r⟩)
    (feasible_compact K s r m P.group f) (feasible_law K s r m P.group f)
    (tensor '' Q) ⟨_, a, ha, rfl⟩ (comp.image cont) prob P.selected (cost m P.selected)
    P.selected_bound (cost_range hm P.selected) (cost_congr m P.selected) fee hf
  obtain ⟨_, ⟨q, hq, rfl⟩, w, hw, eq⟩ := gw.1
  obtain ⟨_, ⟨b, hb, rfl⟩, σ, hσ⟩ := slot.1
  refine ⟨eventMass (tensor a) B, W, W', ⟨⟨a, ha, rfl⟩, ?_⟩, ⟨⟨q, hq, w, hw, eq⟩, ?_⟩,
    ⟨⟨b, hb, σ, hσ⟩, ?_⟩, ?_, ?_, lower, upper⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact best y hy
  · rintro _ ⟨y, hy, w', hw', rfl⟩
    exact gw.2 ⟨_, ⟨y, hy, rfl⟩, w', hw', rfl⟩
  · rintro _ ⟨y, hy, τ, rfl⟩
    exact slot.2 ⟨_, ⟨y, hy, rfl⟩, τ, rfl⟩
  · obtain ⟨z, hz, le⟩ := EarlyGrid.lower hm valid disj P.selected hw (tensor q)
      (prob _ ⟨q, hq, rfl⟩)
    obtain ⟨y, hy, same⟩ := EarlyProfiles.realize_rowCost (g := g) hK hs lt out between
      after before hq (EarlyProfiles.groups_allowed hs hq) hz
    exact ((best _ hy).trans_eq same).trans (le.trans_eq eq)
  · obtain ⟨y, hy, le⟩ := EarlyGrid.upper hm valid P.group P.selected (ha r)
    have small := EarlyProfiles.rowCost_le_wins (A := A) (d := d) (g := g) hK hs lt
      out between after before ha (EarlyProfiles.groups_allowed hs ha)
    exact (gw.2 ⟨_, ⟨a, ha, rfl⟩, y, hy, rfl⟩).trans
      ((le _ (prob _ ⟨a, ha, rfl⟩)).trans (add_le_add_left small _))

end WhichStep.Joint.EarlySlots
