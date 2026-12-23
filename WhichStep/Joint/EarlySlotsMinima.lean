module

public import WhichStep.Joint.EarlySlots
public import WhichStep.Joint.EarlySlotsMinimaStatement

/-! # Attainment and comparison of the grid and schedule minima -/

@[expose] public section

namespace WhichStep.Joint.EarlySlots

open Basic.Probability
open Basic.Decision (isCompact_setOf_isProbVec)

variable {X G : Type} [Fintype X] [DecidableEq X] [Fintype G] [DecidableEq G]
  {A : X → Set (G → ℝ)}

/-- Independent grid assignments suffice for nonemptiness of the feasible set. -/
theorem admits_nonempty (ne : ∀ x, (A x).Nonempty) (law : ∀ x, ∀ π ∈ A x, IsProbVec π) :
    {q | Admits A q}.Nonempty := by
  choose π mem using ne
  have hp (x) := law x _ (mem x)
  refine ⟨tensor π, isProbVec_tensor hp, fun x => ?_⟩
  rw [pushMass_eval_tensor_of_normalized π x (fun j _ => (hp j).sum_eq_one)]
  exact mem x

/-- Compactness does not require convexity of the grid marginal sets. -/
theorem admits_compact (comp : ∀ x, IsCompact (A x)) :
    IsCompact {q | Admits A q} := by
  refine isCompact_setOf_isProbVec.inter_right
    (t := {q | ∀ x, pushMass (fun y : X → G => y x) q ∈ A x}) ?_
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun x => (comp x).isClosed.preimage ?_
  refine continuous_pi fun g => continuous_finsetSum _ fun y _ => ?_
  by_cases h : y x = g
  · simp only [ite_eq_left h]
    exact continuous_apply y
  simp only [ite_eq_right h]
  exact continuous_const

theorem scheduleMinima : ScheduleMinima := by
  intro X G Z _ _ _ _ _ M N n δ hM hN pos large fine A ne comp law P p_ne p_comp p_law
    S C small range agree d hd
  have q_ne := admits_nonempty ne law
  have cont : Continuous (fun a : (Z → ℝ) × ((X → G) → ℝ) => vectorCost a.1 C a.2) := by
    unfold vectorCost
    fun_prop
  obtain ⟨⟨p, q⟩, ⟨hp, hq⟩, least⟩ :=
    (p_comp.prod (admits_compact comp)).exists_isMinOn (p_ne.prod q_ne) cont.continuousOn
  have one (σ : Fin M → X → G) :
      ∃ w ∈ P, IsMinOn (fun w => slotCost w S C d σ) P w := by
    refine p_comp.exists_isMinOn p_ne (Continuous.continuousOn ?_)
    unfold slotCost
    fun_prop
  choose w hw best using one
  have : Nonempty (X → G) := hq.1.nonempty
  obtain ⟨σ, opt⟩ := Finite.exists_min (fun σ => slotCost (w σ) S C d σ)
  have optimal (p' : Z → ℝ) (hp' : p' ∈ P) (σ') :
      slotCost (w σ) S C d σ ≤ slotCost p' S C d σ' := (opt σ').trans (best σ' hp')
  refine ⟨vectorCost p C q, slotCost (w σ) S C d σ,
    ⟨⟨p, hp, q, hq, rfl⟩, ?_⟩, ⟨⟨w σ, hw σ, σ, rfl⟩, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨p', hp', q', hq', rfl⟩
    exact least (show (p', q') ∈ P ×ˢ {q | Admits A q} from ⟨hp', hq'⟩)
  · rintro _ ⟨p', hp', σ', rfl⟩
    exact optimal p' hp' σ'
  · obtain ⟨q', hq', cost⟩ := hd.realize hM hN law S C range agree σ
    exact (least (show (w σ, q') ∈ P ×ˢ {q | Admits A q} from ⟨hw σ, hq'⟩)).trans
      (cost _ (p_law _ (hw σ)))
  · obtain ⟨σ', cost⟩ := hd.schedule hM hN pos large fine S C small (p_law _ hp) hq
    exact (optimal p hp σ').trans cost

end WhichStep.Joint.EarlySlots
