module

public import WhichStep.Joint.FamilyStatement
public import WhichStep.Joint.Refinements

/-! # Every requested family obeys the old passing constraints -/

@[expose] public section

namespace WhichStep.Joint

open Structural

variable {V : Type} {T : ℕ} {g : List V → Bool} {v : Version} {F : Family T} {u : List V → V}

theorem agent_bound (g : List V → Bool) : ∀ i, (model T g).rank i < T + 1 := by
  rintro (_ | i)
  · exact Nat.lt_succ_self _
  · exact i.isLt.trans (Nat.lt_succ_self _)

variable {ν : Type} {W : ν → Type}
    {N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)}
    {C : Finset (Fin T)}

private theorem extract_single (i : Fin T)
    (eq : (fun k : Option (Fin T) ⊕ ν => k = .inl (some i)) = old (group C)) :
    C = {i} := by
  ext j
  simp only [Finset.mem_singleton]
  exact (iff_of_eq (congrFun (old_single.mp eq.symm) (some j))).trans ⟨Option.some.inj, congrArg some⟩

theorem HasFamily.eligible (actual : HasFamily N v F u) (antichain : ProperFamily F) :
    Eligible v F := by
  intro e D hD
  subst v
  obtain ⟨i, hi⟩ := antichain.1 D hD
  have hit : old (ν := ν) (group D) (.inl (some i)) := ⟨some i, hi, rfl⟩
  have c := (actual _ ⟨i, hit⟩).mpr ⟨D, hD, rfl⟩
  obtain ⟨x, h⟩ := original_cause_single c
  have ex : Sum.inl (β := ν) (some i) = x := (iff_of_eq (congrFun h _)).mp hit
  subst x
  exact ⟨i, extract_single i h.symm⟩

private theorem original_cover
    (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g))
    (actual : HasFamily N .original F u) (p : Pass g C u) : Covers .original F C := by
  obtain ⟨j, hj, G, c, hG⟩ := someone_blamed (W := Sum.elim (Value V) W)
    (e := Sum.inl (α := Option (Fin T))) inl_inj N (model T g) ref (model_total g)
    .original u (y := none) (G := group C) (fun h => h) p
  cases j with
  | none => exact False.elim hj
  | some i =>
    obtain ⟨x, eq⟩ := original_cause_single c
    have hx : Sum.inl (β := ν) (some i) = x := (iff_of_eq (congrFun eq _)).mp hG
    subst x
    obtain ⟨D, mem, ed⟩ := (actual G ⟨i, hG⟩).mp c
    have single := extract_single i (eq.symm.trans ed)
    exact ⟨D, mem, single ▸ Finset.singleton_subset_iff.mpr hj, .inr ⟨i, single⟩⟩

private theorem updated_cover
    (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g))
    (actual : HasFamily N .updated F u) (p : Pass g C u) : Covers .updated F C := by
  obtain ⟨j, hj, c⟩ := updated_single_blamed (W := Sum.elim (Value V) W)
    (e := Sum.inl (α := Option (Fin T))) inl_inj N (model T g) ref (model_total g)
    u (y := none) (C := group C) (fun h => h) p
  cases j with
  | none => exact False.elim hj
  | some i =>
    obtain ⟨D, mem, ed⟩ := (actual (fun k => k = .inl (some i)) ⟨i, rfl⟩).mp c
    have single := extract_single i ed
    exact ⟨D, mem, single ▸ Finset.singleton_subset_iff.mpr hj, .inr ⟨i, single⟩⟩

private theorem modified_cover
    (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g))
    (actual : HasFamily N .modified F u) (p : Pass g C u) : Covers .modified F C := by
  obtain ⟨D, sub, c⟩ := minimal_inside (W := Sum.elim (Value V) W)
    (e := Sum.inl (α := Option (Fin T))) N (model T g).rank (model_total g) (agent_bound g)
    u (Keeps N u (.inl none)) rfl (group C)
    (passes_persists (W := Sum.elim (Value V) W)
      (e := Sum.inl (α := Option (Fin T))) inl_inj N (model T g) ref u none (group C) p)
  have hy : ¬ old (ν := ν) D (.inl none) := by
    rintro ⟨j, hj, e⟩
    exact sub none (Sum.inl.inj e ▸ hj)
  have cause := (modified_cause_iff N u _ _).mpr ⟨hy, c⟩
  obtain ⟨_, ⟨(_ | i), hi, _⟩, _⟩ := Version.member cause.2.1 hy
  · exact False.elim (sub none hi)
  obtain ⟨E, mem, eq⟩ := (actual _ ⟨i, some i, hi, rfl⟩).mp cause
  refine ⟨E, mem, ?_, .inl rfl⟩
  intro j hj
  obtain ⟨k, hk, e⟩ := (iff_of_eq (congrFun eq (.inl (some j)))).mpr ⟨some j, hj, rfl⟩
  exact sub (some j) (Sum.inl.inj e ▸ hk)

theorem HasFamily.rule (actual : HasFamily N v F u) (antichain : ProperFamily F)
    (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g)) : FamilyRule v g F u := by
  refine ⟨actual.eligible antichain, fun D pass => ?_⟩
  cases v with
  | original => exact original_cover ref actual pass
  | updated => exact updated_cover ref actual pass
  | modified => exact modified_cover ref actual pass

end WhichStep.Joint
