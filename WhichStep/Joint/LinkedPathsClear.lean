module

public import WhichStep.Joint.Family
public import WhichStep.Joint.LinkedPaths
public import WhichStep.Joint.Rates

/-! # Blame under linked noises

At a fixed response table a group passes exactly if some transcript succeeds with all its edited
steps in the group. If it passes, every refinement blames one of its members. If not, one
refinement blames exactly the other steps. So the least chance of blaming the group is the least
chance of a successful path, and the backward pass computes it.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Basic.Sampling (MeasurableFibres)
open Structural Linked

variable {V : Type} [Inhabited V] {T : ℕ} {K : TokenKernel V} {s : Fin T → V}
  {g : List V → Bool}

namespace Linked

/-- For independent steps the two notions of a chance given the run are the same. -/
theorem onRun_eq_onLinkedRun {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : List V → Ω → V) (s : Fin T → V) (E : (List V → V) → Prop) :
    onRun μ f s E = onLinkedRun (tapeLaw μ T) f s E := rfl

section Events

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure (Fin T → Ω)} {f : List V → Ω → V}

/-- A table that gives the recorded answers and the fixed value beyond the horizon. -/
def Factual (s : Fin T → V) (u : List V → V) : Prop :=
  (∀ i, u (before [] s i) = s i) ∧ ∀ h : List V, T ≤ h.length → u h = default

/-- Only the support of the kernel is missing for a legal table, so a kernel without zeros makes
every such table legal. -/
theorem Factual.legal {u : List V → V} (fact : Factual s u) : Legal (fun _ _ => 1) s u :=
  ⟨fun _ _ => ⟨one_pos, fun i e => by rw [e]; exact fact.1 i⟩, fact.2⟩

omit [MeasurableSpace Ω] in
/-- A draw that produces the recorded run gives a table with the recorded answers. -/
theorem factual_of_run {w : Fin T → Ω} (run : rollout f [] T w = s) : Factual s (response f w) :=
  ⟨fun i => (response_at w s i).trans ((rollout_eq_iff _ _ _ _ _).mp run i),
    fun h le => by simp [response, not_lt.mpr le]⟩

variable [IsFiniteMeasure P]

/-- Given the run, only tables with the recorded answers matter. -/
theorem onLinkedRun_mono (fibres : ∀ h, MeasurableFibres (f h)) {E F : (List V → V) → Prop}
    (sub : ∀ u, Factual s u → E u → F u) : onLinkedRun P f s E ≤ onLinkedRun P f s F := by
  have meas := measurableFibres_rollout f fibres [] T s
  rw [onLinkedRun, onLinkedRun, measureReal_cond_eq_div _ meas, measureReal_cond_eq_div _ meas]
  refine div_le_div_of_nonneg_right (measureReal_mono ?_) measureReal_nonneg
  exact fun w hw => ⟨hw.1, sub _ (factual_of_run hw.1) hw.2⟩

/-- Two properties that agree at all tables with the recorded answers have the same chance. -/
theorem onLinkedRun_congr (fibres : ∀ h, MeasurableFibres (f h)) {E F : (List V → V) → Prop}
    (same : ∀ u, Factual s u → (E u ↔ F u)) : onLinkedRun P f s E = onLinkedRun P f s F :=
  le_antisymm (onLinkedRun_mono fibres fun u hu => (same u hu).mp)
    (onLinkedRun_mono fibres fun u hu => (same u hu).mpr)

end Events

/-- Two properties that agree for the recorded answers have the same chances. -/
theorem linkedValues_congr {E F : (List V → V) → Prop} (same : ∀ u, Factual s u → (E u ↔ F u)) :
    linkedValues K s E = linkedValues K s F := by
  ext p
  constructor
  · rintro ⟨Ω, inst, P, f, prob, hP, rfl⟩
    exact ⟨Ω, inst, P, f, prob, hP, (onLinkedRun_congr hP.fibres same).symm⟩
  · rintro ⟨Ω, inst, P, f, prob, hP, rfl⟩
    exact ⟨Ω, inst, P, f, prob, hP, onLinkedRun_congr hP.fibres same⟩

/-! ### The least and the greatest chance of a verdict -/

variable [Fintype V]

/-- The lower mark is at most the upper mark. -/
theorem lower_le_upper (hK : IsRowStochastic K) (s : Fin T → V)
    (Q : (Fin T → V) → (Fin T → V) → Prop) : lower K s Q T [] [] ≤ upper K s Q T [] [] := by
  classical
  obtain ⟨M, hM, low⟩ := exists_lower (s := s) (Q := Q) hK T (h := []) [] (by simp)
  have high := (fails_mass (s := s) (Q := Q) hK T (h := []) [] (by simp) zero_le_one hM).1
  linarith

/-- Some linked sampler attains the lower mark. -/
theorem lower_mem (hK : IsRowStochastic K) (hs : Observed K s)
    (Q : (Fin T → V) → (Fin T → V) → Prop) :
    lower K s Q T [] [] / recordMass K s [] ∈ linkedValues K s (SomePath Q) := by
  rw [linked_paths hK hs Q]
  exact Set.left_mem_Icc.mpr
    (div_le_div_of_nonneg_right (lower_le_upper hK s Q) (recordMass_pos hs []).le)

/-- Every linked sampler gives a successful path at least the chance of the lower mark. -/
theorem lower_le (hK : IsRowStochastic K) (hs : Observed K s)
    {Q : (Fin T → V) → (Fin T → V) → Prop} {p : ℝ} (hp : p ∈ linkedValues K s (SomePath Q)) :
    lower K s Q T [] [] / recordMass K s [] ≤ p := by
  rw [linked_paths hK hs Q] at hp
  exact hp.1

/-- Let a successful path force a verdict in every refinement, and let one refinement give the
verdict only then. The least chance of the verdict is the least chance of a successful path. -/
theorem isLeast_of_forces (hK : IsRowStochastic K) (hs : Observed K s)
    (Q : (Fin T → V) → (Fin T → V) → Prop) {E : Verdict V T}
    (forces : ∀ {ν : Type} {W : ν → Type}
      (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
      Refines (Sum.inl (α := Option (Fin T))) N (model T g) →
        ∀ u, Factual s u → SomePath Q u → E N u)
    (attained : ∃ (ν : Type) (W : ν → Type)
      (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
      Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧
        ∀ u, Factual s u → E N u → SomePath Q u) :
    IsLeast (refinedValues K s g E) (lower K s Q T [] [] / recordMass K s []) := by
  constructor
  · obtain ⟨Ω, inst, P, f, prob, hP, eq⟩ := lower_mem hK hs Q
    obtain ⟨ν, W, N, ref, only⟩ := attained
    refine ⟨Ω, inst, P, f, ν, W, N, prob, hP, ref, ?_⟩
    rw [← eq]
    exact onLinkedRun_congr hP.fibres fun u hu => ⟨only u hu, forces N ref u hu⟩
  · rintro p ⟨Ω, inst, P, f, ν, W, N, prob, hP, ref, rfl⟩
    exact (lower_le hK hs ⟨Ω, inst, P, f, prob, hP, rfl⟩).trans
      (onLinkedRun_mono hP.fibres (forces N ref))

/-- Let a successful path exclude a verdict in every refinement, and let one refinement give the
verdict whenever there is no such path. The greatest chance of the verdict is one minus the least
chance of a successful path. -/
theorem isGreatest_of_excludes (hK : IsRowStochastic K) (hs : Observed K s)
    (Q : (Fin T → V) → (Fin T → V) → Prop) {E : Verdict V T}
    (excludes : ∀ {ν : Type} {W : ν → Type}
      (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
      Refines (Sum.inl (α := Option (Fin T))) N (model T g) →
        ∀ u, Factual s u → E N u → ¬ SomePath Q u)
    (attained : ∃ (ν : Type) (W : ν → Type)
      (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
      Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧
        ∀ u, Factual s u → ¬ SomePath Q u → E N u) :
    IsGreatest (refinedValues K s g E) (1 - lower K s Q T [] [] / recordMass K s []) := by
  classical
  constructor
  · obtain ⟨Ω, inst, P, f, prob, hP, eq⟩ := lower_mem hK hs Q
    obtain ⟨ν, W, N, ref, all⟩ := attained
    refine ⟨Ω, inst, P, f, ν, W, N, prob, hP, ref, ?_⟩
    rw [← eq, ← onLinkedRun_not hP hs]
    exact onLinkedRun_congr hP.fibres fun u hu => ⟨excludes N ref u hu, all u hu⟩
  · rintro p ⟨Ω, inst, P, f, ν, W, N, prob, hP, ref, rfl⟩
    refine (onLinkedRun_mono hP.fibres (excludes N ref)).trans ?_
    rw [onLinkedRun_not hP hs]
    exact sub_le_sub_left (lower_le hK hs ⟨Ω, inst, P, f, prob, hP, rfl⟩) 1

/-! ### Groups, lists and families at a fixed table -/

section Table

omit [Fintype V]

variable {u : List V → V} {ν : Type} {W : ν → Type}
  {N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)}

/-- A group passes exactly if some transcript succeeds with all its edited steps in the group. -/
theorem pass_iff_somePath (fail : g (List.ofFn s) = false) (fact : Factual s u)
    (D : Finset (Fin T)) : Pass g D u ↔ SomePath (Repairs s g D) u :=
  pass_iff_edited fact.legal fail D

/-- Some at most `k` steps of a group pass exactly if some transcript succeeds with at most `k`
edited steps, all of them in the group. -/
theorem within_iff_somePath (fail : g (List.ofFn s) = false) (fact : Factual s u)
    (D : Finset (Fin T)) (k : ℕ) : Within g D k u ↔ SomePath (RepairsWithin s g D k) u := by
  classical
  constructor
  · rintro ⟨C, sub, size, pass⟩
    obtain ⟨x, win, inside⟩ := (pass_iff_somePath fail fact C).mp pass
    refine ⟨x, win, inside.trans (Finset.coe_subset.mpr sub), le_trans ?_ size⟩
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard inside (Finset.finite_toSet C)
  · rintro ⟨x, win, inside, size⟩
    obtain ⟨C, hC⟩ := (Set.toFinite (edits s x (answers u x))).exists_finset_coe
    rw [← hC] at inside size
    rw [Set.ncard_coe_finset] at size
    exact ⟨C, Finset.coe_subset.mp inside, size,
      (pass_iff_somePath fail fact C).mpr ⟨x, win, hC.ge⟩⟩

omit [Inhabited V] in
/-- If a group passes, every refinement blames one of its members. -/
theorem blamed_of_pass (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g))
    (v : Version) {D : Finset (Fin T)} (pass : Pass g D u) : ∃ i ∈ D, i ∈ members N v u := by
  by_contra none
  exact list_excludes ref (members_list N v u) (pass_mono
    (fun i hi => Finset.mem_compl.mpr fun mem => none ⟨i, hi, mem⟩) pass)

omit [Inhabited V] in
/-- If the blamed steps are the list `S`, then `S` is the set of all members of causes. -/
theorem members_eq {S : Finset (Fin T)} {v : Version} (list : BlamedList N S v u) :
    members N v u = S := by
  ext i
  exact ((members_list N v u) i).symm.trans (list i)

omit [Inhabited V] in
/-- One refinement blames members of a group only at the tables where the group passes, under all
three definitions. -/
theorem exists_clearing [Nontrivial V] (g : List V → Bool) (D : Finset (Fin T)) :
    ∃ (ν : Type) (W : ν → Type)
      (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
      Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧
        ∀ (v : Version) (u : List V → V), (∃ i ∈ D, i ∈ members N v u) → Pass g D u := by
  obtain ⟨ν, W, N, ref, lists⟩ := list_refinement g fun _ => Dᶜ
  refine ⟨ν, W, N, ref, fun v u => ?_⟩
  rintro ⟨i, hi, blamed⟩
  by_contra no
  have all := (lists u).mpr (by simpa only [compl_compl] using no)
  rw [members_eq (all v).1] at blamed
  exact Finset.mem_compl.mp blamed hi

end Table

end Linked

/-- **Clearing a group on the recorded run.** The lower mark gives the least chance of blaming some
member of a group, the test for clearing it almost surely, and the greatest chance of a list. -/
theorem linked_clear : LinkedClear := by
  intro V _ _ _ T K hK s hs g fail
  classical
  have forces {ν : Type} {W : ν → Type}
      (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W))
      (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g)) (v : Version)
      (D : Finset (Fin T)) (u : List V → V) (hu : Factual s u)
      (path : SomePath (Repairs s g D) u) : ∃ i ∈ D, i ∈ members N v u :=
    blamed_of_pass ref v ((pass_iff_somePath fail hu D).mpr path)
  have least (v : Version) (D : Finset (Fin T)) :
      IsLeast (refinedValues K s g fun N u => ∃ i ∈ D, i ∈ members N v u)
        (lower K s (Repairs s g D) T [] [] / recordMass K s []) := by
    refine isLeast_of_forces hK hs (Repairs s g D) (fun N ref => forces N ref v D) ?_
    obtain ⟨ν, W, N, ref, only⟩ := exists_clearing g D
    exact ⟨ν, W, N, ref, fun u hu blamed => (pass_iff_somePath fail hu D).mp (only v u blamed)⟩
  have pos := recordMass_pos hs []
  refine ⟨fun v => ⟨least v, fun D => ⟨?_, fun zero => ?_⟩, fun S => ?_⟩, fun D => ?_⟩
  · rintro ⟨Ω, inst, P, f, ν, W, N, prob, hP, ref, clear⟩
    have value : onLinkedRun P f s (fun u => ∃ i ∈ D, i ∈ members N v u) = 0 := by
      rw [onLinkedRun, measureReal_def]
      rw [ae_iff] at clear
      simp only [not_forall, not_not, exists_prop] at clear
      rw [clear, ENNReal.toReal_zero]
    have le := (least v D).2 ⟨Ω, inst, P, f, ν, W, N, prob, hP, ref, value⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, eq⟩ := (least v D).1
    have ge : 0 ≤ lower K s (Repairs s g D) T [] [] / recordMass K s [] := by
      rw [← eq]
      exact measureReal_nonneg
    exact (div_eq_zero_iff.mp (le_antisymm le ge)).resolve_right pos.ne'
  · obtain ⟨Ω, inst, P, f, ν, W, N, prob, hP, ref, value⟩ := (least v D).1
    refine ⟨Ω, inst, P, f, ν, W, N, prob, hP, ref, ?_⟩
    have _ := isProbabilityMeasure_onRun hP hs
    rw [zero, zero_div, onLinkedRun, measureReal_eq_zero_iff] at value
    rw [ae_iff]
    simpa only [not_forall, not_not, exists_prop] using value
  · refine isGreatest_of_excludes hK hs (Repairs s g Sᶜ) (fun N ref u hu eq path => ?_) ?_
    · exact list_excludes ref (eq ▸ members_list N v u) ((pass_iff_somePath fail hu Sᶜ).mpr path)
    · obtain ⟨ν, W, N, ref, lists⟩ := list_refinement g fun _ => S
      refine ⟨ν, W, N, ref, fun u hu none => ?_⟩
      rw [← pass_iff_somePath fail hu Sᶜ] at none
      exact members_eq ((lists u).mpr none v).1
  · obtain ⟨Ω, inst, P, f, prob, hP, eq⟩ := lower_mem hK hs (Repairs s g D)
    obtain ⟨ν, W, N, ref, only⟩ := exists_clearing g D
    refine ⟨Ω, inst, P, f, ν, W, N, prob, hP, ref, fun v => ?_⟩
    rw [← eq]
    exact onLinkedRun_congr hP.fibres fun u hu =>
      ⟨fun blamed => (pass_iff_somePath fail hu D).mp (only v u blamed), forces N ref v D u hu⟩

/-- The range of the chance that a group passes within a budget. -/
theorem linked_budget : LinkedBudget := by
  intro V _ _ T K hK s hs g fail D k
  rw [← linked_paths hK hs]
  exact linkedValues_congr fun u hu => within_iff_somePath fail hu D k

/-- The greatest chance that a prescribed family is the family of all causes with an old step. -/
theorem linked_family : LinkedFamily := by
  intro V _ _ _ T K hK s hs g fail v F proper eligible
  obtain ⟨must, ν, W, N, ref, realizes⟩ := family_range v g (fun _ => F) fun _ => proper
  have rule {u : List V → V} (hu : Factual s u) :
      FamilyRule v g F u ↔ ¬ SomePath (Violates v s g F) u := by
    rw [← family_edits_iff hu.legal fail]
    refine ⟨?_, fun none => ⟨eligible, fun x win => by_contra fun no => none ⟨x, win, no⟩⟩⟩
    rintro ⟨_, test⟩ ⟨x, win, no⟩
    exact no (test x win)
  refine isGreatest_of_excludes hK hs (Violates v s g F)
    (fun N' ref' u hu has => (rule hu).mp (must _ _ N' ref' u has)) ?_
  exact ⟨ν, W, N, ref, fun u hu none => (realizes u).mpr ((rule hu).mpr none)⟩

end WhichStep.Joint
