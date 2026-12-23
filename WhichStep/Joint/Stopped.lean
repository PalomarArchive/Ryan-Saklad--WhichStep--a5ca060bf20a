module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import WhichStep.Joint.StoppedStatement

/-! # Compactness of table laws with prescribed countable marginals

Each history has a tight distribution fixed by the kernel. Splitting an error budget
over the countably many histories gives joint tightness, without any stopping tail bound.
Finite tests concern clopen events. Apply compactness and continuity from below.
-/

@[expose] public section

namespace WhichStep.Joint.Stopped

open MeasureTheory Set Basic.Sequence
open scoped ENNReal Topology

variable {V : Type}

private theorem passes_mono (s : Query V) {A B : Set (Query V)} (le : A ⊆ B) :
    passes s A ⊆ passes s B := inter_subset_inter_right _ (biUnion_mono le fun _ _ => subset_rfl)

variable [TopologicalSpace V] [DiscreteTopology V]

private theorem cell (h : List V) (a : V) : IsClopen {u : List V → V | u h = a} :=
  IsClopen.preimage ⟨isClosed_singleton, isOpen_discrete _⟩ (continuous_apply h)

private theorem clopen_agrees (q : Query V) : IsClopen (agrees q) := by
  simp only [agrees, ofPred_forall]
  exact q.finite_toSet.isClopen_biInter fun p _ => cell _ _

variable [Countable V] [MeasurableSpace V] [BorelSpace V]

private theorem clopen_mass {E : Set (List V → V)} (h : IsClopen E) :
    Continuous fun μ : ProbabilityMeasure (List V → V) => (μ : Measure (List V → V)).real E := by
  simp_rw [ProbabilityMeasure.measureReal_eq_coe_coeFn]
  apply NNReal.continuous_coe.comp
  refine continuous_iff_continuousAt.mpr fun μ => ?_
  exact ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto
    (Filter.tendsto_id (α := ProbabilityMeasure (List V → V))) h

private theorem closed_fits (K : TokenKernel V) (s : Query V) (b : ℝ)
    (D : Set (Query V × Query V)) : IsClosed {μ | fits K s b D μ} := by
  simp only [fits, factors, ofPred_and, ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun h => isClosed_iInter fun a =>
      isClosed_eq (clopen_mass (cell h a)) continuous_const
  · exact isClosed_eq (clopen_mass (clopen_agrees _)) continuous_const
  · refine isClosed_iInter fun d => isClosed_iInter fun _ => ?_
    exact isClosed_eq (clopen_mass ((clopen_agrees _).inter (clopen_agrees _)))
      ((clopen_mass (clopen_agrees _)).mul (clopen_mass (clopen_agrees _)))

private theorem compact_fits (K : TokenKernel V) (s : Query V) (b : ℝ)
    (D : Set (Query V × Query V)) (P : ProbabilityMeasure (List V → V))
    (hp : fits K s b D P) : IsCompact {μ | fits K s b D μ} := by
  rw [← (closed_fits K s b D).closure_eq]
  apply isCompact_closure_of_isTightMeasureSet
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε pos
  obtain ⟨δ, dpos, small⟩ := ENNReal.exists_pos_sum_of_countable' pos.ne' (List V)
  let f := fun (h : List V) (u : List V → V) => u h
  have mf (h) : Measurable (f h) := measurable_pi_apply h
  have per (h : List V) : ∃ A : Set V, IsCompact A ∧
      (P : Measure (List V → V)).map (f h) Aᶜ ≤ δ h := by
    have tight : IsTightMeasureSet {(P : Measure (List V → V)).map (f h)} :=
      isTightMeasureSet_singleton_of_innerRegular
    obtain ⟨A, comp, ok⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp tight _ (dpos h)
    exact ⟨A, comp, ok _ rfl⟩
  choose A comp ok using per
  refine ⟨univ.pi A, isCompact_univ_pi comp, ?_⟩
  rintro _ ⟨μ, fit, rfl⟩
  have sub : (univ.pi A)ᶜ ⊆ ⋃ h, (f h) ⁻¹' (A h)ᶜ := by
    intro u hu
    by_contra miss
    exact hu fun h _ => by_contra fun no => miss (mem_iUnion.mpr ⟨h, no⟩)
  refine (measure_mono sub).trans ((measure_iUnion_le _).trans
    ((tsum_le_tsum fun h => ?_).trans small.le))
  have same : (μ : Measure (List V → V)).map (f h) = (P : Measure (List V → V)).map (f h) := by
    apply Measure.ext_of_singleton
    intro a
    rw [Measure.map_apply (mf h) (measurableSet_singleton _),
      Measure.map_apply (mf h) (measurableSet_singleton _), ← measureReal_eq_measureReal_iff]
    exact (fit.1 h a).trans (hp.1 h a).symm
  rw [← Measure.map_apply (mf h) (comp h).isClosed.measurableSet.compl, same]
  exact ok h

private theorem continuous_test {A : Set (Query V)} (fin : A.Finite) (s : Query V) :
    Continuous fun μ : ProbabilityMeasure (List V → V) =>
      (μ : Measure (List V → V)) (passes s A) := by
  have cl : IsClopen (passes s A) :=
    (clopen_agrees s).inter (fin.isClopen_biUnion fun q _ => clopen_agrees q)
  refine continuous_iff_continuousAt.mpr fun μ => ?_
  exact ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (Filter.tendsto_id (α := ProbabilityMeasure (List V → V))) (by simp [cl])

private theorem closed_test {A : Set (Query V)} (fin : A.Finite) (s : Query V) (c : ℝ≥0∞) :
    IsClosed {μ : ProbabilityMeasure (List V → V) |
      (μ : Measure (List V → V)) (passes s A) ≤ c} :=
  isClosed_le (continuous_test fin s) continuous_const

/-- The finite tests work for every countable discrete token set. Neither the length
of the witnesses nor the time at which they stop needs a uniform bound. -/
theorem stoppedPass : StoppedPass := by
  classical
  intro V _ _ _ K s b D W c
  let _ : TopologicalSpace V := ⊥
  have : DiscreteTopology V := ⟨rfl⟩
  constructor
  · rintro ⟨μ, fit, bound⟩ A sub _ B le _
    exact ⟨μ, ⟨fit.1, fit.2.1, fun d hd => fit.2.2 d (le hd)⟩,
      (measure_mono (passes_mono s sub)).trans bound⟩
  intro test
  let I := Finset W × Finset D
  let a := fun i : I => Subtype.val '' (i.1 : Set W)
  let d := fun i : I => Subtype.val '' (i.2 : Set D)
  let family := fun i : I => {μ | fits K s b (d i) μ} ∩
    {μ | (μ : Measure (List V → V)) (passes s (a i)) ≤ c}
  have closed (i) : IsClosed (family i) :=
    (closed_fits _ _ _ _).inter (closed_test (i.1.finite_toSet.image _) _ _)
  have ne (i : I) : (family i).Nonempty := by
    obtain ⟨μ, f, ok⟩ := test (a i) (by rintro _ ⟨p, -, rfl⟩; exact p.property)
      (i.1.finite_toSet.image _) (d i) (by rintro _ ⟨p, -, rfl⟩; exact p.property)
      (i.2.finite_toSet.image _)
    exact ⟨μ, f, ok⟩
  have comp (i) : IsCompact (family i) := by
    obtain ⟨μ, f, _⟩ := ne i
    exact (compact_fits K s b (d i) μ f).inter_right (closed_test (i.1.finite_toSet.image _) _ _)
  have anti {i j : I} (le : i ≤ j) : family j ⊆ family i := by
    rintro μ ⟨fit, bound⟩
    have A : a i ⊆ a j := image_mono (Finset.coe_subset.mpr le.1)
    have B : d i ⊆ d j := image_mono (Finset.coe_subset.mpr le.2)
    exact ⟨⟨fit.1, fit.2.1, fun x hx => fit.2.2 x (B hx)⟩,
      (measure_mono (passes_mono s A)).trans bound⟩
  have dir : Directed (· ⊇ ·) family :=
    fun i j => ⟨i ⊔ j, anti le_sup_left, anti le_sup_right⟩
  obtain ⟨μ, all⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    family dir ne comp closed
  have all' := mem_iInter.mp all
  have f : fits K s b (d (∅, ∅)) μ := (all' (∅, ∅)).1
  refine ⟨μ, ⟨f.1, f.2.1, fun x hx => ?_⟩, ?_⟩
  · exact (all' (∅, {⟨x, hx⟩})).1.2.2 x ⟨⟨x, hx⟩, Finset.mem_singleton_self _, rfl⟩
  · let events := fun F : Finset W => passes s (a (F, ∅))
    have mono : Monotone events :=
      fun _ _ le => passes_mono _ (image_mono (Finset.coe_subset.mpr le))
    have sub : passes s W ⊆ ⋃ F, events F := by
      rintro u ⟨hs, hw⟩
      obtain ⟨p, hp, ok⟩ := mem_iUnion₂.mp hw
      exact mem_iUnion.mpr ⟨{⟨p, hp⟩}, hs, mem_iUnion₂.mpr
        ⟨p, ⟨⟨p, hp⟩, Finset.mem_singleton_self _, rfl⟩, ok⟩⟩
    apply (measure_mono sub).trans
    rw [mono.directed_le.measure_iUnion]
    exact iSup_le fun F => (all' (F, ∅)).2

/-- Finite tests determine the attained lower endpoint even for unbounded stopping times. -/
theorem stoppedMinimum : StoppedMinimum := by
  intro V _ _ _ K s b D W feasible
  let _ : TopologicalSpace V := ⊥
  have : DiscreteTopology V := ⟨rfl⟩
  let c := ⨆ A ⊆ W, ⨆ (_ : A.Finite), ⨆ B ⊆ D, ⨆ (_ : B.Finite), sInf (masses K s b B A)
  have lb : c ∈ lowerBounds (masses K s b D W) := by
    rintro _ ⟨μ, fit, rfl⟩
    refine iSup_le fun A => iSup_le fun sub => iSup_le fun _ =>
      iSup_le fun B => iSup_le fun le => iSup_le fun _ => ?_
    have good : fits K s b B μ := ⟨fit.1, fit.2.1, fun d hd => fit.2.2 d (le hd)⟩
    exact (sInf_le (mem_image_of_mem _ good)).trans (measure_mono (passes_mono _ sub))
  have test := (stoppedPass K s b D W c).mpr
  obtain ⟨P, hp⟩ := feasible
  suffices ∃ μ, fits K s b D μ ∧ (μ : Measure (List V → V)) (passes s W) ≤ c by
    obtain ⟨μ, f, ok⟩ := this
    exact ⟨⟨μ, f, le_antisymm ok (lb ⟨μ, f, rfl⟩)⟩, lb⟩
  apply test
  intro A sub fin B le small
  have good : fits K s b B P := ⟨hp.1, hp.2.1, fun d hd => hp.2.2 d (le hd)⟩
  obtain ⟨μ, f, low⟩ := (compact_fits K s b B P good).exists_isMinOn
    ⟨P, good⟩ (continuous_test fin s).continuousOn
  refine ⟨μ, f, le_trans ?_ (le_iSup_of_le A (le_iSup_of_le sub (le_iSup_of_le fin
    (le_iSup_of_le B (le_iSup_of_le le (le_iSup_of_le small le_rfl))))))⟩
  apply le_sInf
  rintro _ ⟨ν, fit, rfl⟩
  exact low fit

end WhichStep.Joint.Stopped
