module

public import WhichStep.Joint.Countable
public import WhichStep.Joint.RegularEditsStatement

/-! # Uncountably many edits with countably supported natural answers

Each natural row has countably many atoms, but the list of rows can be uncountable.
For certainty it suffices to test one policy at a time. Possibility needs simultaneous
control of all histories. Openness of unsupported answers and separability provide it.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Replay

theorem atomicCertainty : AtomicCertainty := by
  intro V _ T K hK s obs g fail D k
  have to_sure (chain : ChainSure K s (Within g D k)) : Sure K s (Within g D k) :=
    fun hf => chain (looksRight_of_sampler hf)
  have of_one (one : bestChance K s g D T [] k = 1) : ChainSure K s (Within g D k) :=
    fun hP => atomic_chain_sure_of_one hK hP fail one
  exact ⟨⟨atomic_one_of_sure hK obs fail, fun one => to_sure (of_one one)⟩,
    ⟨fun chain => atomic_one_of_sure hK obs fail (to_sure chain), of_one⟩,
    fun δ gap pos => atomic_failing_sampler hK obs fail D k gap pos⟩

variable {V Ω : Type} [Inhabited V] [MeasurableSpace Ω] {T : ℕ} {K : TokenKernel V}
  {P : Measure (Fin T → Ω)} [IsProbabilityMeasure P] {f : List V → Ω → V}

/-- At any fixed history the answer lands in an atom of its row almost surely. -/
theorem atomic_row_ae (hK : CountableRows K) (hP : LooksRight K 0 P f) {h : List V}
    (lt : h.length < T) : ∀ᵐ w ∂P, 0 < K h (response f w h) := by
  let U := Function.support (K h)
  let S (b : V) := {w : Fin T → Ω | response f w h = b}
  have meas (b : V) : MeasurableSet (S b) := measurableSet_answer hP.fibres h b
  have m : MeasurableSet (⋃ b ∈ U, S b) :=
    MeasurableSet.biUnion (hK.summable h).countable_support fun b _ => meas b
  have full : P (⋃ b ∈ U, S b) = 1 := by
    rw [← ENNReal.toReal_eq_one_iff, ← measureReal_def]
    refine le_antisymm ((measureReal_mono (Set.subset_univ _)).trans probReal_univ.le) ?_
    have total : HasSum (fun a : U => K h a) 1 :=
      (hasSum_subtype_iff_of_support_subset Set.Subset.rfl).mpr (hK.total h)
    refine hasSum_le_of_sum_le total fun B => ?_
    have dis : (B : Set U).PairwiseDisjoint (fun b => S b) := by
      intro a _ b _ ne
      exact Set.disjoint_left.mpr fun _ ha hb => ne (Subtype.ext (ha.symm.trans hb))
    refine le_trans (le_of_eq ?_) (measureReal_mono (μ := P)
      (show (⋃ b ∈ B, S b) ⊆ ⋃ b ∈ U, S b from
        Set.iUnion₂_subset fun b _ _ hw => Set.mem_iUnion₂.mpr ⟨b, b.property, hw⟩)
      (measure_ne_top _ _))
    rw [measureReal_biUnion_finset dis (fun b _ => meas b)]
    exact Finset.sum_congr rfl fun b _ => (atomic_answer_law hK hP lt b).symm
  filter_upwards [(mem_ae_iff_prob_eq_one m).mpr full] with w hw
  obtain ⟨b, hb, eq⟩ := Set.mem_iUnion₂.mp hw
  rw [show response f w h = b from eq]
  exact lt_of_le_of_ne (hK.nonneg h _) (Ne.symm hb)

variable [TopologicalSpace V]

omit [Inhabited V] [IsProbabilityMeasure P] in
/-- A closed graph of allowed answers and continuous responses imply open misses. This
sufficient condition applies separately to each engine when ruling out successful edits. -/
theorem openMisses_of_continuous (hK : CountableRows K)
    (graph : ∀ i : Fin T, IsClosed {p : (Fin i.val → V) × V | 0 < K (List.ofFn p.1) p.2})
    (regular : ∀ᵐ w ∂P, ∀ i : Fin T,
      Continuous fun x : Fin i.val → V => f (List.ofFn x) (w i)) : OpenMisses K P f := by
  filter_upwards [regular] with w hw
  intro i
  have openSet := ((graph i).preimage (continuous_id.prodMk (hw i))).isOpen_compl
  convert openSet using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage, id_eq, not_lt]
  exact ⟨fun h => h.le, fun h => le_antisymm h (hK.nonneg _ _)⟩

variable [TopologicalSpace.SeparableSpace V]

/-- Under the openness assumption the pointwise guarantee holds simultaneously at every row. -/
theorem OpenMisses.supported (op : OpenMisses K P f) (hK : CountableRows K)
    (hP : LooksRight K 0 P f) :
    ∀ᵐ w ∂P, ∀ h : List V, h.length < T → 0 < K h (response f w h) := by
  have one (i : Fin T) : ∀ᵐ w ∂P, ∀ x : Fin i.val → V,
      0 < K (List.ofFn x) (f (List.ofFn x) (w i)) := by
    obtain ⟨A, ct, dense⟩ := TopologicalSpace.exists_countable_dense (Fin i.val → V)
    have ok : ∀ᵐ w ∂P, ∀ x ∈ A, 0 < K (List.ofFn x) (f (List.ofFn x) (w i)) := by
      refine (ae_ball_iff ct).mpr fun x _ => ?_
      have lt : (List.ofFn x).length < T := by simp
      filter_upwards [atomic_row_ae hK hP lt] with w hw
      simpa [response, lt] using hw
    filter_upwards [op, ok] with w openSet good
    intro x
    by_contra! no
    obtain ⟨y, zero, hy⟩ := dense.inter_open_nonempty _ (openSet i)
      ⟨x, le_antisymm no (hK.nonneg _ _)⟩
    exact (good y hy).ne' zero
  filter_upwards [ae_all_iff.mpr one] with w hw
  intro h lt
  rw [response, dite_eq_left lt]
  simpa using hw ⟨h.length, lt⟩ (fun i => h.get i)

theorem regularPossibility : RegularPossibility := by
  intro V _ _ _ T K hK s obs g fail D k
  refine ⟨supported_possible_of_can hK obs fail, ?_⟩
  intro reject Ω _ P _ f hP op
  filter_upwards [ProbabilityTheory.cond_absolutelyContinuous.ae_le (op.supported hK hP),
    ProbabilityTheory.ae_cond_mem (measurableFibres_rollout f hP.fibres [] T s)] with w good run
  have base := legal_of_run (show rollout f [] T w = s from run)
  have legal : Legal K s (response f w) :=
    ⟨fun h lt => ⟨good h lt, (base.1 h lt).2⟩, base.2⟩
  exact fun pass =>
    reject ((play_between legal g D k).2 ((play_iff_within legal fail D k).mpr pass))

end WhichStep.Joint
