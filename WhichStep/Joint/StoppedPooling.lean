module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import WhichStep.Joint.StoppedPoolingStatement

/-! # Lifting a finite pattern law using independent conditional row draws -/

@[expose] public section

namespace WhichStep.Joint.Stopped

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {V : Type}

theorem finite_pattern (R : Query V) : Finite (Pattern R) := inferInstance

private theorem recover (R : Query V) (u : List V → V) (h : List V) (a : V)
    (mem : (h, a) ∈ R) : representative R (pool R u) h = a ↔ u h = a := by
  have eq : flags R (representative R (pool R u)) = flags R u := (pool R u).property.choose_spec
  simpa [flags] using congrFun eq ⟨(h, a), mem⟩

/-- Any requested finite answer event is recovered exactly from the finite pattern. -/
theorem pool_agrees {R q : Query V} (sub : q ⊆ R) :
    pool R ⁻¹' (representative R ⁻¹' agrees q) = agrees q := by
  ext u
  exact forall_congr' fun p => forall_congr' fun hp => recover R u p.1 p.2 (sub hp)

/-- Both the factual record and an arbitrary union of tested witnesses are preserved. -/
theorem pool_passes {R s : Query V} {W : Set (Query V)} (sub : s ⊆ R)
    (all : ∀ q ∈ W, q ⊆ R) :
    pool R ⁻¹' (representative R ⁻¹' passes s W) = passes s W := by
  simp only [passes, preimage_inter, preimage_iUnion, pool_agrees sub]
  exact congrArg (agrees s ∩ ·)
    (iUnion_congr fun q => iUnion_congr fun hq => pool_agrees (all q hq))

private theorem recover_outside (R : Query V) (h : List V) :
    pool R ⁻¹' (representative R ⁻¹' outside R h) = outside R h := by
  ext u
  change (h, representative R (pool R u) h) ∉ R ↔ (h, u h) ∉ R
  apply not_congr
  constructor
  · intro mem
    rwa [(recover R u h _ mem).mp rfl]
  · intro mem
    rwa [(recover R u h _ mem).mpr rfl]

variable [MeasurableSpace V] [MeasurableSingletonClass V]

private theorem measurable_pool [Countable V] (R : Query V) : Measurable (pool R) := by
  apply Measurable.subtype_mk
  classical
  apply Measurable.of_eval
  intro p
  exact (measurable_of_countable (fun a : V => decide (a = p.val.2))).comp
    (measurable_pi_apply p.val.1)

private theorem cell (h : List V) (a : V) : MeasurableSet {u : List V → V | u h = a} :=
  (show Measurable (fun u : List V → V => u h) from measurable_pi_apply _)
    (measurableSet_singleton a)

variable [Countable V]

private theorem pool_meas (R : Query V) (h : List V) : MeasurableSet (outside R h) :=
  (show Measurable (fun u : List V → V => u h) from measurable_pi_apply _)
    (to_countable {a | (h, a) ∉ R}).measurableSet

private theorem outside_eq (R : Query V) (h : List V)
    (μ P : ProbabilityMeasure (List V → V))
    (eq : ∀ a, (μ : Measure (List V → V)) {u | u h = a} =
      (P : Measure (List V → V)) {u | u h = a}) :
    (μ : Measure (List V → V)) (outside R h) = (P : Measure (List V → V)) (outside R h) := by
  let f := fun u : List V → V => u h
  have m : Measurable f := measurable_pi_apply h
  have e : (μ : Measure (List V → V)).map f = (P : Measure (List V → V)).map f := by
    apply Measure.ext_of_singleton
    intro a
    rw [Measure.map_apply m (measurableSet_singleton a),
      Measure.map_apply m (measurableSet_singleton a)]
    exact eq a
  have ma := (to_countable {a | (h, a) ∉ R}).measurableSet
  rw [← show f ⁻¹' {a | (h, a) ∉ R} = outside R h from rfl,
    ← Measure.map_apply m ma, ← Measure.map_apply m ma, e]

private theorem split (P : Measure (List V → V)) [IsProbabilityMeasure P] (R : Query V)
    (h : List V) : ∃ ν : ProbabilityMeasure (List V → V),
      ∀ E, P (outside R h) * (ν : Measure (List V → V)) E = P (outside R h ∩ E) := by
  by_cases zero : P (outside R h) = 0
  · refine ⟨⟨P, inferInstance⟩, fun E => ?_⟩
    rw [zero, zero_mul, measure_inter_null_of_null_left _ zero]
  · refine ⟨⟨cond P (outside R h), cond_isProbabilityMeasure zero⟩, fun E => ?_⟩
    rw [mul_comm]
    exact cond_mul_eq_inter (pool_meas R h) E P

/-- The finite problem and the full countable problem have exactly the same pattern laws. -/
theorem finitePooling : FinitePooling := by
  classical
  intro V _ _ _ R P Q
  let T := List V → V
  constructor
  · rintro ⟨μ, marg, eq⟩
    intro ⟨⟨h, a⟩, mem⟩
    rw [← eq]
    constructor
    · rw [Measure.map_apply (measurable_pool R) (Set.to_countable _).measurableSet]
      have same : pool R ⁻¹' {z | representative R z h = a} = {u | u h = a} :=
        Set.ext fun u => recover R u h a mem
      rw [same, marg]
    · rw [Measure.map_apply (measurable_pool R) (Set.to_countable _).measurableSet,
        recover_outside, outside_eq R h μ P (marg h)]
  intro trial
  have residue (h) : (Q : Measure (Pattern R)) (representative R ⁻¹' outside R h) =
      (P : Measure T) (outside R h) := by
    by_cases tested : ∃ a, (h, a) ∈ R
    · obtain ⟨a, mem⟩ := tested
      exact (trial ⟨(h, a), mem⟩).2
    · have empty : outside R h = univ :=
        eq_univ_of_forall fun u mem => tested ⟨u h, mem⟩
      simp [empty]
  choose ν law using split (P : Measure T) R
  let Y := List V → T
  let M : Measure Y := Measure.infinitePi (fun h => (ν h : Measure T))
  let L := (Q : Measure (Pattern R)).prod M
  let missing := fun h => representative R ⁻¹' outside R h
  have box (h) (E : Set T) (me : MeasurableSet E) :
      L (missing h ×ˢ ((fun y : Y => y h) ⁻¹' E)) = (P : Measure T) (outside R h ∩ E) := by
    rw [Measure.prod_prod, residue, ← Measure.map_apply (measurable_pi_apply h) me,
      Measure.infinitePi_map_eval, law]
  have valid : ∀ᵐ x ∂L, ∀ h, x.1 ∈ missing h → x.2 h ∈ outside R h := by
    rw [ae_all_iff]
    intro h
    rw [ae_iff]
    refine measure_mono_null (t := missing h ×ˢ ((fun y : Y => y h) ⁻¹' (outside R h)ᶜ))
      (fun x hx => ?_) ?_
    · exact not_imp.mp hx
    · rw [box _ _ (pool_meas _ _).compl, inter_compl_self, measure_empty]
  let f := fun x : Pattern R × Y => fun h =>
    if x.1 ∈ missing h then x.2 h h else representative R x.1 h
  have mf : Measurable f := by
    refine Measurable.of_eval fun h => Measurable.ite
      (measurable_fst (to_countable (missing h)).measurableSet) ?_ ?_
    · exact (measurable_pi_apply h).comp ((measurable_pi_apply h).comp measurable_snd)
    · exact (measurable_of_countable (fun z => representative R z h)).comp measurable_fst
  have same : ∀ᵐ x ∂L, pool R (f x) = x.1 := by
    filter_upwards [valid] with x hx
    apply Subtype.ext
    change flags R (f x) = x.1.val
    rw [← show flags R (representative R x.1) = x.1.val from x.1.property.choose_spec]
    funext p
    by_cases miss : x.1 ∈ missing p.val.1
    · have a : x.2 p.val.1 p.val.1 ≠ p.val.2 := by
        intro eq
        exact hx _ miss (eq.symm ▸ p.property)
      have b : representative R x.1 p.val.1 ≠ p.val.2 := by
        intro eq
        exact miss (eq.symm ▸ p.property)
      simp [flags, f, miss, a, b]
    · simp [flags, f, miss]
  have goal : (L.map f).map (pool R) = Q := by
    rw [Measure.map_map (measurable_pool _) mf]
    exact (Measure.map_congr same).trans (by simp [L])
  have prob : IsProbabilityMeasure (L.map f) :=
    (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance
  refine ⟨⟨L.map f, prob⟩, ?_, goal⟩
  intro h a
  change (L.map f) {u | u h = a} = _
  by_cases mem : (h, a) ∈ R
  · have eq := (trial ⟨(h, a), mem⟩).1
    rw [← goal, Measure.map_apply (measurable_pool _) (to_countable _).measurableSet] at eq
    have e : pool R ⁻¹' {z | representative R z h = a} = {u | u h = a} :=
      Set.ext fun u => recover R u h a mem
    rwa [e] at eq
  · have e : f ⁻¹' {u | u h = a} = missing h ×ˢ ((fun y : Y => y h) ⁻¹' {u | u h = a}) := by
      ext x
      by_cases out : x.1 ∈ missing h
      · simp [f, out]
      · have ne : representative R x.1 h ≠ a := by
          intro he
          apply out
          change (h, representative R x.1 h) ∉ R
          rwa [he]
        simp [f, out, ne]
    have inc : {u : T | u h = a} ⊆ outside R h := by
      intro u hu
      change (h, u h) ∉ R
      rwa [show u h = a from hu]
    rw [Measure.map_apply mf (cell h a), e, box _ _ (cell h a), inter_eq_self_of_subset_right inc]

/-- At every finite stage all attainable joint probabilities are attained on finite patterns. -/
theorem finiteReduction : FiniteReduction := by
  classical
  intro V _ _ _ K s b D W P base fd fw
  let R := s ∪ fw.toFinset.biUnion id ∪ fd.toFinset.biUnion (fun d => d.1 ∪ d.2)
  have hs : s ⊆ R := fun p hp => Finset.mem_union_left _ (Finset.mem_union_left _ hp)
  have hw : ∀ q ∈ W, q ⊆ R := by
    intro q hq p hp
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨q, fw.mem_toFinset.mpr hq, hp⟩))
  have hd : ∀ d ∈ D, d.1 ⊆ R ∧ d.2 ⊆ R := by
    intro d hd
    have sub : d.1 ∪ d.2 ⊆ R := fun p hp => Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨d, fd.mem_toFinset.mpr hd, hp⟩)
    exact ⟨Finset.Subset.trans Finset.subset_union_left sub,
      Finset.Subset.trans Finset.subset_union_right sub⟩
  refine ⟨R, finite_pattern _, fun c => ?_⟩
  let T := List V → V
  have transfer (μ : ProbabilityMeasure T) (Q : ProbabilityMeasure (Pattern R))
      (eq : (μ : Measure T).map (pool R) = Q) (E : Set T)
      (stable : pool R ⁻¹' (representative R ⁻¹' E) = E) :
      (Q : Measure (Pattern R)) (representative R ⁻¹' E) = (μ : Measure T) E := by
    rw [← eq, Measure.map_apply (measurable_pool _) (to_countable _).measurableSet, stable]
  have tests (μ : ProbabilityMeasure T) (Q : ProbabilityMeasure (Pattern R))
      (eq : (μ : Measure T).map (pool R) = Q) (d) (mem : d ∈ D) :
      (Q : Measure (Pattern R)).real (representative R ⁻¹' (agrees d.1 ∩ agrees d.2)) =
        (Q : Measure (Pattern R)).real (representative R ⁻¹' agrees d.1) *
          (Q : Measure (Pattern R)).real (representative R ⁻¹' agrees d.2) ↔ factors μ d := by
    obtain ⟨a, b⟩ := hd d mem
    have both : pool R ⁻¹' (representative R ⁻¹' (agrees d.1 ∩ agrees d.2)) =
        agrees d.1 ∩ agrees d.2 := by
      rw [preimage_inter, preimage_inter, pool_agrees a, pool_agrees b]
    simp only [factors, measureReal_def, transfer μ Q eq _ both,
      transfer μ Q eq _ (pool_agrees a), transfer μ Q eq _ (pool_agrees b)]
  constructor
  · rintro ⟨μ, good, rfl⟩
    let Q : ProbabilityMeasure (Pattern R) := ⟨(μ : Measure T).map (pool R),
      (Measure.isProbabilityMeasure_map_iff (measurable_pool R).aemeasurable).mpr inferInstance⟩
    have eq : (μ : Measure T).map (pool R) = Q := rfl
    refine ⟨Q, (finitePooling R P Q).mp ⟨μ, ?_, eq⟩, ?_,
      fun d mem => (tests μ Q eq d mem).mpr (good.2.2 d mem),
      transfer μ Q eq _ (pool_passes hs hw)⟩
    · intro h a
      rw [← measureReal_eq_measureReal_iff]
      exact (good.1 h a).trans (base h a).symm
    · exact (congrArg ENNReal.toReal (transfer μ Q eq _ (pool_agrees hs))).trans good.2.1
  · rintro ⟨Q, marg, recMass, split, mass⟩
    obtain ⟨μ, all, eq⟩ := (finitePooling R P Q).mpr marg
    refine ⟨μ, ⟨?_, ?_, fun d mem => (tests μ Q eq d mem).mp (split d mem)⟩,
      (transfer μ Q eq _ (pool_passes hs hw)).symm.trans mass⟩
    · intro h a
      exact (congrArg ENNReal.toReal (all h a)).trans (base h a)
    · exact (congrArg ENNReal.toReal (transfer μ Q eq _ (pool_agrees hs))).symm.trans recMass

end WhichStep.Joint.Stopped
