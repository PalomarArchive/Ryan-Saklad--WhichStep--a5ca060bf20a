module

public import WhichStep.Joint.Stopped
public import WhichStep.Joint.StoppedConditionalStatement

/-! # Conditioning preserves the finite-test formula -/

@[expose] public section

namespace WhichStep.Joint.Stopped

open Set MeasureTheory ProbabilityTheory Basic.Sequence
open scoped ENNReal

variable {V : Type}

private def cylinders (H : Set (List V)) : Set (Set (List V → V)) :=
  {E | ∃ q, uses H q ∧ E = agrees q}

private theorem pi_cylinders (H : Set (List V)) : IsPiSystem (cylinders H) := by
  classical
  rintro _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩ _
  refine ⟨q ∪ r, fun p hp => (Finset.mem_union.mp hp).elim (hq p) (hr p), ?_⟩
  ext u
  simp only [agrees, mem_inter_iff, mem_ofPred_eq, Finset.mem_union]
  grind

private theorem generates [Countable V] (H : Set (List V)) :
    rowInfo H = MeasurableSpace.generateFrom (cylinders H) := by
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨h, hh, A, rfl⟩
    have eq : {u : List V → V | u h ∈ A} = ⋃ a ∈ A, agrees {(h, a)} := by
      ext
      simp [agrees]
    rw [eq]
    refine MeasurableSet.biUnion (to_countable A) fun a _ =>
      MeasurableSpace.measurableSet_generateFrom ⟨{(h, a)}, ?_, rfl⟩
    simpa [uses]
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨q, hq, rfl⟩
    simp only [agrees, ofPred_forall]
    exact MeasurableSet.biInter q.countable_toSet fun p hp =>
      MeasurableSpace.measurableSet_generateFrom ⟨p.1, hq p hp, {p.2}, rfl⟩

variable [MeasurableSpace V] [MeasurableSingletonClass V]

theorem measurable_agrees (q : Query V) : MeasurableSet (agrees q) := by
  simp only [agrees, ofPred_forall]
  exact MeasurableSet.biInter q.countable_toSet fun p _ =>
    (show Measurable (fun u : List V → V => u p.1) from measurable_pi_apply _)
      (measurableSet_singleton p.2)

omit [MeasurableSingletonClass V] in
private theorem factors_iff (μ : ProbabilityMeasure (List V → V)) (q r : Query V) :
    factors μ (q, r) ↔ (μ : Measure (List V → V)) (agrees q ∩ agrees r) =
      (μ : Measure (List V → V)) (agrees q) * (μ : Measure (List V → V)) (agrees r) := by
  constructor
  · intro h
    simpa only [ENNReal.ofReal_mul measureReal_nonneg,
      ofReal_measureReal (measure_ne_top _ _)] using congrArg ENNReal.ofReal h
  · intro h
    exact (congrArg ENNReal.toReal h).trans ENNReal.toReal_mul

/-- Finite factorization equations characterize independence of the full sigma fields. -/
theorem blockEquations : BlockEquations := by
  intro V _ _ _ μ separate
  constructor
  · intro test p hp
    rw [generates, generates]
    apply IndepSets.indep' _ _ (pi_cylinders _) (pi_cylinders _)
    · rw [IndepSets_iff]
      rintro _ _ ⟨q, hq, rfl⟩ ⟨r, hr, rfl⟩
      exact (factors_iff _ _ _).mp (test (q, r) ⟨p, hp, hq, hr⟩)
    all_goals rintro _ ⟨q, _, rfl⟩; exact measurable_agrees q
  · rintro indep ⟨q, r⟩ ⟨p, hp, hq, hr⟩
    have sep := indep p hp
    rw [generates, generates] at sep
    exact (factors_iff _ _ _).mpr
      ((IndepSets_iff _ _ _).mp sep.indepSets _ _ ⟨q, hq, rfl⟩ ⟨r, hr, rfl⟩)

private theorem scale (K : TokenKernel V) (s : Query V) (b : ℝ)
    (D : Set (Query V × Query V)) (W : Set (Query V)) :
    conditionalMasses K s b D W = ((ENNReal.ofReal b)⁻¹ * ·) '' masses K s b D W := by
  rw [conditionalMasses, masses, image_image]
  apply Set.image_congr
  intro μ fit
  rw [cond_apply (measurable_agrees s), ← fit.2.1, ofReal_measureReal]
  rfl

/-- Conditional probabilities use the ordinary conditional measure of the union of passes. -/
theorem conditionalMinimum : ConditionalMinimum := by
  intro V _ _ _ K s b D W pos feasible
  have nonzero : (ENNReal.ofReal b)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have finite : (ENNReal.ofReal b)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by positivity)
  have min := stoppedMinimum K s b D W feasible
  have mono : Monotone ((ENNReal.ofReal b)⁻¹ * ·) := fun _ _ h => mul_le_mul_right h _
  have mapped := mono.map_isLeast min
  simp only [scale, sInf_image]
  simp only [ENNReal.mul_iSup, sInf_eq_iInf, ENNReal.mul_iInf_of_ne nonzero finite] at mapped
  exact mapped

variable [Countable V]

/-- Every strict guarantee can be certified by finitely many witnesses and equations. -/
theorem strictCertificate (K : TokenKernel V) (s : Query V) (b : ℝ)
    (D : Set (Query V × Query V)) (W : Set (Query V)) (c : ℝ≥0∞) (pos : 0 < b)
    (feasible : ∃ μ, fits K s b D μ) :
    c < sInf (conditionalMasses K s b D W) ↔
      ∃ A ⊆ W, A.Finite ∧ ∃ B ⊆ D, B.Finite ∧ c < sInf (conditionalMasses K s b B A) := by
  have low := conditionalMinimum K s b D W pos feasible
  rw [le_antisymm (sInf_le low.1) (le_sInf low.2)]
  simp only [lt_iSup_iff, exists_prop]

/-- The histories appearing in an answer test. -/
def testedRows (q : Query V) : Set (List V) := Prod.fst '' (q : Set (List V × V))

private theorem hereditary (μ : ProbabilityMeasure (List V → V))
    (sep : Set (List V) → Set (List V) → Prop)
    (sub : ∀ {A B C D}, A ⊆ C → B ⊆ D → sep C D → sep A B) :
    (∀ q r, sep (testedRows q) (testedRows r) → factors μ (q, r)) ↔
      ∀ A B, sep A B → Indep (rowInfo A) (rowInfo B) (μ : Measure (List V → V)) := by
  have blocks := blockEquations μ {p | sep p.1 p.2}
  constructor
  · intro test A B ok
    refine blocks.mp ?_ (A, B) ok
    rintro ⟨q, r⟩ ⟨p, pair, hq, hr⟩
    exact test q r (sub (image_subset_iff.mpr hq) (image_subset_iff.mpr hr) pair)
  · intro full q r ok
    exact blocks.mpr (fun p hp => full _ _ hp) (q, r)
      ⟨(testedRows q, testedRows r), ok, fun p hp => mem_image_of_mem _ hp,
        fun p hp => mem_image_of_mem _ hp⟩

/-- Full independence across disjoint groups of steps. -/
theorem stepEquations (μ : ProbabilityMeasure (List V → V)) :
    (∀ q r, Disjoint (List.length '' testedRows q) (List.length '' testedRows r) →
      factors μ (q, r)) ↔
    ∀ A B, Disjoint (List.length '' A) (List.length '' B) →
      Indep (rowInfo A) (rowInfo B) (μ : Measure (List V → V)) := by
    apply hereditary μ (fun A B => Disjoint (List.length '' A) (List.length '' B))
    intro A B C D a b d
    exact d.mono (image_mono a) (image_mono b)

/-- Two disjoint groups of histories contained in one prefix chain. -/
def onChain (A B : Set (List V)) : Prop :=
  Disjoint A B ∧ ∀ h ∈ A ∪ B, ∀ k ∈ A ∪ B, h <+: k ∨ k <+: h

/-- Full independence along any chain, without requiring independence across branches. -/
theorem chainEquations (μ : ProbabilityMeasure (List V → V)) :
    (∀ q r, onChain (testedRows q) (testedRows r) → factors μ (q, r)) ↔
    ∀ A B, onChain A B → Indep (rowInfo A) (rowInfo B) (μ : Measure (List V → V)) := by
  apply hereditary μ onChain
  intro A B C D a b d
  exact ⟨d.1.mono a b, fun h hh k hk =>
    d.2 h (union_subset_union a b hh) k (union_subset_union a b hk)⟩

end WhichStep.Joint.Stopped
