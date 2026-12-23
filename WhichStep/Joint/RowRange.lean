module

public import Mathlib.Algebra.Order.Star.Real
public import WhichStep.Joint.RowLaws

/-! # The conditional probabilities of one table property fill a closed interval

The possible laws of a row are given by finitely many affine inequalities (`posteriorRow_iff`). They
form a compact convex set with finitely many vertices, and this set is the convex hull of the
vertices (`convexHull_posteriorRow_vertices`). The conditional probability of a table property is
affine in the law of each single row. So its extremes occur at vertices, and moving along segments
gives every value between them (`rowRange`).
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability
open Basic.Compatibility (tapeCost tape_max_vertices tape_min_vertices)
open Basic.OraclePrediction (finite_extremePoints_affine_inequalities)

/-! ### Finite systems of affine inequalities -/

section Forms

variable {A I : Type} [Fintype A]

/-- The affine form `b + ∑ z, c z * q z` of a vector `q`. -/
noncomputable def affineForm (b : ℝ) (c : A → ℝ) : (A → ℝ) →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ _ b + (∑ z, c z • (LinearMap.proj z : (A → ℝ) →ₗ[ℝ] ℝ)).toAffineMap

theorem affineForm_apply (b : ℝ) (c q : A → ℝ) : affineForm b c q = b + ∑ z, c z * q z := by
  simp [affineForm]

omit [Fintype A] in
theorem solutions_eq_iInter (f : I → (A → ℝ) →ᵃ[ℝ] ℝ) :
    {q | ∀ i, 0 ≤ f i q} = ⋂ i, f i ⁻¹' Set.Ici 0 := by
  ext q
  simp

omit [Fintype A] in
/-- The solutions of affine inequalities form a convex set. -/
theorem convex_solutions (f : I → (A → ℝ) →ᵃ[ℝ] ℝ) : Convex ℝ {q | ∀ i, 0 ≤ f i q} := by
  rw [solutions_eq_iInter]
  exact convex_iInter fun i => (convex_Ici (0 : ℝ)).affine_preimage (f i)

/-- The solutions of affine inequalities form a closed set. -/
theorem isClosed_solutions (f : I → (A → ℝ) →ᵃ[ℝ] ℝ) : IsClosed {q | ∀ i, 0 ≤ f i q} := by
  rw [solutions_eq_iInter]
  exact isClosed_iInter fun i => isClosed_Ici.preimage (f i).continuous_of_finiteDimensional

end Forms

/-- A compact convex set with finitely many vertices is their convex hull. -/
theorem convexHull_vertices {A : Type} [Fintype A] {Q : Set (A → ℝ)} (compact : IsCompact Q)
    (convex : Convex ℝ Q) (finite : (Q.extremePoints ℝ).Finite) :
    convexHull ℝ (Q.extremePoints ℝ) = Q := by
  have key := closure_convexHull_extremePoints compact convex
  rwa [(finite.isClosed_convexHull ℝ).closure_eq] at key

/-! ### The polytope of row laws -/

section Polytope

variable {V : Type} [Fintype V] {T : ℕ} {K : TokenKernel V} {s : Fin T → V} {r : Fin T}

/-- The names of the inequalities: every entry is nonnegative, rows without the recorded token have
mass at most zero, the total mass is at least and at most one, and every answer has its cap. -/
abbrev RowConstraint (V : Type) (r : ℕ) : Type :=
  StepRow V r ⊕ StepRow V r ⊕ Bool ⊕ (Fin r → V) × V

open Classical in
/-- The affine inequalities for the law of a complete row. -/
noncomputable def rowForm (K : TokenKernel V) (s : Fin T → V) (r : Fin T) :
    RowConstraint V r → (StepRow V r → ℝ) →ᵃ[ℝ] ℝ
  | .inl z => affineForm 0 fun z' => if z' = z then 1 else 0
  | .inr (.inl z) => affineForm 0 fun z' => if z' = z ∧ z (past s r) ≠ s r then -1 else 0
  | .inr (.inr (.inl true)) => affineForm (-1) fun _ => 1
  | .inr (.inr (.inl false)) => affineForm 1 fun _ => -1
  | .inr (.inr (.inr (x, a))) => affineForm (K (List.ofFn x) a) fun z =>
      if z x = a then -K (before [] s r) (s r) else 0

/-- The laws of a complete row are the solutions of finitely many affine inequalities. -/
theorem posteriorRow_iff {q : StepRow V r → ℝ} :
    PosteriorRow K s r q ↔ ∀ i, 0 ≤ rowForm K s r i q := by
  classical
  have entry (z : StepRow V r) : rowForm K s r (.inl z) q = q z := by
    simp [rowForm, affineForm_apply]
  have pinned (z : StepRow V r) :
      rowForm K s r (.inr (.inl z)) q = if z (past s r) ≠ s r then -q z else 0 := by
    by_cases h : z (past s r) = s r <;> simp [rowForm, affineForm_apply, h]
  have least : rowForm K s r (.inr (.inr (.inl true))) q = -1 + ∑ z, q z := by
    simp [rowForm, affineForm_apply]
  have most : rowForm K s r (.inr (.inr (.inl false))) q = 1 - ∑ z, q z := by
    simp [rowForm, affineForm_apply, sub_eq_add_neg]
  have cap (x : Fin r → V) (a : V) : rowForm K s r (.inr (.inr (.inr (x, a)))) q =
      K (List.ofFn x) a - K (before [] s r) (s r) * ∑ z with z x = a, q z := by
    simp only [rowForm, affineForm_apply, Finset.sum_filter, Finset.mul_sum, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> simp
  constructor
  · rintro ⟨law, recorded, capped⟩ (z | z | (_ | _) | ⟨x, a⟩)
    · rw [entry]
      exact law.nonneg z
    · rw [pinned]
      split_ifs with h
      · rw [show q z = 0 from by_contra fun ne => h (recorded z ne), neg_zero]
      · exact le_rfl
    · rw [most, law.sum_eq_one, sub_self]
    · rw [least, law.sum_eq_one, neg_add_cancel]
    · rw [cap]
      exact sub_nonneg.mpr (capped x a)
  · intro all
    have nonneg (z : StepRow V r) : 0 ≤ q z := entry z ▸ all (.inl z)
    refine ⟨⟨nonneg, le_antisymm ?_ ?_⟩, fun z ne => ?_, fun x a => ?_⟩
    · have := all (.inr (.inr (.inl false)))
      rw [most] at this
      linarith
    · have := all (.inr (.inr (.inl true)))
      rw [least] at this
      linarith
    · by_contra other
      have := all (.inr (.inl z))
      rw [pinned, ite_eq_left other] at this
      exact ne (le_antisymm (by linarith) (nonneg z))
    · have := all (.inr (.inr (.inr (x, a))))
      rw [cap] at this
      exact sub_nonneg.mp this

theorem posteriorRow_solutions :
    {q | PosteriorRow K s r q} = {q | ∀ i, 0 ≤ rowForm K s r i q} :=
  Set.ext fun _ => posteriorRow_iff

/-- The possible laws of a row form a convex set. -/
theorem convex_posteriorRow : Convex ℝ {q | PosteriorRow K s r q} := by
  rw [posteriorRow_solutions]
  exact convex_solutions _

/-- The possible laws of a row form a compact set. -/
theorem isCompact_posteriorRow : IsCompact {q | PosteriorRow K s r q} := by
  classical
  refine isCompact_Icc.of_isClosed_subset (s := Set.Icc (fun _ => 0) (fun _ => 1)) ?_
    fun q hq => ⟨hq.law.nonneg, hq.law.le_one⟩
  rw [posteriorRow_solutions]
  exact isClosed_solutions _

/-- The polytope of row laws has finitely many vertices. -/
theorem finite_posteriorRow_vertices :
    ({q | PosteriorRow K s r q}.extremePoints ℝ).Finite := by
  classical
  rw [posteriorRow_solutions]
  exact finite_extremePoints_affine_inequalities _

/-- Every possible law of a row is a mixture of vertices. -/
theorem convexHull_posteriorRow_vertices :
    convexHull ℝ ({q | PosteriorRow K s r q}.extremePoints ℝ) = {q | PosteriorRow K s r q} := by
  classical
  exact convexHull_vertices isCompact_posteriorRow convex_posteriorRow finite_posteriorRow_vertices

variable [Inhabited V]

/-- The rows of any sampler are an example, so there are laws for the rows of all steps. -/
theorem exists_posteriorRow (hK : IsRowStochastic K) (hs : Observed K s) :
    ∃ q : (r : Fin T) → StepRow V r → ℝ, ∀ r, PosteriorRow K s r (q r) := by
  obtain ⟨_, _, _, _, _, sampler, _⟩ := full_sampler hK T
  exact ⟨_, posteriorRow_rowLaw hK hs sampler⟩

/-! ### The interval -/

/-- The attainable conditional probabilities are the values of the product formula. -/
theorem attainable_eq_image (hK : IsRowStochastic K) (hs : Observed K s)
    (P : (List V → V) → Prop) :
    attainable K s P = (fun q => rowMean q P) '' {q | ∀ r, PosteriorRow K s r (q r)} := by
  ext p
  constructor
  · rintro ⟨Ω, _, μ, f, _, sampler, rfl⟩
    exact ⟨_, posteriorRow_rowLaw hK hs sampler, (onRun_eq_rowMean sampler.fibres s P).symm⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨Ω, _, μ, f, prob, sampler, eq⟩ := (rowLaws hK hs).2 q hq
    exact ⟨Ω, _, μ, f, prob, sampler, eq P⟩

open Classical in
/-- The product formula is the expected value of an indicator under independent rows. -/
theorem rowMean_eq_tapeCost (q : (r : Fin T) → StepRow V r → ℝ) (P : (List V → V) → Prop) :
    rowMean q P = tapeCost (fun z => if P (assembled z) then 1 else 0) q := by
  simp [rowMean, tapeCost]

end Polytope

/-- **The range of one probability.** The attainable conditional probabilities of a table property
form a closed interval whose ends occur at vertices. -/
theorem rowRange : RowRange := by
  intro V _ _ T K hK s hs P
  classical
  let Q (r : Fin T) : Set (StepRow V r → ℝ) := {q | PosteriorRow K s r q}
  let c (z : (r : Fin T) → StepRow V r) : ℝ := if P (assembled z) then 1 else 0
  have compact (r : Fin T) : IsCompact (Q r) := isCompact_posteriorRow
  obtain ⟨some, some_mem⟩ := exists_posteriorRow hK hs
  have nonempty (r : Fin T) : (Q r).Nonempty := ⟨some r, some_mem r⟩
  obtain ⟨lo, lo_vertex, least⟩ := tape_min_vertices Q compact nonempty c
  obtain ⟨hi, hi_vertex, greatest⟩ := tape_max_vertices Q compact nonempty c
  refine ⟨lo, hi, lo_vertex, hi_vertex, ?_⟩
  rw [attainable_eq_image hK hs]
  apply Set.Subset.antisymm
  · rintro _ ⟨q, hq, rfl⟩
    simp only [rowMean_eq_tapeCost]
    exact ⟨least q hq, greatest q hq⟩
  · have convex : Convex ℝ {q : (r : Fin T) → StepRow V r → ℝ | ∀ r, PosteriorRow K s r (q r)} :=
      fun q hq q' hq' a b ha hb ab r => convex_posteriorRow (hq r) (hq' r) ha hb ab
    have continuous : Continuous fun q : (r : Fin T) → StepRow V r → ℝ => rowMean q P := by
      simp only [rowMean_eq_tapeCost, tapeCost]
      fun_prop
    exact (convex.isPreconnected.image _ continuous.continuousOn).Icc_subset
      ⟨lo, fun r => (lo_vertex r).1, rfl⟩ ⟨hi, fun r => (hi_vertex r).1, rfl⟩

end WhichStep.Joint
