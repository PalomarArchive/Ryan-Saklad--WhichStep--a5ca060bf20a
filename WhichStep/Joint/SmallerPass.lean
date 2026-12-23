module

public import WhichStep.Joint.BackwardPassVectors
public import WhichStep.Joint.RowRange
public import WhichStep.Joint.SmallerPassStatement

/-! # Correctness of the backward pass

The proof compares the retained vectors with the vectors of success probabilities for fixed row
laws, at the sets of histories that can be reached.

* `retained_eq`: every retained vector is such a vector. This needs the update for one step only.
* `exists_mixture_rel`: for all possible row laws the vector of success probabilities is a mixture
  of retained vectors, or lies above such a mixture if vectors have been dropped. The update is
  linear in the row law and linear in the vector, so it is enough to look at vertices.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability
open Replay

/-! ### Relations that weighted sums keep -/

/-- A relation between numbers that sums and nonnegative factors keep. The proof uses it for `=`
and for `≤`. -/
structure KeptBySums (rel : ℝ → ℝ → Prop) : Prop where
  refl : ∀ a, rel a a
  trans : ∀ {a b c}, rel a b → rel b c → rel a c
  add : ∀ {a b c d}, rel a b → rel c d → rel (a + c) (b + d)
  mul : ∀ {t a b}, 0 ≤ t → rel a b → rel (t * a) (t * b)

/-- Equality is such a relation. -/
theorem keptBySums_eq : KeptBySums (· = ·) :=
  ⟨fun _ => rfl, fun h h' => h.trans h', fun h h' => by rw [h, h'], fun _ h => by rw [h]⟩

/-- The order is such a relation. -/
theorem keptBySums_le : KeptBySums (· ≤ ·) :=
  ⟨fun _ => le_rfl, fun h h' => h.trans h', add_le_add, fun h h' => mul_le_mul_of_nonneg_left h' h⟩

/-- Weighted sums keep the relation if it holds for all terms of nonzero weight. -/
theorem KeptBySums.sum {rel : ℝ → ℝ → Prop} (kept : KeptBySums rel) {I : Type} [Fintype I]
    {t a b : I → ℝ} (nonneg : ∀ i, 0 ≤ t i) (each : ∀ i, t i ≠ 0 → rel (a i) (b i)) :
    rel (∑ i, t i * a i) (∑ i, t i * b i) := by
  classical
  refine Finset.induction_on (motive := fun A => rel (∑ i ∈ A, t i * a i) (∑ i ∈ A, t i * b i))
    Finset.univ (by simpa using kept.refl 0) fun i A new ih => ?_
  rw [Finset.sum_insert new, Finset.sum_insert new]
  refine kept.add ?_ ih
  by_cases zero : t i = 0
  · simpa [zero] using kept.refl 0
  · exact kept.mul (nonneg i) (each i zero)

variable {V : Type} [Fintype V] {T : ℕ} {K : TokenKernel V} {s : Fin T → V} {g : List V → Bool}
  {D : Finset (Fin T)}

/-! ### The update is linear in both arguments -/

/-- The update is linear in the law of the row. -/
theorem stepBack_linear_left (r : Fin T) (v : StartVector V (r + 1)) :
    IsLinearMap ℝ fun p => stepBack s D r p v := by
  constructor
  · intro p p'
    funext B
    simp [stepBack, add_mul, Finset.sum_add_distrib]
  · intro c p
    funext B
    simp [stepBack, mul_assoc, Finset.mul_sum]

/-- The update is linear in the vector after the step. -/
theorem stepBack_linear_right (r : Fin T) (p : StepRow V r → ℝ) :
    IsLinearMap ℝ (stepBack s D r p) := by
  constructor
  · intro v v'
    funext B
    simp [stepBack, mul_add, Finset.sum_add_distrib]
  · intro c v
    funext B
    simp [stepBack, mul_left_comm, Finset.mul_sum]

/-- The update at a reachable set reads the later vector at reachable sets only. -/
theorem stepBack_rel {rel : ℝ → ℝ → Prop} (kept : KeptBySums rel) (hs : Observed K s) {r : Fin T}
    {p : StepRow V r → ℝ} (hp : PosteriorRow K s r p) {v w : StartVector V (r + 1)}
    (later : ∀ B, Reachable K s D (r + 1) B → rel (v B) (w B)) {B : Finset (Fin r → V)}
    (hB : Reachable K s D r B) : rel (stepBack s D r p v B) (stepBack s D r p w B) := by
  classical
  exact kept.sum hp.law.nonneg fun z pos => later _ (.step r hB z (allowed_row hs hp pos))

/-! ### Mixtures of retained vectors -/

/-- The vectors that are related at every reachable set to some mixture of vectors in `S`. -/
def Covered (K : TokenKernel V) (s : Fin T → V) (D : Finset (Fin T)) (rel : ℝ → ℝ → Prop) {n : ℕ}
    (S : Set (StartVector V n)) : Set (StartVector V n) :=
  {v | ∃ w ∈ convexHull ℝ S, ∀ B, Reachable K s D n B → rel (w B) (v B)}

/-- The covered vectors form a convex set. -/
theorem convex_covered {rel : ℝ → ℝ → Prop} (kept : KeptBySums rel) {n : ℕ}
    (S : Set (StartVector V n)) : Convex ℝ (Covered K s D rel S) := by
  rintro v ⟨w, hw, below⟩ v' ⟨w', hw', below'⟩ a b ha hb ab
  exact ⟨a • w + b • w', convex_convexHull ℝ S hw hw' ha hb ab, fun B hB =>
    kept.add (kept.mul ha (below B hB)) (kept.mul hb (below' B hB))⟩

section Pass

variable {C : (n : ℕ) → Set (Finset (Fin n → V))} {W : (n : ℕ) → Set (StartVector V n)}

/-- Finitely many vectors have finitely many updates with vertices. -/
theorem finite_cutUpdates {r : Fin T} {S : Set (StartVector V (r + 1))} (finite : S.Finite) :
    (cutUpdates K s D r (C r) S).Finite :=
  (finite_posteriorRow_vertices.image2 _ finite).image _

/-- Every retained vector is one of the updates. -/
theorem cutVertices_subset {r : Fin T} {S : Set (StartVector V (r + 1))} :
    cutVertices K s D r (C r) S ⊆ cutUpdates K s D r (C r) S :=
  extremePoints_convexHull_subset

/-- **Every retained vector is a vector of success probabilities.** -/
theorem retained_eq [Inhabited V] (hs : Observed K s)
    (some : ∃ q : (r : Fin T) → StepRow V r → ℝ, ∀ r, PosteriorRow K s r (q r))
    (enough : ∀ n B, Reachable K s D n B → B ∈ C n)
    (last : W T = {(C T).indicator (gradeVector g T)})
    (inside : ∀ r : Fin T, W r ⊆ cutVertices K s D r (C r) (W (r + 1)))
    {n : ℕ} (le : n ≤ T) : ∀ w ∈ W n, ∃ q : (r : Fin T) → StepRow V r → ℝ,
      (∀ r, PosteriorRow K s r (q r)) ∧
        ∀ B, Reachable K s D n B → w B = successVector s g D q n B := by
  classical
  induction le using Nat.decreasingInduction with
  | self =>
    intro w hw
    rw [last, Set.mem_singleton_iff] at hw
    obtain ⟨q, hq⟩ := some
    refine ⟨q, hq, fun B hB => ?_⟩
    rw [hw, Set.indicator_of_mem (enough _ _ hB), successVector_last fun r => (hq r).law]
  | of_succ n lt ih =>
    intro w hw
    let r : Fin T := ⟨n, lt⟩
    obtain ⟨_, ⟨p, hp, v, hv, rfl⟩, rfl⟩ := cutVertices_subset (inside r hw)
    obtain ⟨q, hq, same⟩ := ih v hv
    refine ⟨Function.update q r p, fun i => ?_, fun B hB => ?_⟩
    · by_cases e : i = r
      · subst e
        rw [Function.update_self]
        exact hp.1
      · rw [Function.update_of_ne e]
        exact hq i
    · rw [Set.indicator_of_mem (enough _ _ hB)]
      refine (stepBack_rel keptBySums_eq hs hp.1 same hB).trans ?_
      exact congrFun (successVector_update r (hq r).law.sum_eq_one p).symm B

/-- **Every vector of success probabilities is covered by the retained vectors.** If each vertex
is related to a retained vector, then for all possible row laws the vector of success probabilities
is related to a mixture of retained vectors. -/
theorem exists_mixture_rel [Inhabited V] {rel : ℝ → ℝ → Prop} (kept : KeptBySums rel)
    (hs : Observed K s) (enough : ∀ n B, Reachable K s D n B → B ∈ C n)
    (last : W T = {(C T).indicator (gradeVector g T)})
    (finite : ∀ r : Fin T, (W (r + 1)).Finite)
    (vertex : ∀ r : Fin T, ∀ v ∈ cutVertices K s D r (C r) (W (r + 1)),
      ∃ w ∈ W r, ∀ B, rel (w B) (v B))
    {q : (r : Fin T) → StepRow V r → ℝ} (hq : ∀ r, PosteriorRow K s r (q r)) {n : ℕ}
    (le : n ≤ T) : successVector s g D q n ∈ Covered K s D rel (W n) := by
  classical
  induction le using Nat.decreasingInduction with
  | self =>
    refine ⟨_, subset_convexHull ℝ _ (last ▸ Set.mem_singleton _), fun B hB => ?_⟩
    rw [Set.indicator_of_mem (enough _ _ hB), successVector_last fun r => (hq r).law]
    exact kept.refl _
  | of_succ n lt ih =>
    let r : Fin T := ⟨n, lt⟩
    change successVector s g D q r ∈ Covered K s D rel (W r)
    have hull : cutUpdates K s D r (C r) (W (r + 1)) ⊆ Covered K s D rel (W r) := by
      refine (subset_convexHull ℝ _).trans ?_
      have compact := (finite_cutUpdates (K := K) (s := s) (D := D) (C := C)
        (finite r)).isCompact_convexHull (𝕜 := ℝ)
      rw [← convexHull_vertices compact (convex_convexHull ℝ _)
        ((finite_cutUpdates (finite r)).subset cutVertices_subset)]
      refine convexHull_min (fun v hv => ?_) (convex_covered kept _)
      obtain ⟨w, hw, below⟩ := vertex r v hv
      exact ⟨w, subset_convexHull ℝ _ hw, fun B _ => below B⟩
    have one (p) (hp : p ∈ {q | PosteriorRow K s r q}.extremePoints ℝ) (v) (hv : v ∈ W (r + 1)) :
        stepBack s D r p v ∈ Covered K s D rel (W r) := by
      obtain ⟨w, hw, below⟩ := hull ⟨_, ⟨p, hp, v, hv, rfl⟩, rfl⟩
      refine ⟨w, hw, fun B hB => ?_⟩
      have := below B hB
      rwa [Set.indicator_of_mem (enough _ _ hB)] at this
    have all (p) (hp : p ∈ {q | PosteriorRow K s r q}.extremePoints ℝ) :
        stepBack s D r p (successVector s g D q (r + 1)) ∈ Covered K s D rel (W r) := by
      obtain ⟨v, hv, below⟩ := ih
      have sub : W (r + 1) ⊆ stepBack s D r p ⁻¹' Covered K s D rel (W r) := one p hp
      obtain ⟨w, hw, below'⟩ := convexHull_min sub
        ((convex_covered kept _).is_linear_preimage (stepBack_linear_right r p)) hv
      exact ⟨w, hw, fun B hB => kept.trans (below' B hB) (stepBack_rel kept hs hp.1 below hB)⟩
    rw [successVector_step r (hq r).law]
    have mixture : q r ∈ convexHull ℝ ({q | PosteriorRow K s r q}.extremePoints ℝ) := by
      rw [convexHull_posteriorRow_vertices]
      exact hq r
    have sub : {q | PosteriorRow K s r q}.extremePoints ℝ ⊆
        (fun p => stepBack s D r p (successVector s g D q (r + 1))) ⁻¹'
          Covered K s D rel (W r) := all
    exact convexHull_min sub
      ((convex_covered kept _).is_linear_preimage (stepBack_linear_left r _)) mixture

/-- A pass has finitely many vectors at every depth, and at least one. -/
theorem PrunedSmallPass.finite_nonempty [Inhabited V] (pass : PrunedSmallPass K s g D C W)
    (some : ∃ q : (r : Fin T) → StepRow V r → ℝ, ∀ r, PosteriorRow K s r (q r)) {n : ℕ}
    (le : n ≤ T) : (W n).Finite ∧ (W n).Nonempty := by
  classical
  induction le using Nat.decreasingInduction with
  | self =>
    rw [pass.last]
    exact ⟨Set.finite_singleton _, Set.singleton_nonempty _⟩
  | of_succ n lt ih =>
    let r : Fin T := ⟨n, lt⟩
    have finite : (cutUpdates K s D r (C r) (W (r + 1))).Finite := finite_cutUpdates ih.1
    refine ⟨finite.subset ((pass.kept r).trans cutVertices_subset), ?_⟩
    obtain ⟨q, hq⟩ := some
    obtain ⟨p, hp⟩ := isCompact_posteriorRow.extremePoints_nonempty ⟨q r, hq r⟩
    obtain ⟨v, hv⟩ := ih.2
    obtain ⟨v', hv'⟩ := (finite.isCompact_convexHull (𝕜 := ℝ)).extremePoints_nonempty
      ⟨_, subset_convexHull ℝ _ ⟨_, ⟨p, hp, v, hv, rfl⟩, rfl⟩⟩
    obtain ⟨w, hw, -⟩ := pass.dropped r v' hv'
    exact ⟨w, hw⟩

variable [Inhabited V] (hK : IsRowStochastic K) (hs : Observed K s)
  (fail : g (List.ofFn s) = false) (enough : ∀ n B, Reachable K s D n B → B ∈ C n)
include hK hs fail enough

/-- Every entry at the empty history is the probability that the group passes, for some sampler. -/
theorem PrunedSmallPass.attained (pass : PrunedSmallPass K s g D C W) {w : StartVector V 0}
    (hw : w ∈ W 0) : w {Fin.elim0} ∈ attainable K s (Pass g D) := by
  obtain ⟨q, hq, same⟩ := retained_eq hs (exists_posteriorRow hK hs) enough pass.last pass.kept
    (Nat.zero_le T) w hw
  rw [attainable_eq_image hK hs]
  exact ⟨q, hq, (rowMean_pass hs hq fail).trans (same _ .start).symm⟩

/-- The smallest entry at the empty history is the smallest probability. -/
theorem PrunedSmallPass.least (pass : PrunedSmallPass K s g D C W) :
    ∃ lo, IsLeast (rootEntries (W 0)) lo ∧ IsLeast (attainable K s (Pass g D)) lo := by
  have facts (n) (le : n ≤ T) := pass.finite_nonempty (exists_posteriorRow hK hs) le
  obtain ⟨w, hw, least⟩ := Set.exists_min_image (W 0) (fun v => v {Fin.elim0})
    (facts 0 (Nat.zero_le T)).1 (facts 0 (Nat.zero_le T)).2
  refine ⟨w {Fin.elim0}, ⟨⟨w, hw, rfl⟩, ?_⟩, pass.attained hK hs fail enough hw, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact least v hv
  · rw [attainable_eq_image hK hs]
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨v, hv, below⟩ := exists_mixture_rel keptBySums_le hs enough pass.last
      (fun r => (facts _ r.isLt).1) pass.dropped hq (Nat.zero_le T)
    have sub : W 0 ⊆ {v | w {Fin.elim0} ≤ v {Fin.elim0}} := least
    refine le_trans ?_ ((below _ .start).trans_eq (rowMean_pass hs hq fail).symm)
    exact convexHull_min sub (convex_halfSpace_ge ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _) hv

/-- If no vertex is dropped, the entries at the empty history give the exact range. -/
theorem PrunedSmallPass.range (pass : PrunedSmallPass K s g D C W)
    (full : ∀ r : Fin T, W r = cutVertices K s D r (C r) (W (r + 1))) :
    ∃ lo hi, IsLeast (rootEntries (W 0)) lo ∧ IsGreatest (rootEntries (W 0)) hi ∧
      attainable K s (Pass g D) = Set.Icc lo hi := by
  have facts (n) (le : n ≤ T) := pass.finite_nonempty (exists_posteriorRow hK hs) le
  obtain ⟨lo, lo_root, least⟩ := pass.least hK hs fail enough
  obtain ⟨w, hw, most⟩ := Set.exists_max_image (W 0) (fun v => v {Fin.elim0})
    (facts 0 (Nat.zero_le T)).1 (facts 0 (Nat.zero_le T)).2
  have greatest : IsGreatest (attainable K s (Pass g D)) (w {Fin.elim0}) := by
    refine ⟨pass.attained hK hs fail enough hw, ?_⟩
    rw [attainable_eq_image hK hs]
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨v, hv, same⟩ := exists_mixture_rel keptBySums_eq hs enough pass.last
      (fun r => (facts _ r.isLt).1) (fun r v hv => ⟨v, (full r).symm ▸ hv, fun _ => rfl⟩) hq
      (Nat.zero_le T)
    have sub : W 0 ⊆ {v | v {Fin.elim0} ≤ w {Fin.elim0}} := most
    refine le_trans ((rowMean_pass hs hq fail).trans (same _ .start).symm).le ?_
    exact convexHull_min sub (convex_halfSpace_le ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _) hv
  refine ⟨lo, w {Fin.elim0}, lo_root, ⟨⟨w, hw, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact most v hv
  · obtain ⟨p, q, -, -, interval⟩ := rowRange hK hs (Pass g D)
    rw [interval] at least greatest ⊢
    have le : rowMean p (Pass g D) ≤ rowMean q (Pass g D) := least.1.1.trans least.1.2
    rw [least.unique (isLeast_Icc le), greatest.unique (isGreatest_Icc le)]

end Pass

/-- The pass on the entries in `C` updates its vectors once per step. -/
theorem smallPassVectors_step (C : (n : ℕ) → Set (Finset (Fin n → V))) (r : Fin T) :
    smallPassVectors K s g D C r =
      cutVertices K s D r (C r) (smallPassVectors K s g D C (r + 1)) := by
  rw [smallPassVectors, dite_eq_left r.isLt]

/-- The pass that keeps all vertices is allowed. -/
theorem prunedSmallPass_vectors (C : (n : ℕ) → Set (Finset (Fin n → V))) :
    PrunedSmallPass K s g D C (smallPassVectors K s g D C) where
  last := by rw [smallPassVectors, dite_eq_right (lt_irrefl T)]
  kept r := (smallPassVectors_step C r).subset
  dropped r v hv := ⟨v, by rwa [smallPassVectors_step C r], le_rfl⟩

/-- **A smaller calculation.** The pass needs only the entries at reachable sets of histories. -/
theorem smallerPass : SmallerPass := by
  intro V _ _ T K hK s hs g fail D
  classical
  have some := exists_posteriorRow hK hs
  refine ⟨fun C enough => ⟨⟨fun n le => (prunedSmallPass_vectors C).finite_nonempty some le,
    (prunedSmallPass_vectors C).range hK hs fail enough (smallPassVectors_step C)⟩,
    fun W pass => ⟨fun n le => pass.finite_nonempty some le, pass.least hK hs fail enough⟩⟩,
    fun r hr => ⟨nextStarts s D r fun _ => default, fun q hq v => ?_⟩⟩
  funext B
  have same (z : StepRow V r) : nextStarts s D r z B = nextStarts s D r (fun _ => default) B := by
    simp [nextStarts, nextTokens, hr]
  simp only [stepBack, same, ← Finset.sum_mul]
  rw [hq.law.sum_eq_one, one_mul]

end WhichStep.Joint
