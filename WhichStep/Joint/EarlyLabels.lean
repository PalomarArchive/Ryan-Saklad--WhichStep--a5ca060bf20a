module

public import WhichStep.Basic.Analysis
public import WhichStep.Basic.Coupling2
public import WhichStep.Joint.EarlyLabelsStatement

/-! # Cost of discretizing early tuples and fixing one label per answer -/

@[expose] public section

namespace WhichStep.Joint.EarlyLabels

open Finset Basic.Probability Basic.Coupling
open Basic.Analysis (one_sub_prod_le_sum_one_sub)

theorem productRounding : ProductRounding := by
  intro D T _ _ _ p t s b N hp hN hs hb h c hc
  have nn (j a) := (h j a).1
  have hi (j) : ∑ a, t j a ≤ 1 :=
    (sum_le_sum fun a _ => (h j a).2.1).trans_eq (hp j).sum_eq_one
  have small (j) : 1 - ∑ a, t j a ≤ N * s := by
    rw [← (hp j).sum_eq_one, ← sum_sub_distrib]
    calc
      _ ≤ ∑ _a : T j, s := sum_le_sum fun a _ => by linarith [(h j a).2.2]
      _ ≤ N * s := by
        simp only [sum_const, card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN j) hs
  have mass : 1 - ∑ z, tensor t z ≤ Fintype.card D * N * s := by
    rw [tensor_sum]
    refine (one_sub_prod_le_sum_one_sub univ (fun j => ∑ a, t j a)
      (fun j _ => sum_nonneg fun a _ => nn j a) (fun j _ => hi j)).trans ?_
    simpa only [sum_const, card_univ, nsmul_eq_mul, mul_assoc] using
      (sum_le_sum (s := univ) fun j _ => small j)
  have le (z : ∀ j, T j) : tensor t z ≤ tensor p z :=
    prod_le_prod₀ (fun j _ => nn j _) (fun j _ => (h j (z j)).2.1)
  refine ⟨sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (le z) (hc z).1, ?_⟩
  rw [add_comm, ← sub_le_iff_le_add, ← sum_sub_distrib]
  calc
    _ ≤ ∑ z, (tensor p z - tensor t z) * b := sum_le_sum fun z _ => by
      rw [← sub_mul]
      exact mul_le_mul_of_nonneg_left (hc z).2 (sub_nonneg.mpr (le z))
    _ ≤ _ := by
      rw [← sum_mul, sum_sub_distrib, (isProbVec_tensor hp).sum_eq_one]
      exact (mul_le_mul_of_nonneg_right mass hb).trans_eq (by ring)

section Vertex

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {p : X → ℝ} {q : Y → ℝ} {J : X → Y → ℝ}

/-- A positive-weight member of the convex decomposition preserves forbidden cells.
Minimizing cost among those members also preserves the objective inequality. -/
private theorem vertex_on_support (hp : IsProbVec p) (joint : IsCoupling p q J)
    (w : X → Y → ℝ) :
    ∃ L ∈ {L | IsCoupling p q L}.extremePoints ℝ,
      (∀ x y, L x y ≠ 0 → J x y ≠ 0) ∧
      (∑ x, ∑ y, L x y * w x y) ≤ (∑ x, ∑ y, J x y * w x y) := by
  have mem : (fun r : X × Y => J r.1 r.2) ∈ convexHull ℝ ((transport p q).extremePoints ℝ) := by
    rw [transport_convexHull_vertices]
    exact (mem_transport p q hp.sum_eq_one _).mpr joint
  obtain ⟨I, _, a, m, nn, one, hm, avg⟩ := mem_convexHull_iff_exists_fintype.mp mem
  let cost : (X × Y → ℝ) →ₗ[ℝ] ℝ := ∑ r, w r.1 r.2 • LinearMap.proj r
  have eval (z : X × Y → ℝ) : cost z = ∑ x, ∑ y, z (x,y) * w x y := by
    simp [cost, Fintype.sum_prod_type, mul_comm]
  have low : ∃ i, 0 < a i ∧ cost (m i) ≤ cost (fun r => J r.1 r.2) := by
    by_contra! expensive
    have different : ∃ i, 0 < a i := by
      by_contra! none
      linarith [sum_nonpos (s := univ) fun i _ => none i]
    obtain ⟨i, pos⟩ := different
    have gt : ∑ j, a j * cost (fun r => J r.1 r.2) < ∑ j, a j * cost (m j) := by
      refine sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ _,
        mul_lt_mul_of_pos_left (expensive i pos) pos⟩
      rcases (nn j).eq_or_lt with hz | hpos
      · simp [← hz]
      exact mul_le_mul_of_nonneg_left (expensive j hpos).le (nn j)
    have same := congrArg cost avg
    simp only [map_sum, map_smul, smul_eq_mul] at same
    rw [← sum_mul, one, one_mul, same] at gt
    exact (lt_irrefl _) gt
  obtain ⟨i, pos, low⟩ := low
  refine ⟨fun x y => m i (x,y),
    (mem_extremePoints_isCoupling_iff hp.sum_eq_one).mpr (hm i), ?_, ?_⟩
  · intro x y ne
    have nnm (j) := ((mem_transport p q hp.sum_eq_one _).mp (hm j).1).nonneg x y
    let project : (X × Y → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (x,y)
    have h := congrArg project avg
    simp only [map_sum, map_smul, smul_eq_mul] at h
    exact ((mul_pos pos (lt_of_le_of_ne (nnm i) ne.symm)).trans_le
      ((single_le_sum (fun j _ => mul_nonneg (nn j) (nnm j)) (mem_univ i)).trans_eq h)).ne'
  · simpa only [eval] using low

/-- Choose one supported label at each answer. A split has a second positive cell,
so the acyclic support cannot split more answers than the number of labels. -/
private theorem few_splits (hp : IsProbVec p)
    (extreme : J ∈ {J | IsCoupling p q J}.extremePoints ℝ)
    (f : X → Y) (valid : ∀ x, p x ≠ 0 → J x (f x) ≠ 0)
    (A : Finset X) (mem : ∀ x, x ∈ A ↔ ∃ y, J x y ≠ 0 ∧ f x ≠ y) :
    A.card ≤ Fintype.card Y := by
  classical
  by_cases ha : A.Nonempty
  · let S := univ.filter fun c : X × Y => J c.1 c.2 ≠ 0
    let B := S.filter fun c => c.1 ∈ A
    have row (x) (hx : x ∈ A) : 2 ≤ (B.filter fun c => c.1 = x).card := by
      obtain ⟨y, hy, ne⟩ := (mem x).mp hx
      have hnx : p x ≠ 0 := fun e => hy (extreme.1.eq_zero_of_left_eq_zero e y)
      exact one_lt_card.mpr ⟨(x,f x), by simp [B, S, hx, valid _ hnx],
        (x,y), by simp [B, S, hx, hy], by simp [ne]⟩
    have rows : B.image Prod.fst = A := by
      ext x
      constructor
      · rintro h
        obtain ⟨c, hc, rfl⟩ := mem_image.mp h
        exact (mem_filter.mp hc).2
      · intro h
        obtain ⟨c, hc⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (row x h))
        exact mem_image.mpr ⟨c, (mem_filter.mp hc).1, (mem_filter.mp hc).2⟩
    have twice : 2 * A.card ≤ B.card := by
      rw [card_eq_sum_card_image Prod.fst B, rows]
      simpa [mul_comm] using sum_le_sum (s := A) (fun x hx => row x hx)
    have nonempty : B.Nonempty := card_pos.mp (by
      have := card_pos.mpr ha
      omega)
    have bound := cellForest_of_extreme hp.sum_eq_one extreme B
      (filter_subset _ S) nonempty
    rw [rows] at bound
    have := card_le_univ (B.image Prod.snd)
    omega
  · simp [not_nonempty_iff_eq_empty.mp ha]

end Vertex

theorem sparseAllocation : SparseAllocation := by
  classical
  intro X Y _ _ _ p q J hp hJ w
  obtain ⟨L, ext, sub, cost⟩ := vertex_on_support hp hJ w
  have pick (x) : ∃ y, p x ≠ 0 → L x y ≠ 0 := by
    by_cases h : p x = 0
    · exact ⟨Classical.arbitrary Y, by simp [h]⟩
    by_contra! none
    exact h ((ext.1.row x).symm.trans (sum_eq_zero fun y _ => (none y).2))
  choose f hf using pick
  let A := univ.filter fun x => ∃ y, L x y ≠ 0 ∧ f x ≠ y
  have mem (x) : x ∈ A ↔ ∃ y, L x y ≠ 0 ∧ f x ≠ y := by simp [A]
  exact ⟨L, f, A, ext.1, sub, cost, hf, few_splits hp ext f hf A mem, mem⟩

section Cost

variable {I X Y Z : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq Y]

omit [Fintype X] [Fintype Y] [DecidableEq I] [DecidableEq Y] in
private theorem score_le (active : (I → X) → Finset I)
    (area : (I → X) → (I → Y) → ℝ) (penalty : I → X → Y → ℝ)
    (ha : ∀ a l, 0 ≤ area a l ∧ area a l ≤ 1)
    (hd : ∀ i x l, 0 ≤ penalty i x l ∧ penalty i x l ≤ 1)
    (a : I → X) (l l' : I → Y) (e : I → ℝ) (hn : ∀ i, 0 ≤ e i)
    (miss : ∀ i, l' i ≠ l i → 1 ≤ e i) :
    score active area penalty a l' ≤ score active area penalty a l + 2 * ∑ i, e i := by
  have top : area a l' ≤ area a l + ∑ i, e i := by
    by_cases eq : l' = l
    · exact eq ▸ le_add_of_nonneg_right (sum_nonneg fun i _ => hn i)
    obtain ⟨i, ne⟩ := Function.ne_iff.mp eq
    have one := (miss i ne).trans (single_le_sum (fun j _ => hn j) (mem_univ i))
    linarith [(ha a l').2, (ha a l).1]
  have other : (∑ i ∈ active a, penalty i (a i) (l' i)) ≤
      (∑ i ∈ active a, penalty i (a i) (l i)) + ∑ i, e i := by
    refine le_trans ?_ (add_le_add le_rfl
      (sum_le_sum_of_subset_of_nonneg (subset_univ (active a)) (fun i _ _ => hn i)))
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases eq : l' i = l i
    · rw [eq]
      exact le_add_of_nonneg_right (hn i)
    linarith [(hd i (a i) (l' i)).2, (hd i (a i) (l i)).1, miss i eq]
  unfold score
  linarith

open Classical in
/-- Under a common draw of the tuple, the conditional products still give the prescribed
one-row marginals. -/
theorem conditional_mean (q : Z → ℝ) (label : I → Z → Y) (K : I → Y → X → ℝ)
    (hk : ∀ i, IsRowStochastic (K i)) (i : I) (g : X → ℝ) :
    (∑ z, q z * ∑ a, tensor (fun j => K j (label j z)) a * g (a i)) =
      ∑ x, mixRows (pushMass (label i) q) (K i) x * g x := by
  classical
  simp only [mixRows, sum_mul, mul_assoc]
  rw [sum_comm (s := univ (α := X))]
  simp_rw [← mul_sum]
  rw [pushMass_integral (label i) q (fun y => ∑ x, K i y x * g x)]
  refine sum_congr rfl fun z _ => congrArg (q z * ·) ?_
  let d := fun j => K j (label j z)
  have marg := pushMass_eval_tensor_of_normalized d i (fun j _ => (hk j).sum_eq_one _)
  exact (pushMass_integral (fun a : I → X => a i) (tensor d) g).symm.trans
    (by rw [marg])

variable {K : I → Y → X → ℝ} {q : Z → ℝ} {label : I → Z → Y}
  {p : I → X → ℝ} {f : I → X → Y} {A : I → Finset X} {τ : ℝ}

private theorem total_loss (hq : IsProbVec q) (ht : 0 ≤ τ)
    (hk : ∀ i, IsRowStochastic (K i))
    (marg : ∀ i, mixRows (pushMass (label i) q) (K i) = p i)
    (small : ∀ i x, x ∈ A i → p i x ≤ τ)
    (card : ∀ i, (A i).card ≤ Fintype.card Y)
    (change : ∀ z, q z ≠ 0 → ∀ a, tensor (fun j => K j (label j z)) a ≠ 0 →
      ∀ i, f i (a i) ≠ label i z → a i ∈ A i)
    (active : (I → X) → Finset I) (area : (I → X) → (I → Y) → ℝ)
    (penalty : I → X → Y → ℝ)
    (ha : ∀ a l, 0 ≤ area a l ∧ area a l ≤ 1)
    (hd : ∀ i x l, 0 ≤ penalty i x l ∧ penalty i x l ≤ 1) :
    (∑ z, q z * ∑ a, tensor (fun i => K i (label i z)) a *
        score active area penalty a (fun i => f i (a i))) ≤
      (∑ z, q z * ∑ a, tensor (fun i => K i (label i z)) a *
        score active area penalty a (fun i => label i z)) +
        2 * Fintype.card I * Fintype.card Y * τ := by
  classical
  let B (z : Z) := tensor (fun i => K i (label i z))
  let e (i : I) (x : X) : ℝ := if x ∈ A i then 1 else 0
  have mean (i : I) :
      (∑ z, q z * ∑ a, B z a * e i (a i)) ≤ Fintype.card Y * τ := by
    rw [show (∑ z, q z * ∑ a, B z a * e i (a i)) = _ from
      conditional_mean q label K hk i (e i), marg]
    simp only [e, mul_ite, mul_one, mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]
    calc
      _ ≤ ∑ _x ∈ A i, τ := sum_le_sum (small i)
      _ ≤ Fintype.card Y * τ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card i) ht
  have loss : (∑ z, q z * ∑ a, B z a * (2 * ∑ i, e i (a i))) ≤
      2 * Fintype.card I * Fintype.card Y * τ := by
    have reord : (∑ z, q z * ∑ a, B z a * ∑ i, e i (a i)) =
        ∑ i, ∑ z, q z * ∑ a, B z a * e i (a i) := by
      simp only [mul_sum]
      rw [sum_comm (s := univ (α := I))]
      exact sum_congr rfl fun z _ => sum_comm
    have all := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun i _ => mean i)
      (by norm_num : (0 : ℝ) ≤ 2)
    simp only [sum_const, card_univ, nsmul_eq_mul] at all
    rw [← reord] at all
    simpa only [mul_sum, mul_assoc, mul_left_comm, mul_comm] using all
  refine le_trans ?_ (add_le_add le_rfl loss)
  rw [← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  by_cases hz : q z = 0
  · simp [hz]
  rw [← mul_add, ← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_) (hq.nonneg _)
  by_cases hb : B z a = 0
  · simp [show tensor (fun i => K i (label i z)) a = 0 from hb, hb]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (score_le active area penalty ha hd a _ _
    (fun i => e i (a i)) (fun i => by simp [e]; split <;> norm_num)
    (fun i h => by simp [e, change z hz a hb i h]))
    (tensor_nonneg _ (fun j => (hk j).nonneg (label j z)) a)

end Cost

theorem fixedLabels : FixedLabels := by
  intro I X Y Z _ _ _ _ _ _ _ _ p q J label τ hq ht joint split
  classical
  have hp (i) : IsProbVec (p i) :=
    (joint i).isProbVec_left ((joint i).sum_eq.trans
      ((pushMass_sum (label i) q).trans hq.sum_eq_one))
  choose L f A hL sub _cost hf card mem using
    fun i => sparseAllocation (hp i) (joint i) (fun _ _ => 0)
  choose K hk cell marg using fun i => (hL i).transpose.exists_isRowStochastic_jointMass
  have used (z) (hz : q z ≠ 0) (i x) (hx : K i (label i z) x ≠ 0) :
      L i x (label i z) ≠ 0 := by
    have pos := (lt_of_le_of_ne (hq.nonneg _) hz.symm).trans_le
      (le_pushMass_apply hq.nonneg (label i) z)
    change (fun y x => L i x y) (label i z) x ≠ 0
    rw [cell]
    exact mul_ne_zero pos.ne' hx
  refine ⟨K, f, hk, fun i => (marg i).symm, fun i x hx => sub i x _ (hf i x hx),
    fun z hz i x hx => sub i x _ (used z hz i x hx), ?_⟩
  have small (i x) (hx : x ∈ A i) : p i x ≤ τ := by
    obtain ⟨y, nz, ne⟩ := (mem i x).mp hx
    have large : p i x ≠ 0 := fun h => nz ((hL i).eq_zero_of_left_eq_zero h _)
    exact split i x _ y (sub i _ _ (hf i _ large)) (sub i _ _ nz) ne
  refine total_loss hq ht hk (fun i => (marg i).symm) small card ?_
  intro z hz a ha i h
  refine (mem i _).mpr ⟨label i z, used _ hz i _ ?_, h⟩
  intro zero
  exact ha (prod_eq_zero (mem_univ i) zero)

end WhichStep.Joint.EarlyLabels
