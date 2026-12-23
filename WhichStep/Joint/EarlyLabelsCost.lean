module

public import WhichStep.Joint.EarlyGrid
public import WhichStep.Joint.EarlyLabels
public import WhichStep.Joint.EarlyLabelsCostStatement

/-! # Joint tuple laws give fixed schedules at the realized answers -/

@[expose] public section

namespace WhichStep.Joint.EarlyLabels

open Finset Basic.Probability PassGrid EarlySlots
open Classical

variable {I H X Y Z R : Type} {m M : ℕ}

private theorem area_bound (hm : 0 < m) (hM : 0 < M)
    (root : Fin M → Grid m) (list : Y → Fin M → Grid m)
    (A : Finset I) (l : I → Y) :
    0 ≤ labelArea root list A l ∧ labelArea root list A l ≤ 1 := by
  have h (j : Fin M) := EarlyGrid.cost_range hm
    (fun _ : Unit => insert none (A.image some)) ()
    (fun i => i.elim (root j) (fun u => list (l u) j))
  unfold labelArea
  refine ⟨div_nonneg (sum_nonneg fun j _ => (h j).1) (by positivity),
    (div_le_one (by positivity)).mpr ?_⟩
  calc
    _ ≤ ∑ _ : Fin M, (1 : ℝ) := sum_le_sum fun j _ => (h j).2
    _ = _ := by simp

theorem tupleScore_range [Fintype I] {n : ℕ} (hm : 0 < m) (hM : 0 < M)
    (hI : Fintype.card I + 1 ≤ n) (live : (I → R) → Finset I) (tag : Y → R)
    (root : Fin M → Grid m) (list : Y → Fin M → Grid m)
    {fixed : ℝ} {fee : Y → ℝ}
    (hc : fixed ∈ Set.Icc (0 : ℝ) 1) (hf : ∀ y, fee y ∈ Set.Icc (0 : ℝ) 1)
    (l : I → Y) :
    0 ≤ tupleScore live tag root list fixed fee l ∧
      tupleScore live tag root list fixed fee l ≤ n + (1 : ℝ) := by
  let A := live (fun i => tag (l i))
  have area := area_bound hm hM root list A l
  have cards : (A.card : ℝ) + 1 ≤ n := by
    exact_mod_cast (Nat.add_le_add_right (card_le_univ A) 1).trans hI
  have fees : (∑ i ∈ A, fee (l i)) ≤ A.card := by
    simpa using sum_le_sum (s := A) fun i _ => (hf (l i)).2
  refine ⟨add_nonneg area.1 (add_nonneg hc.1 (sum_nonneg fun i _ => (hf (l i)).1)), ?_⟩
  change labelArea root list A l + (fixed + ∑ i ∈ A, fee (l i)) ≤ _
  linarith only [cards, area.2, fees, hc.2]

private theorem schedule (idx : I ↪ H) (root : Fin M → Grid m)
    (list : Y → Fin M → Grid m) (f : I → X → Y) :
    ∃ σ : Fin M → Option (H × X) → Grid m,
      (∀ j, σ j none = root j) ∧
      ∀ i x j, σ j (some (idx i, x)) = list (f i x) j := by
  let emb := fun p : I × X => (idx p.1, p.2)
  have inj : Function.Injective emb := fun _ _ h =>
    Prod.ext (idx.injective (congrArg Prod.fst h)) (congrArg (fun p : H × X => p.2) h)
  exact ⟨fun j g => g.elim (root j)
      (Function.extend emb (fun p => list (f p.1 p.2) j) (fun _ => root j)),
    fun _ => rfl, fun i x j =>
      inj.extend_apply (fun p => list (f p.1 p.2) j) (fun _ => root j) (i, x)⟩

theorem selected_score (idx : I ↪ H) (active : (I → X) → Finset I)
    (root : Fin M → Grid m) (list : Y → Fin M → Grid m)
    (d : Option (H × X) → (Fin M → Grid m) → ℝ)
    (σ : Fin M → Option (H × X) → Grid m) (a : I → X) (l : I → Y)
    (base : ∀ j, σ j none = root j)
    (atAnswer : ∀ i j, σ j (some (idx i, a i)) = list (l i) j) :
    (∑ j, EarlyGrid.cost m (selected idx active) a (σ j)) / M +
        (∑ g ∈ selected idx active a, d g (fun j => σ j g)) =
      score active (fun x w => labelArea root list (active x) w)
        (fun i x y => d (some (idx i, x)) (list y)) a l + d none root := by
  have area : (∑ j, EarlyGrid.cost m (selected idx active) a (σ j)) / M =
      labelArea root list (active a) l := by
    unfold labelArea
    apply congrArg (· / (M : ℝ))
    refine sum_congr rfl fun j _ => congrArg PassGrid.area (Subtype.ext ?_)
    funext k
    simp [EarlyGrid.join, selected, sup_insert, sup_image, base, Function.comp_def, atAnswer]
  rw [area]
  have inj : Set.InjOn (fun i => some (idx i, a i)) ↑(active a) :=
    fun _ _ _ _ h => idx.injective (congrArg Prod.fst (Option.some.inj h))
  unfold selected score
  rw [sum_insert (by simp), sum_image inj]
  simp only [base, atAnswer]
  ring

private theorem mix_payoff [Fintype Z] [Fintype X] (q : Z → ℝ) (K : Z → X → ℝ)
    (pay : X → ℝ) :
    (∑ x, mixRows q K x * pay x) = ∑ z, q z * ∑ x, K z x * pay x := by
  simp only [mixRows, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

private theorem sum_offset [Fintype X] {p : X → ℝ} (hp : IsProbVec p)
    (g : X → ℝ) (c : ℝ) :
    (∑ x, p x * g x) + c = ∑ x, p x * (g x + c) := by
  simp only [mul_add, sum_add_distrib, ← sum_mul, hp.sum_eq_one, one_mul]

private theorem sum_constant [Fintype X] {p : X → ℝ} (hp : IsProbVec p)
    {g : X → ℝ} {c : ℝ} (h : ∀ x, p x ≠ 0 → g x = c) :
    (∑ x, p x * g x) = c := by
  calc
    _ = ∑ x, p x * c := sum_congr rfl fun x _ => by
      by_cases hx : p x = 0
      · simp [hx]
      rw [h x hx]
    _ = c := by rw [← sum_mul, hp.sum_eq_one, one_mul]

theorem realizeLabels : RealizeLabels := by
  intro D I H X Y R T _ _ _ _ _ _ _ _ _ _ _ m M N n τ s δ
    hm hM ht hs hN hD hI hY htδ hsδ idx depth read active live key tag root list d fee
    p u t J act hd hf hu down joint fits split
  let q := tensor u
  let label := fun i (z : ∀ j, T j) => read i (z (depth i))
  let cost := fun z => tupleScore live tag root list (d none root) fee (fun i => label i z)
  have law : IsProbVec q := isProbVec_tensor hu
  have lp (i : I) : pushMass (label i) q = pushMass (read i) (u (depth i)) := by
    change pushMass (read i ∘ fun z => z (depth i)) (tensor u) = _
    rw [← pushMass_comp, pushMass_eval_tensor_of_normalized u _
      (fun j _ => (hu j).sum_eq_one)]
  obtain ⟨low, high⟩ := productRounding hu hN hs (b := (n : ℝ) + 1) (by positivity)
    down cost (fun z => tupleScore_range hm hM hI live tag root list (hd none root) hf _)
  obtain ⟨K, f, hk, marg, allowed, used, bound⟩ := fixedLabels
    (label := label) (p := p) (J := J) law ht (fun i => by rw [lp]; exact joint i) split
  obtain ⟨σ, base, answer⟩ := schedule idx root list f
  let B := fun z => tensor (fun i => K i (label i z))
  let W := mixRows q B
  have wk : IsRowStochastic B := fun z => isProbVec_tensor (fun i => hk i (label i z))
  have hw : IsProbVec W := isProbVec_mixRows wk law
  refine ⟨low, K, σ, hk, base, fun i x hx => ⟨f i x, allowed i x hx, answer i x⟩,
    hw, ?_, ?_⟩
  · intro i
    funext x
    let g := fun b : X => if b = x then (1 : ℝ) else 0
    have h := conditional_mean q label K hk i g
    rw [marg, ← mix_payoff q B (fun a => g (a i))] at h
    change pushMass (fun a => a i) (mixRows q B) x = p i x
    simpa [pushMass, g, mul_ite] using h
  let area := fun (a : I → X) l => labelArea root list (active a) l
  let price := fun (i : I) (x : X) y => d (some (idx i, x)) (list y)
  let evaluate := score active area price
  let F := fun a => evaluate a (fun i => f i (a i))
  let G := fun z a => evaluate a (fun i => label i z)
  have fixed : slotCost W (selected idx active) (EarlyGrid.cost m (selected idx active)) d σ =
      (∑ z, q z * ∑ a, B z a * F a) + d none root := by
    rw [← mix_payoff, sum_offset hw]
    exact sum_congr rfl fun a _ => congrArg (W a * ·) (selected_score idx active root list
      d σ a (fun i => f i (a i)) base (fun i => answer i _))
  have tuples : (∑ z, q z * ∑ a, B z a * G z a) + d none root =
      ∑ z, q z * cost z := by
    rw [sum_offset law]
    refine sum_congr rfl fun z _ => ?_
    by_cases hz : q z = 0
    · simp [hz]
    rw [sum_offset (wk z)]
    refine congrArg (q z * ·) (sum_constant (wk z) ?_)
    intro a ha
    have hit (i : I) := fits i (a i) (label i z)
      (used z hz i _ (fun zero => ha (prod_eq_zero (mem_univ i) zero)))
    have eq := (act a).trans (congrArg live (funext fun i => (hit i).1))
    simp only [G, evaluate, area, price, score, eq, fun i => (hit i).2, cost, tupleScore]
    ring
  have aerr : 2 * (Fintype.card I : ℝ) * Fintype.card Y * τ ≤ δ := by
    refine le_trans ?_ htδ
    have hi : Fintype.card I ≤ n := by omega
    gcongr
  have berr : ((n : ℝ) + 1) * Fintype.card D * N * s ≤ δ := by
    refine le_trans ?_ hsδ
    gcongr
  have move : (∑ z, q z * ∑ a, B z a * F a) ≤
      (∑ z, q z * ∑ a, B z a * G z a) + 2 * Fintype.card I * Fintype.card Y * τ :=
    bound active area price (fun a l => area_bound hm hM root list (active a) l)
      (fun _ _ _ => hd _ _)
  change slotCost W _ _ d σ ≤ (∑ z, tensor t z * cost z) + 2 * δ
  rw [fixed]
  change (∑ z, q z * cost z) ≤ _ at high
  linarith only [move, tuples, high, aerr, berr]

/-- If the tuple records exactly the selected lists, penalties and special identities,
its expected score under the image law is the slot cost of the original schedule. -/
theorem tupleScore_eq {T : Type} [Fintype Z] [Fintype T] [DecidableEq T]
    (idx : I ↪ H) (active : (I → X) → Finset I) (live : (I → R) → Finset I)
    (tag : Y → R) (list : Y → Fin M → Grid m) (fee : Y → ℝ)
    (d : Option (H × X) → (Fin M → Grid m) → ℝ)
    (σ : Fin M → Option (H × X) → Grid m)
    (S : Z → Finset (Option (H × X))) (a : Z → I → X) (label : T → I → Y)
    {q : Z → ℝ} {u : T → ℝ} {tuple : Z → T}
    (law : pushMass tuple q = u)
    (sel : ∀ z, S z = selected idx active (a z))
    (act : ∀ z, active (a z) = live (fun i => tag (label (tuple z) i)))
    (schedules : ∀ z i j, σ j (some (idx i, a z i)) = list (label (tuple z) i) j)
    (price : ∀ z i, d (some (idx i, a z i)) (list (label (tuple z) i)) =
      fee (label (tuple z) i)) :
    (∑ t, u t * tupleScore live tag (fun j => σ j none) list (d none (fun j => σ j none))
      fee (label t)) = slotCost q S (EarlyGrid.cost m S) d σ := by
  rw [← law, pushMass_integral tuple q (fun t =>
    tupleScore live tag (fun j => σ j none) list (d none (fun j => σ j none)) fee (label t))]
  unfold slotCost
  refine sum_congr rfl fun z _ => congrArg (q z * ·) ?_
  have eq := selected_score idx active (fun j => σ j none) list d σ (a z)
    (label (tuple z)) (fun _ => rfl) (schedules z)
  unfold EarlyGrid.cost at eq ⊢
  simp only [sel z, eq, score, act z, price z, tupleScore]
  ring

end WhichStep.Joint.EarlyLabels
