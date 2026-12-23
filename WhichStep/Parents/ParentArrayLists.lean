module

public import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
public import WhichStep.Basic.Probability2
public import WhichStep.Parents.ParentLowerBounds

/-! # One list of arrays finds a given parent with high probability

A list of arrays with a small value of `arrayMiss` shows many patterns on most sets of `r` columns.
Permute the columns of all arrays by one uniform permutation. Then a fixed set of `r` columns that
contains the parents becomes a uniform one. Flip each array by its own uniform vector. Then a
fixed pattern on these columns becomes a uniform one. So each array shows the two patterns that
witness a parent on its unit with a probability that depends only on its share of patterns.

* `Shows f S i M`: two rows of `M` agree on `S` except at `i` and get different answers.
* `blank_le`: an array that shows the share `μ ≥ 1/2` of all patterns fails on a random unit with
  probability at most `1 - γ (2μ - 1)`.
* `list_miss`: the probability that a list with `c` rows does not show a given parent is at most
  the square root of `arrayMiss · exp (4 γ c / 2^r)`.

Arrays with fewer than `3/4 · 2^r` rows are left out. This costs only the exponential factor and
bounds the number of units.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset Basic.Probability

variable {I : Type*} [Fintype I] [DecidableEq I]

/-! ### Permuting columns and flipping entries -/

/-- Permute the columns of a row and flip some of them. Column `i` of the new row is column `π i`
of the old one, flipped if `v i` is true. -/
def place (π : Equiv.Perm I) (v x : I → Bool) : I → Bool := fun i => xor (x (π i)) (v i)

omit [DecidableEq I] in
/-- A placed array shows the pattern of `c` on `A` exactly if the permuted array shows the pattern
of `c` flipped by `v`. -/
theorem view_mem_place (π : Equiv.Perm I) (v c : I → Bool) (M : Finset (I → Bool))
    (A : Finset I) : view A c ∈ (M.image (place π v)).image (view A) ↔
      view A (fun i => xor (c i) (v i)) ∈ (M.image fun x => x ∘ π).image (view A) := by
  simp only [mem_image, exists_exists_and_eq_and]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  simp only [funext_iff, view, place, Function.comp_apply]
  refine forall_congr' fun k => ?_
  cases x (π k) <;> cases v k <;> cases c k <;> simp

omit [DecidableEq I] in
/-- Permuting the columns permutes the sets of columns. -/
theorem seen_comp_perm (M : Finset (I → Bool)) (π : Equiv.Perm I) (A : Finset I) :
    seen (M.image fun x => x ∘ π) A = seen M (A.map π.toEmbedding) := by
  have mem (a : A) : π a ∈ A.map π.toEmbedding := mem_map_of_mem _ a.2
  let e : (A.map π.toEmbedding → Bool) → A → Bool := fun p a => p ⟨π a, mem a⟩
  have inj : Function.Injective e := by
    intro p q eq
    funext ⟨b, hb⟩
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hb
    exact congrFun eq ⟨a, ha⟩
  have eq : (M.image fun x => x ∘ π).image (view A) =
      (M.image (view (A.map π.toEmbedding))).image e := by
    rw [image_image, image_image]
    rfl
  rw [seen, seen, eq, card_image_of_injective _ inj, card_map]

/-- With uniform flips a fixed pattern on `A` is missing with the share of patterns that the
permuted array does not show. -/
theorem mean_missing (π : Equiv.Perm I) (c : I → Bool) (M : Finset (I → Bool)) (A : Finset I) :
    ∑ v, uniformVec (I → Bool) v *
      (if view A c ∈ (M.image (place π v)).image (view A) then 0 else 1) =
      1 - seen M (A.map π.toEmbedding) := by
  have inv : Function.Involutive fun (v : I → Bool) i => xor (c i) (v i) := by
    intro v
    funext i
    simp
  have hit : ∑ v, (if view A c ∈ (M.image (place π v)).image (view A)
      then uniformVec (I → Bool) v else 0) = seen M (A.map π.toEmbedding) := by
    rw [← seen_comp_perm, ← uniform_seen]
    refine Eq.trans ?_ (Equiv.sum_comp inv.toPerm fun v =>
      if view A v ∈ (M.image fun x => x ∘ π).image (view A) then uniformVec (I → Bool) v else 0)
    refine sum_congr rfl fun v _ => ?_
    simp only [view_mem_place, uniformVec_apply]
    rfl
  rw [← hit, ← (isProbVec_uniformVec (α := I → Bool)).sum_eq_one, ← sum_sub_distrib]
  exact sum_congr rfl fun v _ => by split_ifs <;> simp

/-! ### One array on one unit -/

section Unit

variable {Y : Type*}

/-- The array `M` shows input `i` on a unit with the table `f`: two of its rows agree on all other
inputs in `S` and get different answers. -/
def Shows (f : (I → Bool) → Y) (S : Finset I) (i : I) (M : Finset (I → Bool)) : Prop :=
  ∃ x ∈ M, ∃ y ∈ M, (∀ k ∈ S, k ≠ i → x k = y k) ∧ f x ≠ f y

open Classical in
/-- On a unit where `i` is pivotal, two patterns on `A ⊇ S` suffice to show it. An array that
contains the share `μ` of all patterns on the permuted columns of `A` misses one of them with
probability at most `2 (1 - μ)`. -/
theorem mean_not_shows_le {f : (I → Bool) → Y} {S A : Finset I} {i : I}
    (dep : DependsOn f (S : Set I)) (pivot : Pivotal f i) (sub : S ⊆ A) (π : Equiv.Perm I)
    (M : Finset (I → Bool)) :
    ∑ v, uniformVec (I → Bool) v * (if Shows f S i (M.image (place π v)) then 0 else 1) ≤
      2 * (1 - seen M (A.map π.toEmbedding)) := by
  obtain ⟨c, a, ne⟩ := (pivotal_iff_essential f i).mp pivot
  rw [two_mul]
  nth_rw 1 [← mean_missing π c M A]
  rw [← mean_missing π (Function.update c i a) M A, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (uniformVec_pos v).le
  by_cases h₁ : view A c ∈ (M.image (place π v)).image (view A)
  · by_cases h₂ : view A (Function.update c i a) ∈ (M.image (place π v)).image (view A)
    · obtain ⟨x, hx, ex⟩ := mem_image.mp h₁
      obtain ⟨y, hy, ey⟩ := mem_image.mp h₂
      have atx (k : I) (hk : k ∈ S) : x k = c k := congrFun ex ⟨k, sub hk⟩
      have aty (k : I) (hk : k ∈ S) : y k = Function.update c i a k := congrFun ey ⟨k, sub hk⟩
      have shown : Shows f S i (M.image (place π v)) := by
        refine ⟨x, hx, y, hy, fun k hk hki => ?_, ?_⟩
        · rw [atx k hk, aty k hk, Function.update_of_ne hki]
        · rw [dep fun k hk => atx k hk, dep fun k hk => aty k hk]
          exact ne.symm
      simp [shown, h₁, h₂]
    · simp only [h₁, h₂, ite_true, ite_false, zero_add]
      split_ifs <;> norm_num
  · simp only [h₁, ite_false]
    split_ifs <;> norm_num

variable {U : Type*} [Fintype U] {F : U → (I → Bool) → Y} {w : U → ℝ} {S : Finset I} {γ : ℝ}

open Classical in
/-- The probability, over the unit and the flips, that one placed array does not show `i`. -/
noncomputable def blank (F : U → (I → Bool) → Y) (w : U → ℝ) (S : Finset I) (i : I)
    (π : Equiv.Perm I) (M : Finset (I → Bool)) : ℝ :=
  ∑ v, uniformVec (I → Bool) v *
    ∑ u, w u * (if Shows (F u) S i (M.image (place π v)) then 0 else 1)

theorem blank_nonneg (law : IsProbVec w) (i : I) (π : Equiv.Perm I) (M : Finset (I → Bool)) :
    0 ≤ blank F w S i π M := by
  refine sum_nonneg fun v _ => mul_nonneg (uniformVec_pos v).le
    (sum_nonneg fun u _ => mul_nonneg (law.nonneg u) ?_)
  split_ifs <;> norm_num

theorem blank_le_one (law : IsProbVec w) (i : I) (π : Equiv.Perm I) (M : Finset (I → Bool)) :
    blank F w S i π M ≤ 1 := by
  classical
  have hv := isProbVec_uniformVec (α := I → Bool)
  calc blank F w S i π M ≤ ∑ v, uniformVec (I → Bool) v * ∑ u, w u * 1 := by
        refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
          (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (law.nonneg u)) (hv.nonneg v)
        split_ifs <;> norm_num
    _ = 1 := by simp only [mul_one, law.sum_eq_one, hv.sum_eq_one]

/-- Averaged over the units, an array that shows a share `μ ≥ 1/2` of the patterns fails with
probability at most `1 - γ (2μ - 1)`. -/
theorem blank_le (law : IsProbVec w) (signal : ParentSignal F w S γ) {i : I} (hi : i ∈ S)
    {A : Finset I} (sub : S ⊆ A) (π : Equiv.Perm I) (M : Finset (I → Bool))
    (half : 1 / 2 ≤ seen M (A.map π.toEmbedding)) :
    blank F w S i π M ≤ 1 - γ * (2 * seen M (A.map π.toEmbedding) - 1) := by
  classical
  set μ := seen M (A.map π.toEmbedding)
  have hv := isProbVec_uniformVec (α := I → Bool)
  have swap : blank F w S i π M = ∑ u, w u * ∑ v, uniformVec (I → Bool) v *
      (if Shows (F u) S i (M.image (place π v)) then 0 else 1) := by
    simp only [blank, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  have each (u : U) : w u * ∑ v, uniformVec (I → Bool) v *
      (if Shows (F u) S i (M.image (place π v)) then 0 else 1) ≤
      w u - (if Pivotal (F u) i then w u else 0) * (2 * μ - 1) := by
    rcases (law.nonneg u).eq_or_lt with zero | pos
    · simp [← zero]
    split_ifs with piv
    · have := mul_le_mul_of_nonneg_left
        (mean_not_shows_le (signal.1 u pos) piv sub π M) pos.le
      linarith
    · have : ∑ v, uniformVec (I → Bool) v *
          (if Shows (F u) S i (M.image (place π v)) then (0 : ℝ) else 1) ≤ 1 := by
        refine (sum_le_sum fun v _ => ?_).trans hv.sum_eq_one.le
        have := hv.nonneg v
        split_ifs <;> linarith
      nlinarith
  rw [swap]
  refine (sum_le_sum fun u _ => each u).trans ?_
  rw [sum_sub_distrib, law.sum_eq_one, ← sum_mul]
  have := mul_le_mul_of_nonneg_right (signal.2 i hi) (show 0 ≤ 2 * μ - 1 by linarith)
  linarith

/-- Arrays with fewer than three quarters of `2^r` rows are left out. -/
def keepLarge (r : ℕ) {J : Type*} (M : J → Finset (I → Bool)) (j : J) : Finset (I → Bool) :=
  if 3 * 2 ^ r ≤ 4 * #(M j) then M j else ∅

/-- The square of the failure probability of one array is at most its factor in `arrayMiss`, up to
the correction `exp (4 γ μ)` that pays for arrays with few patterns. -/
theorem blank_sq_le (law : IsProbVec w) (signal : ParentSignal F w S γ) (h0 : 0 ≤ γ)
    (h1 : γ ≤ 1) {i : I} (hi : i ∈ S) {A : Finset I} (sub : S ⊆ A) (π : Equiv.Perm I) {r : ℕ}
    (size : #A = r) {J : Type*} (M : J → Finset (I → Bool)) (j : J) :
    blank F w S i π (keepLarge r M j) ^ 2 ≤
      (1 - γ * seen (M j) (A.map π.toEmbedding)) *
        Real.exp (4 * (γ * seen (M j) (A.map π.toEmbedding))) := by
  set μ := seen (M j) (A.map π.toEmbedding) with hμ
  have μ0 : 0 ≤ μ := seen_nonneg _ _
  have μ1 : μ ≤ 1 := seen_le_one _ _
  have b0 := blank_nonneg (F := F) (S := S) law i π (keepLarge r M j)
  have b1 := blank_le_one (F := F) (S := S) law i π (keepLarge r M j)
  rcases le_or_gt (3 / 4) μ with big | small
  · have count : μ ≤ #(M j) / 2 ^ r := by
      have := seen_le (M j) (A.map π.toEmbedding)
      rwa [card_map, size] at this
    have keep : keepLarge r M j = M j := by
      refine ite_eq_left ?_
      have := big.trans count
      rw [div_le_div_iff₀ (by norm_num) (by positivity)] at this
      exact_mod_cast (by linarith : (3 : ℝ) * 2 ^ r ≤ 4 * #(M j))
    rw [keep] at b0 b1 ⊢
    have b := blank_le law signal hi sub π (M j) (by linarith)
    rw [← hμ] at b
    have e : 1 ≤ Real.exp (4 * (γ * μ)) := Real.one_le_exp (by positivity)
    have p : 0 ≤ 1 - γ * μ := by nlinarith
    have sq : blank F w S i π (M j) ^ 2 ≤ 1 - γ * μ := by
      have s1 : blank F w S i π (M j) ^ 2 ≤ (1 - γ * (2 * μ - 1)) ^ 2 :=
        pow_le_pow_left₀ b0 b 2
      have s2 : (2 * μ - 1) ^ 2 ≤ 3 * μ - 2 := by nlinarith
      have s3 : γ ^ 2 * (2 * μ - 1) ^ 2 ≤ γ * (3 * μ - 2) := by
        have : γ ^ 2 ≤ γ := by nlinarith
        calc γ ^ 2 * (2 * μ - 1) ^ 2 ≤ γ * (2 * μ - 1) ^ 2 :=
              mul_le_mul_of_nonneg_right this (sq_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_left s2 h0
      nlinarith
    nlinarith
  · have t0 : 0 ≤ γ * μ := mul_nonneg h0 μ0
    have t1 : γ * μ ≤ 3 / 4 := by nlinarith
    have key : 1 ≤ (1 - γ * μ) * Real.exp (4 * (γ * μ)) := by
      set t := γ * μ
      have quad : 1 + 4 * t + (4 * t) ^ 2 / 2 ≤ Real.exp (4 * t) :=
        Real.quadratic_le_exp_of_nonneg (by linarith)
      have p : 0 ≤ 1 - t := by linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_left quad p)
      nlinarith [mul_nonneg t0 (sub_nonneg.mpr t1), mul_nonneg t0 t0,
        mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.mpr t1)]
    nlinarith

end Unit

/-! ### A whole list -/

/-- A uniform permutation sends a fixed set of `r` columns to a uniform one. -/
theorem mean_perm_map {A : Finset I} {r : ℕ} (size : #A = r) (g : Finset I → ℝ) :
    ∑ π, uniformVec (Equiv.Perm I) π * g (A.map π.toEmbedding) =
      (∑ A' ∈ univ.powersetCard r, g A') / (Fintype.card I).choose r := by
  classical
  have := Set.powersetCard.isPretransitive (α := I) (n := r)
  let A₀ : Set.powersetCard I r := ⟨A, size⟩
  have push := pushMass_smul_uniformVec (G := Equiv.Perm I) (X := Set.powersetCard I r) A₀
  have mean := pushMass_integral (fun τ : Equiv.Perm I => τ • A₀) (uniformVec (Equiv.Perm I))
    fun B : Set.powersetCard I r => g B
  rw [push] at mean
  have image (π : Equiv.Perm I) :
      A.map π.toEmbedding = ((π • A₀ : Set.powersetCard I r) : Finset I) := by
    rw [Set.powersetCard.coe_smul]
    ext x
    simp only [mem_map, mem_smul_finset, A₀]
    rfl
  simp only [image]
  rw [← mean]
  have total : ∑ B : Set.powersetCard I r, g B = ∑ A' ∈ univ.powersetCard r, g A' := by
    refine (sum_subtype _ (fun B => ?_) g).symm
    simp [Set.powersetCard]
  have card : Fintype.card (Set.powersetCard I r) = (Fintype.card I).choose r := by
    rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card]
  simp only [uniformVec_apply, ← mul_sum]
  rw [total, card, one_div, inv_mul_eq_div]

section List

variable {Y U J : Type*} [Fintype U] [Fintype J] [DecidableEq J] {F : U → (I → Bool) → Y}
  {w : U → ℝ} {S : Finset I} {γ : ℝ}

open Classical in
/-- Given the permutation, the arrays of a list fail independently. -/
theorem mean_prod_blank (i : I) (π : Equiv.Perm I) (M : J → Finset (I → Bool)) :
    ∑ v, uniformVec (J → I → Bool) v * ∑ z : J → U, tensor (fun _ => w) z *
      ∏ j, (if Shows (F (z j)) S i ((M j).image (place π (v j))) then (0 : ℝ) else 1) =
      ∏ j, blank F w S i π (M j) := by
  have inner (v : J → I → Bool) : ∑ z : J → U, tensor (fun _ => w) z *
      ∏ j, (if Shows (F (z j)) S i ((M j).image (place π (v j))) then (0 : ℝ) else 1) =
      ∏ j, ∑ u, w u * (if Shows (F u) S i ((M j).image (place π (v j))) then 0 else 1) :=
    sum_tensor_mul_prod (fun _ : J => w) fun j u =>
      if Shows (F u) S i ((M j).image (place π (v j))) then (0 : ℝ) else 1
  simp only [inner]
  rw [← tensor_uniformVec (V := fun _ : J => I → Bool)]
  exact sum_tensor_mul_prod (fun _ : J => uniformVec (I → Bool)) fun j v =>
    ∑ u, w u * (if Shows (F u) S i ((M j).image (place π v)) then (0 : ℝ) else 1)

open Classical in
/-- **One list finds a given parent.** Place all arrays by one uniform permutation and flip each
array by its own uniform vector. Read each array on its own unit. The square of the probability
that no array shows the parent `i` is at most `arrayMiss r γ M · exp (4 γ c / 2^r)`, where `c` is
the total number of rows. -/
theorem list_miss (law : IsProbVec w) (signal : ParentSignal F w S γ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    {i : I} (hi : i ∈ S) {r : ℕ} (hS : #S ≤ r) (hd : r ≤ Fintype.card I)
    (M : J → Finset (I → Bool)) :
    (∑ π, uniformVec (Equiv.Perm I) π * ∑ v, uniformVec (J → I → Bool) v *
      ∑ z : J → U, tensor (fun _ => w) z * ∏ j,
        (if Shows (F (z j)) S i ((keepLarge r M j).image (place π (v j)))
          then (0 : ℝ) else 1)) ^ 2 ≤
      arrayMiss r γ M * Real.exp (4 * γ * (∑ j, #(M j) : ℕ) / 2 ^ r) := by
  obtain ⟨A, sub, -, size⟩ := exists_subsuperset_card_eq (subset_univ S) hS (by simpa using hd)
  have hp := isProbVec_uniformVec (α := Equiv.Perm I)
  simp only [mean_prod_blank]
  refine (Real.pow_arith_mean_le_arith_mean_pow _ _ _ (fun π _ => hp.nonneg π) hp.sum_eq_one
    (fun π _ => prod_nonneg fun j _ => blank_nonneg law i π _) 2).trans ?_
  let g : Finset I → ℝ := fun B => ∏ j, (1 - γ * seen (M j) B)
  have g0 (B : Finset I) : 0 ≤ g B := prod_nonneg fun j _ => by
    nlinarith [seen_nonneg (M j) B, seen_le_one (M j) B]
  have each (π : Equiv.Perm I) : (∏ j, blank F w S i π (keepLarge r M j)) ^ 2 ≤
      g (A.map π.toEmbedding) * Real.exp (4 * γ * (∑ j, #(M j) : ℕ) / 2 ^ r) := by
    rw [← prod_pow]
    refine (prod_le_prod₀ (fun j _ => sq_nonneg _)
      fun j _ => blank_sq_le law signal h0 h1 hi sub π size M j).trans ?_
    rw [prod_mul_distrib, ← Real.exp_sum]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (g0 _)
    rw [← mul_sum, ← mul_sum]
    have := mul_le_mul_of_nonneg_left (sum_seen_le M (A := A.map π.toEmbedding)
      ((card_map _).trans size)) h0
    calc 4 * (γ * ∑ j, seen (M j) (A.map π.toEmbedding))
        ≤ 4 * (γ * ((∑ j, #(M j) : ℕ) / 2 ^ r)) := by linarith
      _ = _ := by ring
  calc ∑ π, uniformVec (Equiv.Perm I) π * (∏ j, blank F w S i π (keepLarge r M j)) ^ 2
      ≤ ∑ π, uniformVec (Equiv.Perm I) π * (g (A.map π.toEmbedding) *
          Real.exp (4 * γ * (∑ j, #(M j) : ℕ) / 2 ^ r)) :=
        sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (each π) (hp.nonneg π)
    _ = _ := by
        simp only [← mul_assoc, ← sum_mul]
        rw [mean_perm_map size]
        rfl

end List

end WhichStep.Parents
