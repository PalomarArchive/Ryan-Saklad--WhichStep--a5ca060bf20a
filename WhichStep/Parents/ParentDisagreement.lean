module

public import WhichStep.Parents.ParentSignals

/-! # How often two random settings disagree

Two independent uniform points of a set of size `N` get different labels with probability at least
`2(N-1)/N²`, unless all labels are equal. The bound is attained when one point has its own label.

One attempt of the paired search compares two settings that agree on the known inputs. Let `m` be
the number of true inputs and let `k` of them be missing. On a unit where a missing input is
pivotal the two answers differ with probability at least `2^(1-m) (1 - 2^(-k))`. A function that
singles out one pattern on the true inputs attains this bound at every known set.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset Basic.Probability

section Pairs

variable {α Y : Type*} [Fintype α] [DecidableEq Y] {q : α → ℝ}

/-- The chance that two independent draws from `q` get different labels. -/
noncomputable def pairDisagreement (q : α → ℝ) (g : α → Y) : ℝ :=
  ∑ a, q a * ∑ b, if g a ≠ g b then q b else 0

/-- The mass of a label and the mass of all other labels add up to one. -/
private theorem label_split (law : IsProbVec q) (g : α → Y) (l : Y) :
    (∑ a, if g a = l then q a else 0) + (∑ a, if g a = l then 0 else q a) = 1 := by
  rw [← sum_add_distrib, ← law.sum_eq_one]
  exact sum_congr rfl fun a _ => by split_ifs <;> simp

private theorem label_pairs (law : IsProbVec q) (g : α → Y) (l : Y) :
    (∑ a, q a * if g a = l then (∑ b, if g b = l then 0 else q b)
      else ∑ b, if g b = l then q b else 0) =
      2 * (∑ a, if g a = l then q a else 0) * (1 - ∑ a, if g a = l then q a else 0) := by
  have total := label_split law g l
  set P := ∑ a, if g a = l then q a else 0
  set P' := ∑ a, if g a = l then 0 else q a
  have : (∑ a, q a * if g a = l then P' else P) = P * P' + P' * P := by
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by split_ifs <;> simp
  rw [this, ← total]
  ring

/-- If some label has mass at least `t` and the other labels together have mass at least `t`, two
independent draws disagree with probability at least `2t(1-t)`. -/
theorem le_pairDisagreement (law : IsProbVec q) (g : α → Y) (l : Y) {t : ℝ}
    (inside : t ≤ ∑ a, if g a = l then q a else 0)
    (outside : t ≤ ∑ a, if g a = l then 0 else q a) :
    2 * t * (1 - t) ≤ pairDisagreement q g := by
  have total := label_split law g l
  have pairs := label_pairs law g l
  have point : (∑ a, q a * if g a = l then (∑ b, if g b = l then 0 else q b)
      else ∑ b, if g b = l then q b else 0) ≤ pairDisagreement q g := by
    refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (law.nonneg a)
    split_ifs with ha
    · refine sum_le_sum fun b _ => ?_
      by_cases hb : g b = l
      · simp [ha, hb]
      · simp [ha, hb, Ne.symm hb]
    · refine sum_le_sum fun b _ => ?_
      by_cases hb : g b = l
      · simp [ha, hb]
      · rw [ite_eq_right hb]
        split_ifs
        · exact law.nonneg b
        · exact le_rfl
  refine le_trans ?_ (pairs.symm.le.trans point)
  nlinarith [mul_nonneg (sub_nonneg.mpr inside) (sub_nonneg.mpr outside)]

/-- With two labels the bound is an equality. -/
theorem pairDisagreement_eq (law : IsProbVec q) (g : α → Y) (l : Y)
    (two : ∀ a b, g a ≠ l → g b ≠ l → g a = g b) :
    pairDisagreement q g =
      2 * (∑ a, if g a = l then q a else 0) * (1 - ∑ a, if g a = l then q a else 0) := by
  rw [← label_pairs law g l]
  refine sum_congr rfl fun a _ => congrArg _ ?_
  split_ifs with ha
  · refine sum_congr rfl fun b _ => ?_
    by_cases hb : g b = l
    · simp [ha, hb]
    · simp [ha, hb, Ne.symm hb]
  · refine sum_congr rfl fun b _ => ?_
    by_cases hb : g b = l
    · simp [ha, hb]
    · simp [two a b ha hb, hb]

/-- **Labels that are not all equal.** Two independent uniform points of a set of size `N` get
different labels with probability at least `2(N-1)/N²`. -/
theorem le_pairDisagreement_uniform (g : α → Y) {a b : α} (ne : g a ≠ g b) :
    2 * ((Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ) ^ 2 ≤
      pairDisagreement (uniformVec α) g := by
  have : Nonempty α := ⟨a⟩
  have law := isProbVec_uniformVec (α := α)
  have pos : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  refine le_trans (le_of_eq ?_) (le_pairDisagreement law g (g a) (t := 1 / Fintype.card α) ?_ ?_)
  · field_simp
  · refine le_trans (le_of_eq ?_) (single_le_sum
      (f := fun c => if g c = g a then uniformVec α c else 0) (fun c _ => ?_) (mem_univ a))
    · simp
    · split_ifs
      · exact law.nonneg c
      · exact le_rfl
  · refine le_trans (le_of_eq ?_) (single_le_sum
      (f := fun c => if g c = g a then 0 else uniformVec α c) (fun c _ => ?_) (mem_univ b))
    · simp [ne.symm]
    · split_ifs
      · exact le_rfl
      · exact law.nonneg c

/-- The bound is attained when exactly one point has the label `l` and all others share one. -/
theorem pairDisagreement_single [DecidableEq α] {l l' : Y} (ne : l ≠ l') (c : α) :
    pairDisagreement (uniformVec α) (fun a => if a = c then l else l') =
      2 * ((Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ) ^ 2 := by
  have : Nonempty α := ⟨c⟩
  have pos : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have iff (a : α) : (if a = c then l else l') = l ↔ a = c := by
    split_ifs with h
    · simp [h]
    · simp [h, ne.symm]
  rw [pairDisagreement_eq isProbVec_uniformVec _ l]
  · simp only [iff, sum_ite_eq', mem_univ, ite_true, uniformVec_apply]
    field_simp
  · intro a b ha hb
    rw [ite_eq_right fun h => ha ((iff a).mpr h), ite_eq_right fun h => hb ((iff b).mpr h)]

end Pairs

section Cube

variable {I Y : Type*} [Fintype I] [DecidableEq I]

/-- Two independent uniform settings glued along `R` give a uniform setting. -/
theorem sum_uniform_piecewise (R : Finset I) (φ : (I → Bool) → ℝ) :
    ∑ c, uniformVec (I → Bool) c * ∑ a, uniformVec (I → Bool) a * φ (R.piecewise c a) =
      ∑ y, uniformVec (I → Bool) y * φ y := by
  have law := isProbVec_uniformVec (α := I → Bool)
  have swap := Equiv.sum_comp (exchangeOutside (W := fun _ : I => Bool) R)
    fun z => uniformVec (I → Bool) z.1 * uniformVec (I → Bool) z.2 * φ z.1
  simp only [exchangeOutside_apply, uniformVec_apply, Fintype.sum_prod_type] at swap
  calc _ = ∑ c, ∑ a, 1 / (Fintype.card (I → Bool) : ℝ) * (1 / (Fintype.card (I → Bool) : ℝ)) *
        φ (R.piecewise c a) := by
        simp only [uniformVec_apply, mul_sum, mul_assoc]
    _ = ∑ c, ∑ a : I → Bool, 1 / (Fintype.card (I → Bool) : ℝ) *
        (1 / (Fintype.card (I → Bool) : ℝ)) * φ c := swap
    _ = _ := by
        refine sum_congr rfl fun c _ => ?_
        have one : ∑ _a : I → Bool, 1 / (Fintype.card (I → Bool) : ℝ) = 1 := law.sum_eq_one
        calc _ = (∑ _a : I → Bool, 1 / (Fintype.card (I → Bool) : ℝ)) *
              (1 / (Fintype.card (I → Bool) : ℝ) * φ c) := by
              rw [sum_mul]
              exact sum_congr rfl fun a _ => by ring
          _ = _ := by rw [one, one_mul, uniformVec_apply]

variable [DecidableEq Y] {f : (I → Bool) → Y} {S R : Finset I} {i : I}

/-- One attempt compares two independent completions of one uniform setting on `R`. -/
theorem mean_hitMass_eq (f : (I → Bool) → Y) (R : Finset I) :
    ∑ x, uniformVec (I → Bool) x * hitMass f R x =
      ∑ c, uniformVec (I → Bool) c *
        pairDisagreement (uniformVec (I → Bool)) fun a => f (R.piecewise c a) := by
  have swap : ∑ x, uniformVec (I → Bool) x * hitMass f R x =
      ∑ y, uniformVec (I → Bool) y *
        ∑ x, if f y ≠ f (R.piecewise y x) then uniformVec (I → Bool) x else 0 := by
    simp only [hitMass, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by split_ifs <;> simp
  rw [swap, ← sum_uniform_piecewise R]
  refine sum_congr rfl fun c _ => congrArg _ (sum_congr rfl fun a _ => congrArg _ ?_)
  refine sum_congr rfl fun x _ => ?_
  rw [piecewise_piecewise_of_subset_left (Subset.refl R)]

/-- Uniform mass of the settings that agree with `y` on `S`. -/
private theorem pattern_mass (S : Finset I) (y : I → Bool) :
    (∑ a, if ∀ j ∈ S, a j = y j then uniformVec (I → Bool) a else 0) = 1 / 2 ^ #S := by
  rw [← uniform_pattern_mass S y, lawOn, sum_filter]

omit [Fintype I] [DecidableEq I] in
private theorem split_power (known : R ⊆ S) :
    1 / 2 ^ #R * (2 * (1 / 2 ^ (#S - #R)) * (1 - 1 / 2 ^ (#S - #R))) =
      2 / 2 ^ #S * (1 - 1 / 2 ^ (#S - #R) : ℝ) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (card_le_card known)
  rw [hk, Nat.add_sub_cancel_left, pow_add]
  field_simp

/-- **Chance of a disagreement.** Let the answers depend only on `S` and let some input outside
the known set `R` be pivotal. Then one attempt sees two different answers with probability at
least `2^(1-m) (1 - 2^(-k))` for `m = |S|` and `k = |S| - |R|`. -/
theorem le_mean_hitMass (dep : DependsOn f (S : Set I)) (known : R ⊆ S)
    (pivot : Pivotal f i) (unknown : i ∉ R) :
    2 / 2 ^ #S * (1 - 1 / 2 ^ (#S - #R)) ≤ ∑ x, uniformVec (I → Bool) x * hitMass f R x := by
  have law := isProbVec_uniformVec (α := I → Bool)
  obtain ⟨u, b, ne⟩ := (pivotal_iff_essential f i).mp pivot
  set v := Function.update u i b
  have uv (j : I) (hj : j ∈ R) : v j = u j :=
    Function.update_of_ne (ne_of_mem_of_not_mem hj unknown) _ _
  have size : #(S \ R) = #S - #R := card_sdiff_of_subset known
  have glue {c a w : I → Bool} (hc : ∀ j ∈ R, c j = w j) (ha : ∀ j ∈ S \ R, a j = w j) :
      f (R.piecewise c a) = f w := by
    refine dep fun j hj => ?_
    by_cases hR : j ∈ R
    · rw [piecewise_eq_of_mem _ _ _ hR, hc j hR]
    · rw [piecewise_eq_of_notMem _ _ _ hR, ha j (mem_sdiff.mpr ⟨hj, hR⟩)]
  have inner (c : I → Bool) (hc : ∀ j ∈ R, c j = u j) :
      2 * (1 / 2 ^ (#S - #R)) * (1 - 1 / 2 ^ (#S - #R)) ≤
        pairDisagreement (uniformVec (I → Bool)) fun a => f (R.piecewise c a) := by
    refine le_pairDisagreement law _ (f u) ?_ ?_
    · rw [← size, ← pattern_mass (S \ R) u]
      refine sum_le_sum fun a _ => ?_
      by_cases ha : ∀ j ∈ S \ R, a j = u j
      · rw [ite_eq_left ha, ite_eq_left (glue hc ha)]
      · rw [ite_eq_right ha]
        split_ifs
        · exact law.nonneg a
        · exact le_rfl
    · rw [← size, ← pattern_mass (S \ R) v]
      refine sum_le_sum fun a _ => ?_
      by_cases ha : ∀ j ∈ S \ R, a j = v j
      · rw [ite_eq_left ha, glue (fun j hj => (hc j hj).trans (uv j hj).symm) ha, ite_eq_right ne]
      · rw [ite_eq_right ha]
        split_ifs
        · exact le_rfl
        · exact law.nonneg a
  rw [mean_hitMass_eq, ← split_power known, ← pattern_mass R u, sum_mul]
  refine sum_le_sum fun c _ => ?_
  by_cases hc : ∀ j ∈ R, c j = u j
  · rw [ite_eq_left hc]
    exact mul_le_mul_of_nonneg_left (inner c hc) (law.nonneg c)
  · rw [ite_eq_right hc, zero_mul]
    refine mul_nonneg (law.nonneg c) (sum_nonneg fun a _ => mul_nonneg (law.nonneg a)
      (sum_nonneg fun b _ => ?_))
    split_ifs
    · exact law.nonneg b
    · exact le_rfl

/-- **One pattern is the worst case.** If the answer only tells whether the setting has one fixed
pattern on `S`, the bound is an equality at every known set. -/
theorem mean_hitMass_pattern (known : R ⊆ S) (c : I → Bool) {l l' : Y} (ne : l ≠ l')
    (one : ∀ x, f x = if ∀ j ∈ S, x j = c j then l else l') :
    ∑ x, uniformVec (I → Bool) x * hitMass f R x = 2 / 2 ^ #S * (1 - 1 / 2 ^ (#S - #R)) := by
  have law := isProbVec_uniformVec (α := I → Bool)
  have size : #(S \ R) = #S - #R := card_sdiff_of_subset known
  have glue (z a : I → Bool) : (∀ j ∈ S, R.piecewise z a j = c j) ↔
      (∀ j ∈ R, z j = c j) ∧ ∀ j ∈ S \ R, a j = c j := by
    constructor
    · refine fun h => ⟨fun j hj => ?_, fun j hj => ?_⟩
      · simpa [hj] using h j (known hj)
      · simpa [(mem_sdiff.mp hj).2] using h j (mem_sdiff.mp hj).1
    · rintro ⟨hz, ha⟩ j hj
      by_cases hR : j ∈ R
      · rw [piecewise_eq_of_mem _ _ _ hR, hz j hR]
      · rw [piecewise_eq_of_notMem _ _ _ hR, ha j (mem_sdiff.mpr ⟨hj, hR⟩)]
  have label (x : I → Bool) : f x = l ↔ ∀ j ∈ S, x j = c j := by
    rw [one x]
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false ne.symm h
  have inner (z : I → Bool) :
      pairDisagreement (uniformVec (I → Bool)) (fun a => f (R.piecewise z a)) =
        if ∀ j ∈ R, z j = c j then 2 * (1 / 2 ^ (#S - #R)) * (1 - 1 / 2 ^ (#S - #R)) else 0 := by
    rw [pairDisagreement_eq law _ l]
    · simp only [label, glue]
      split_ifs with hz
      · simp only [and_iff_right hz]
        rw [pattern_mass, size]
      · simp [hz]
    · intro a b ha hb
      rw [one, one, ite_eq_right fun h => ha ((label _).mpr h),
        ite_eq_right fun h => hb ((label _).mpr h)]
  rw [mean_hitMass_eq, ← split_power known, ← pattern_mass R c, sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [inner]
  split_ifs <;> simp

end Cube

end WhichStep.Parents
