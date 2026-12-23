module

public import WhichStep.Parents.ParentExceptions
public import WhichStep.Parents.ParentExploreRun
public import WhichStep.Parents.ParentPowerGain

/-! # Exploration makes units with many exceptions rare

Call a unit unsettled at the known set `R` if every prediction from `R` errs with probability at
least `β`. An attempt on an unsettled unit finds many new parents. We measure this with the
potential `lack S R = 1 - 2^(-k/2)`, where `k` is the number of missing parents.

* `mean_lack_le`: one attempt lowers the expected potential by at least
  `(1/4) √(β / 2^|S|)` times the mass of unsettled units.
* `mean_unsettled_le`: so after `n` attempts the mass of unsettled units is larger than `ε` with
  probability at most `4 (1 - c)^n`, for every `c ≤ 1` with `c ≤ (ε/4) √(β / 2^|S|)`.

The second bound has no factor for the number of parents.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset Basic.Probability

universe u v w

/-! ### Stages with an additive loss -/

section Affine

variable {I : Type u} {Y : Type v} {U : Type w} [Fintype U] {F : U → (I → Bool) → Y} {w : U → ℝ}

/-- If one round multiplies the expected potential by at most `c ≤ 1` and adds at most `e`, then
`n` rounds multiply it by at most `c ^ n` and add at most `n e`. -/
theorem Stage.iterate_mean_le_add {A : Stage I Y} (law : IsProbVec w) {Good : Finset I → Prop}
    (keep : A.Keeps F w Good) {φ : Finset I → ℝ} {c e : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (he : 0 ≤ e)
    (drop : ∀ R, Good R → A.mean F w φ R ≤ c * φ R + e) (n : ℕ) {R : Finset I} (hR : Good R) :
    (A.iterate n).mean F w φ R ≤ c ^ n * φ R + n * e := by
  induction n with
  | zero => simp [Stage.iterate]
  | succ n ih =>
    rw [Stage.iterate, Stage.mean_comp]
    calc _ ≤ (A.iterate n).mean F w (fun R => c * φ R + e) R :=
          Stage.mean_mono _ law fun k z pos => drop _ (keep.iterate n k R z hR pos)
      _ = c * (A.iterate n).mean F w φ R + e := by
          rw [Stage.mean_add _ (fun R => c * φ R) fun _ => e, Stage.mean_const_mul,
            Stage.mean_const _ law]
      _ ≤ c * (c ^ n * φ R + n * e) + e := by gcongr
      _ ≤ c ^ (n + 1) * φ R + (n + 1 : ℕ) * e := by
          have : c * (n * e) ≤ n * e := mul_le_of_le_one_left (by positivity) h1
          push_cast
          rw [pow_succ]
          linarith

/-- If `B` turns `φ` into at most `ψ + e` on all sets that `A` can return, then `A` followed by `B`
gives at most the mean of `ψ` over `A` plus `e`. -/
theorem Stage.mean_comp_le {A B : Stage I Y} (law : IsProbVec w) {Good : Finset I → Prop}
    (keep : A.Keeps F w Good) {φ ψ : Finset I → ℝ} {e : ℝ}
    (next : ∀ R, Good R → B.mean F w φ R ≤ ψ R + e) {R : Finset I} (hR : Good R) :
    (A.comp B).mean F w φ R ≤ A.mean F w ψ R + e := by
  rw [Stage.mean_comp]
  calc _ ≤ A.mean F w (fun R => ψ R + e) R :=
        Stage.mean_mono A law fun k z pos => next _ (keep k R z hR pos)
    _ = _ := by rw [Stage.mean_add A ψ fun _ => e, Stage.mean_const A law]

end Affine

variable {I : Type u} [Fintype I] [DecidableEq I] {Y : Type v} [DecidableEq Y] {U : Type w}
  [Fintype U] {F : U → (I → Bool) → Y} {w : U → ℝ} {S R : Finset I} {β : ℝ}

/-! ### The gain of an attempt -/

/-- **One attempt on one unit.** Compare `y` with a uniform completion of its values on `R`. After a
disagreement the search finds at least one new input and misses at most a quarter of a sensitive
direction on average. Then the mean of `2^(n/2) - 1`, where `n` is the number of new inputs, is at
least a quarter of the root of the contrast. -/
theorem quarter_sqrt_contrast_le {V : Type*} [Fintype V] {ν : V → ℝ} (hν : IsProbVec ν)
    (f : (I → Bool) → Y) (R : Finset I) (y : I → Bool) (found : (I → Bool) → V → Finset I)
    (one : ∀ x, f (R.piecewise y x) ≠ f y → ∀ v, (found x v).Nonempty)
    (misses : ∀ x, f (R.piecewise y x) ≠ f y →
      (∑ v, ν v * (#(sensitive (fun x => f (R.piecewise y x)) x \ found x v) : ℝ)) ≤ 1 / 4) :
    1 / 4 * √(contrast f R y) ≤ ∑ x with f (R.piecewise y x) ≠ f y,
      uniformVec (I → Bool) x * ∑ v, ν v * ((2 : ℝ) ^ ((1 / 2 : ℝ) * #(found x v)) - 1) := by
  have total : ∑ x with f (R.piecewise y x) ≠ f y, uniformVec (I → Bool) x = contrast f R y :=
    (eventMass_eq_sum_filter _ {x | f (R.piecewise y x) ≠ f y}).symm
  rcases (contrast_nonneg f R y).eq_or_lt with zero | pos
  · rw [← zero, Real.sqrt_zero, mul_zero]
    refine sum_nonneg fun x _ => mul_nonneg (uniformVec_pos x).le (sum_nonneg fun v _ =>
      mul_nonneg (hν.nonneg v) (sub_nonneg.mpr (Real.one_le_rpow one_le_two (by positivity))))
  have self : R.piecewise y y = y := piecewise_same _ _
  have key := powerGain_hit (fun x => f (R.piecewise y x)) y found (η := 1 / 4) (t := 1 / 2) hν
    (by norm_num) (by simpa only [self] using one)
    (fun x hx => misses x (by simpa only [self] using hx))
    (by simpa only [self, total] using pos)
  simp only [self] at key
  rw [total, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at key
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) key
  have half : (2 : ℝ) ^ (-(1 / 2) : ℝ) ≤ 5 / 7 := by
    rw [Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, Real.sqrt_le_iff]
    norm_num
  have eighth : (7 / 8 : ℝ) ≤ 2 ^ (-(1 / 2 * (1 / 4)) : ℝ) := by
    rw [Real.rpow_neg zero_le_two, ← Real.inv_rpow zero_le_two,
      ← Real.pow_rpow_inv_natCast (show (0 : ℝ) ≤ 7 / 8 by norm_num) (show 8 ≠ 0 by norm_num)]
    refine le_trans (Real.rpow_le_rpow (by positivity) (show (7 / 8 : ℝ) ^ 8 ≤ 2⁻¹ by norm_num)
      (by positivity)) (le_of_eq ?_)
    norm_num
  calc (1 / 4 : ℝ) = (1 - 5 / 7) * (7 / 8) := by norm_num
    _ ≤ _ := mul_le_mul (by linarith) eighth (by norm_num) (by linarith)

/-- **One attempt on a random unit.** If the found inputs satisfy the two conditions on every unit,
the mean of `2^(n/2) - 1` is at least `(1/4) √(β / 2^|R|)` times the mass of unsettled units. -/
theorem quarter_unsettledMass_le {V : Type*} [Fintype V] {ν : V → ℝ} (law : IsProbVec w)
    (hν : IsProbVec ν) (R : Finset I) (β : ℝ) (found : U → (I → Bool) → (I → Bool) → V → Finset I)
    (one : ∀ u, 0 < w u → ∀ y x, F u (R.piecewise y x) ≠ F u y → ∀ v, (found u y x v).Nonempty)
    (misses : ∀ u, 0 < w u → ∀ y x, F u (R.piecewise y x) ≠ F u y →
      (∑ v, ν v * (#(sensitive (fun x => F u (R.piecewise y x)) x \ found u y x v) : ℝ)) ≤
        1 / 4) :
    1 / 4 * √(β / 2 ^ #R) * unsettledMass F w β R ≤ ∑ u, w u * ∑ y, uniformVec (I → Bool) y *
      ∑ x with F u (R.piecewise y x) ≠ F u y, uniformVec (I → Bool) x *
        ∑ v, ν v * ((2 : ℝ) ^ ((1 / 2 : ℝ) * #(found u y x v)) - 1) := by
  have gain (u : U) (y : I → Bool) :
      0 ≤ ∑ x with F u (R.piecewise y x) ≠ F u y, uniformVec (I → Bool) x *
        ∑ v, ν v * ((2 : ℝ) ^ ((1 / 2 : ℝ) * #(found u y x v)) - 1) :=
    sum_nonneg fun x _ => mul_nonneg (uniformVec_pos x).le (sum_nonneg fun v _ =>
      mul_nonneg (hν.nonneg v) (sub_nonneg.mpr (Real.one_le_rpow one_le_two (by positivity))))
  classical
  rw [unsettledMass, eventMass_def, mul_sum]
  refine sum_le_sum fun u _ => ?_
  rcases (law.nonneg u).eq_or_lt with zero | pos
  · simp [← zero]
  split_ifs with far
  · rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ pos.le
    calc 1 / 4 * √(β / 2 ^ #R)
        ≤ 1 / 4 * ∑ y, uniformVec (I → Bool) y * √(contrast (F u) R y) :=
          mul_le_mul_of_nonneg_left (sqrt_le_mean_contrast far) (by norm_num)
      _ = ∑ y, uniformVec (I → Bool) y * (1 / 4 * √(contrast (F u) R y)) := by
          rw [mul_sum]
          exact sum_congr rfl fun y _ => by ring
      _ ≤ _ := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (quarter_sqrt_contrast_le hν (F u) R y (found u y) (one u pos y) (misses u pos y))
          (uniformVec_pos y).le
  · rw [mul_zero]
    exact mul_nonneg pos.le (sum_nonneg fun y _ => mul_nonneg (uniformVec_pos y).le (gain u y))

/-! ### The potential -/

/-- The potential `1 - 2^(-k/2)`, where `k` is the number of missing parents. -/
noncomputable def lack (S R : Finset I) : ℝ := 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ) * #(S \ R))

omit [Fintype I] in
theorem lack_nonneg (S R : Finset I) : 0 ≤ lack S R :=
  sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _)))

omit [Fintype I] in
theorem lack_le_one (S R : Finset I) : lack S R ≤ 1 :=
  sub_le_self _ (Real.rpow_nonneg zero_le_two _)

omit [Fintype I] in
/-- While a parent is missing, the potential is at least a quarter. -/
theorem quarter_le_lack (more : (S \ R).Nonempty) : 1 / 4 ≤ lack S R := by
  have one : (1 : ℝ) ≤ #(S \ R) := by exact_mod_cast card_pos.mpr more
  have : (2 : ℝ) ^ (-(1 / 2 : ℝ) * #(S \ R)) ≤ 2 ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have half : (2 : ℝ) ^ (-(1 / 2) : ℝ) ≤ 3 / 4 := by
    rw [Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, Real.sqrt_le_iff]
    norm_num
  unfold lack
  linarith

omit [Fintype I] in
/-- Finding `n` new parents lowers the potential by `2^(-k/2) (2^(n/2) - 1)`. -/
theorem lack_union {A : Finset I} (sub : A ⊆ S \ R) : lack S (R ∪ A) =
    lack S R - (2 : ℝ) ^ (-(1 / 2 : ℝ) * #(S \ R)) * ((2 : ℝ) ^ ((1 / 2 : ℝ) * #A) - 1) := by
  have count : (#(S \ (R ∪ A)) : ℝ) = #(S \ R) - #A := by
    rw [← sdiff_sdiff, card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)]
  have split : (2 : ℝ) ^ (-(1 / 2 : ℝ) * (#(S \ R) - #A)) =
      2 ^ (-(1 / 2 : ℝ) * #(S \ R)) * 2 ^ ((1 / 2 : ℝ) * #A) := by
    rw [← Real.rpow_add zero_lt_two]
    congr 1
    ring
  rw [lack, lack, count, split]
  ring

/-! ### Attempts with exploration -/

/-- **One attempt lowers the potential** by at least `(1/4) √(β / 2^|S|)` times the mass of
unsettled units. -/
theorem mean_lack_le {γ : ℝ} {r b L : ℕ} (bits : Fintype.card I ≤ 2 ^ b) (law : IsProbVec w)
    (signal : ParentSignal F w S γ) (size : #S ≤ r) (enough : EnoughProbes r L (1 / 4))
    (known : R ⊆ S) :
    (exploreStage I Y r b L).mean F w (lack S) R ≤
      lack S R - 1 / 4 * √(β / 2 ^ #S) * unsettledMass F w β R := by
  classical
  have hD : IsProbVec (tensor fun _ : Fin L => probeLaw I r) :=
    isProbVec_tensor fun _ => isProbVec_probeLaw r
  have hL : IsProbVec (exploreLaw I r L) := isProbVec_exploreLaw r L
  have hv := isProbVec_uniformVec (α := I → Bool)
  let out (u : U) (y x : I → Bool) (D : Fin L → I → Bool) : Finset I :=
    (exploreTree r b x y (List.ofFn fun l => chosen (D l)) R).run (F u)
  have grow (u : U) (y x : I → Bool) (D : Fin L → I → Bool) :=
    grows_exploreTree (f := F u) (x := x) (y := y) (Ds := List.ofFn fun l => chosen (D l)) bits
      ((card_le_card known).trans size)
  have inside (u : U) (hu : 0 < w u) (y x : I → Bool) (D : Fin L → I → Bool) :
      out u y x D \ R ⊆ S \ R :=
    sdiff_subset_sdiff ((grow u y x D).sound (signal.1 u hu) known) Subset.rfl
  let G (u : U) : ℝ := ∑ y, uniformVec (I → Bool) y * ∑ x, uniformVec (I → Bool) x *
    ∑ D, tensor (fun _ : Fin L => probeLaw I r) D *
      ((2 : ℝ) ^ ((1 / 2 : ℝ) * #(out u y x D \ R)) - 1)
  have gain := quarter_unsettledMass_le (F := F) (w := w) law hD R β
    (fun u y x D => out u y x D \ R)
    (fun u hu y x hit D => by
      have room : #R < r := by
        refine (card_lt_card (known.ssubset_of_ne fun e => hit ?_)).trans_le size
        refine signal.1 u hu fun j hj => ?_
        have : j ∈ R := e ▸ hj
        simp [this]
      obtain ⟨j, new, piv, run⟩ := exploreTree_diff (f := F u) (x := x) (y := y)
        (Ds := List.ofFn fun l => chosen (D l)) bits room hit.symm
      have sub := insert_subset ((dependsOn_iff_pivotal (F u) S).mp (signal.1 u hu) j piv) known
      refine ⟨j, mem_sdiff.mpr ⟨?_, new⟩⟩
      change j ∈ (exploreTree r b x y _ R).run (F u)
      rw [run]
      exact (grows_probeAll bits rfl _ ((card_le_card sub).trans size)).subset
        (mem_insert_self _ _))
    fun u hu y x hit =>
      mean_missed_le bits (signal.1 u hu) size known (by norm_num) enough hit.symm
  have some : 1 / 4 * √(β / 2 ^ #R) * unsettledMass F w β R ≤ ∑ u, w u * G u := by
    refine gain.trans (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left ?_ (hv.nonneg y)) (law.nonneg u))
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ =>
      mul_nonneg (hv.nonneg x) (sum_nonneg fun D _ => mul_nonneg (hD.nonneg D)
        (sub_nonneg.mpr (Real.one_le_rpow one_le_two (by positivity))))
  have mean : (exploreStage I Y r b L).mean F w (lack S) R =
      ∑ u, w u * (lack S R - (2 : ℝ) ^ (-(1 / 2 : ℝ) * #(S \ R)) * G u) := by
    rw [exploreStage, Stage.mean_single]
    calc _ = ∑ u, w u * ∑ k, exploreLaw I r L k * lack S (out u k.2.1 k.1 k.2.2) := by
          simp_rw [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun u _ => sum_congr rfl fun k _ => by ring
      _ = _ := by
          refine sum_congr rfl fun u _ => ?_
          rcases (law.nonneg u).eq_or_lt with zero | hu
          · simp [← zero]
          congr 1
          have drop (y x : I → Bool) (D : Fin L → I → Bool) : lack S (out u y x D) = lack S R -
              (2 : ℝ) ^ (-(1 / 2 : ℝ) * #(S \ R)) *
                ((2 : ℝ) ^ ((1 / 2 : ℝ) * #(out u y x D \ R)) - 1) := by
            rw [← lack_union (inside u hu y x D), union_sdiff_of_subset (grow u y x D).subset]
          have order : ∑ k, exploreLaw I r L k *
              ((2 : ℝ) ^ ((1 / 2 : ℝ) * #(out u k.2.1 k.1 k.2.2 \ R)) - 1) = G u := by
            rw [Fintype.sum_prod_type]
            simp_rw [Fintype.sum_prod_type]
            rw [sum_comm]
            refine sum_congr rfl fun y _ => ?_
            simp only [mul_sum]
            refine sum_congr rfl fun x _ => sum_congr rfl fun D _ => ?_
            simp only [exploreLaw]
            ring
          rw [← order]
          calc _ = ∑ k, (exploreLaw I r L k * lack S R - (2 : ℝ) ^ (-(1 / 2 : ℝ) * #(S \ R)) *
                (exploreLaw I r L k *
                  ((2 : ℝ) ^ ((1 / 2 : ℝ) * #(out u k.2.1 k.1 k.2.2 \ R)) - 1))) :=
                sum_congr rfl fun k _ => by rw [drop]; ring
            _ = _ := by rw [sum_sub_distrib, ← sum_mul, hL.sum_eq_one, one_mul, ← mul_sum]
  have root : (2 : ℝ) ^ (-(1 / 2 : ℝ) * #(S \ R)) * √(β / 2 ^ #R) = √(β / 2 ^ #S) := by
    have half : (2 : ℝ) ^ (-(1 / 2 : ℝ) * #(S \ R)) = √((2 ^ #(S \ R))⁻¹) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two,
        ← Real.rpow_mul zero_le_two]
      congr 1
      ring
    rw [half, ← Real.sqrt_mul (by positivity), ← card_sdiff_add_card_eq_card known, pow_add]
    congr 1
    field_simp
  rw [mean]
  simp only [mul_sub, sum_sub_distrib]
  rw [← sum_mul, law.sum_eq_one, one_mul]
  refine sub_le_sub_left ?_ _
  calc 1 / 4 * √(β / 2 ^ #S) * unsettledMass F w β R
      = (2 : ℝ) ^ (-(1 / 2 : ℝ) * #(S \ R)) *
          (1 / 4 * √(β / 2 ^ #R) * unsettledMass F w β R) := by rw [← root]; ring
    _ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ) * #(S \ R)) * ∑ u, w u * G u :=
        mul_le_mul_of_nonneg_left some (Real.rpow_nonneg zero_le_two _)
    _ = _ := by
        rw [mul_sum]
        exact sum_congr rfl fun u _ => by ring

open Classical in
/-- **Unsettled units become rare.** Let `c ≤ (ε/4) √(β / 2^|S|)`. After `n` attempts the mass of
unsettled units is larger than `ε` with probability at most `4 (1 - c)^n`. -/
theorem mean_unsettled_le {γ c ε : ℝ} {r b L : ℕ} (bits : Fintype.card I ≤ 2 ^ b)
    (law : IsProbVec w) (signal : ParentSignal F w S γ) (size : #S ≤ r)
    (enough : EnoughProbes r L (1 / 4)) (hβ : 0 < β) (hε : 0 ≤ ε) (hc : c ≤ 1)
    (step : c ≤ 1 / 4 * √(β / 2 ^ #S) * ε) (n : ℕ) :
    ((exploreStage I Y r b L).iterate n).mean F w
      (fun R => if ε < unsettledMass F w β R then 1 else 0) ∅ ≤ 4 * (1 - c) ^ n := by
  have keep := keeps_exploreStage (F := F) (w := w) bits signal size L
  let far (R : Finset I) : ℝ := if ε < unsettledMass F w β R then 1 else 0
  have far0 (R : Finset I) : 0 ≤ far R := by simp only [far]; split_ifs <;> norm_num
  have far1 (R : Finset I) : far R ≤ 1 := by simp only [far]; split_ifs <;> norm_num
  have drop (R : Finset I) (known : R ⊆ S) : (exploreStage I Y r b L).mean F w
      (fun R => far R * lack S R) R ≤ (1 - c) * (far R * lack S R) := by
    have less : (exploreStage I Y r b L).mean F w (fun R => far R * lack S R) R ≤
        far R * (exploreStage I Y r b L).mean F w (lack S) R := by
      rw [← Stage.mean_const_mul]
      refine Stage.mean_mono _ law fun k z _ => mul_le_mul_of_nonneg_right ?_ (lack_nonneg _ _)
      have more := (costs_exploreStage (r := r) bits L k R (unitAnswers F z)
        ((card_le_card known).trans size)).1
      have anti := unsettledMass_anti (F := F) (β := β) law more
      simp only [far]
      split_ifs with h h'
      · exact le_rfl
      · exact absurd (h.trans_le anti) h'
      · norm_num
      · exact le_rfl
    refine less.trans ?_
    by_cases h : ε < unsettledMass F w β R
    · have one : far R = 1 := ite_eq_left h
      rw [one, one_mul, one_mul]
      have root : 0 ≤ 1 / 4 * √(β / 2 ^ #S) := by positivity
      have low := mean_lack_le (β := β) bits law signal size enough known (F := F) (b := b)
      have gain := step.trans (mul_le_mul_of_nonneg_left h.le root)
      have l0 := lack_nonneg S R
      have l1 := lack_le_one S R
      have pos : 0 ≤ 1 / 4 * √(β / 2 ^ #S) * unsettledMass F w β R :=
        mul_nonneg root (hε.trans h.le)
      nlinarith
    · have zero : far R = 0 := ite_eq_right h
      rw [zero, zero_mul, zero_mul, mul_zero]
  have quarter (R : Finset I) (known : R ⊆ S) : far R ≤ 4 * (far R * lack S R) := by
    rcases (S \ R).eq_empty_or_nonempty with none | more
    · have : R = S := known.antisymm (sdiff_eq_empty_iff_subset.mp none)
      have zero : far R = 0 := by
        refine ite_eq_right ?_
        rw [this, unsettledMass_eq_zero law signal.1 hβ]
        exact hε.not_gt
      rw [zero, zero_mul, mul_zero]
    · nlinarith [far0 R, quarter_le_lack more]
  calc _ ≤ ((exploreStage I Y r b L).iterate n).mean F w (fun R => 4 * (far R * lack S R)) ∅ :=
        Stage.mean_mono _ law fun k z pos =>
          quarter _ (keep.iterate n k ∅ z (empty_subset S) pos)
    _ = 4 * ((exploreStage I Y r b L).iterate n).mean F w (fun R => far R * lack S R) ∅ :=
        Stage.mean_const_mul ..
    _ ≤ 4 * ((1 - c) ^ n * (far ∅ * lack S ∅)) :=
        mul_le_mul_of_nonneg_left (Stage.iterate_mean_le law keep (by linarith) drop n
          (empty_subset S)) (by norm_num)
    _ ≤ _ := by
        have h : far ∅ * lack S ∅ ≤ 1 := by
          nlinarith [far0 ∅, far1 ∅, lack_nonneg S ∅, lack_le_one S ∅]
        have := mul_le_mul_of_nonneg_left h (pow_nonneg (sub_nonneg.mpr hc) n)
        linarith

end WhichStep.Parents
