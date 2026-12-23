module

public import WhichStep.Parents.ParentWaitingTime

/-! # Giving up after many attempts in a row without a disagreement

A simple stopping rule for the basic search: a stage repeats attempts on fresh units until it finds
a new parent, and the whole search stops when a stage has made `m` attempts in a row without a
disagreement. It also stops at `r` parents. So it enters at most `r` stages, and with
`p = γ / 2^r` each of them times out with probability at most `(1 - p)^m` while a parent is missing.
The search misses a parent with probability at most `r (1 - p)^m` (`mean_timeouts_le`).

`timeoutCost`: with `m = ⌈log(s/δ) / p⌉` for some `s ≥ r` the error is at most `δ` and the cost is
at most `2 s m + r b` reads.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset Basic.Probability Basic.Sequence

universe u v w

namespace Stage

variable {I : Type u} {Y : Type v} {U : Type w} [Fintype U] {F : U → (I → Bool) → Y} {w : U → ℝ}

/-- Run the stage only from the sets that satisfy `go`. From other sets do nothing. -/
def onlyIf (go : Finset I → Prop) [DecidablePred go] (A : Stage I Y) : Stage I Y where
  J := A.J
  K := A.K
  law := A.law
  isProbVec := A.isProbVec
  tree k R := if go R then A.tree k R else .done R

theorem mean_onlyIf (go : Finset I → Prop) [DecidablePred go] (A : Stage I Y) (law : IsProbVec w)
    (φ : Finset I → ℝ) (R : Finset I) :
    (A.onlyIf go).mean F w φ R = if go R then A.mean F w φ R else φ R := by
  change ∑ k, A.law k * ∑ z : A.J → U, tensor (fun _ => w) z *
    φ (QueryTree.run (unitAnswers F z) (if go R then A.tree k R else .done R)) = _
  split_ifs with h
  · rfl
  · exact A.mean_const (F := F) law (φ R) R

theorem onlyIf_tree_of_go {go : Finset I → Prop} [DecidablePred go] (A : Stage I Y) {R : Finset I}
    (h : go R) (k : A.K) : (A.onlyIf go).tree k R = A.tree k R := ite_eq_left h

theorem onlyIf_tree_of_not_go {go : Finset I → Prop} [DecidablePred go] (A : Stage I Y)
    {R : Finset I} (h : ¬ go R) (k : A.K) : (A.onlyIf go).tree k R = .done R := ite_eq_right h

theorem Costs.onlyIf {A : Stage I Y} {r b n : ℕ} (hA : A.Costs r b n) (go : Finset I → Prop)
    [DecidablePred go] : (A.onlyIf go).Costs r b n := by
  intro k R answers hR
  by_cases h : go R
  · rw [onlyIf_tree_of_go A h k]
    exact hA k R answers hR
  · rw [onlyIf_tree_of_not_go A h k]
    exact ⟨Subset.rfl, hR, Nat.zero_le _⟩

/-- Run `A` from `R`. If its result `R'` satisfies `go R R'`, continue with `B` from `R'` on new
units with a new seed. Otherwise stop with `R'`. -/
def thenIf (go : Finset I → Finset I → Prop) [∀ R, DecidablePred (go R)] (A B : Stage I Y) :
    Stage I Y where
  J := A.J ⊕ B.J
  K := A.K × B.K
  law k := A.law k.1 * B.law k.2
  isProbVec := isProbVec_mul_prod A.isProbVec B.isProbVec
  tree k R := (A.comp (B.onlyIf (go R))).tree k R

theorem mean_thenIf (go : Finset I → Finset I → Prop) [∀ R, DecidablePred (go R)]
    (A B : Stage I Y) (law : IsProbVec w) (φ : Finset I → ℝ) (R : Finset I) :
    (A.thenIf go B).mean F w φ R =
      A.mean F w (fun R' => if go R R' then B.mean F w φ R' else φ R') R := by
  refine (mean_comp A (B.onlyIf (go R)) φ R).trans ?_
  congr 1
  funext R'
  exact mean_onlyIf _ B law φ R'

theorem Costs.thenIf {A B : Stage I Y} {r b n m : ℕ} (hA : A.Costs r b n) (hB : B.Costs r b m)
    (go : Finset I → Finset I → Prop) [∀ R, DecidablePred (go R)] :
    (A.thenIf go B).Costs r b (n + m) :=
  fun k R answers hR => hA.comp (hB.onlyIf (go R)) k R answers hR

omit [Fintype U] in
theorem Keeps.onlyIf {A : Stage I Y} {Good : Finset I → Prop} (hA : A.Keeps F w Good)
    (go : Finset I → Prop) [DecidablePred go] : (A.onlyIf go).Keeps F w Good := by
  intro k R z hR pos
  by_cases h : go R
  · rw [onlyIf_tree_of_go A h k]
    exact hA k R z hR pos
  · rw [onlyIf_tree_of_not_go A h k]
    exact hR

omit [Fintype U] in
theorem Keeps.thenIf {A B : Stage I Y} {Good : Finset I → Prop} (hA : A.Keeps F w Good)
    (hB : B.Keeps F w Good) (go : Finset I → Finset I → Prop) [∀ R, DecidablePred (go R)] :
    (A.thenIf go B).Keeps F w Good :=
  fun k R z hR pos => hA.comp (hB.onlyIf (go R)) k R z hR pos

end Stage

variable {I : Type u} {Y : Type v} [Fintype I] [DecidableEq I] [DecidableEq Y]

/-- One stage of the search: up to `m` attempts on fresh units, until one finds a new parent. -/
noncomputable def patience (I : Type u) [Fintype I] [DecidableEq I] (Y : Type v) [DecidableEq Y]
    (r b : ℕ) : ℕ → Stage I Y
  | 0 => Stage.skip
  | m + 1 => (attempt I Y r b).thenIf (fun R R' => R' = R) (patience I Y r b m)

/-- Up to `s` stages. The search goes on after a stage that found a new parent. It stops for good
when a stage has made `m` attempts in a row without a disagreement. -/
noncomputable def timeouts (I : Type u) [Fintype I] [DecidableEq I] (Y : Type v) [DecidableEq Y]
    (r b m : ℕ) : ℕ → Stage I Y
  | 0 => Stage.skip
  | s + 1 => (patience I Y r b m).thenIf (fun R R' => R' ≠ R) (timeouts I Y r b m s)

variable {r b : ℕ}

theorem costs_patience (bits : Fintype.card I ≤ 2 ^ b) (m : ℕ) :
    (patience I Y r b m).Costs r b (2 * m) := by
  induction m with
  | zero => exact Stage.costs_skip r b
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 + 2 * m by ring]
    exact (costs_attempt bits).thenIf ih _

/-- There are at most `s` stages with at most `m` attempts each. -/
theorem costs_timeouts (bits : Fintype.card I ≤ 2 ^ b) (m s : ℕ) :
    (timeouts I Y r b m s).Costs r b (2 * (s * m)) := by
  induction s with
  | zero =>
    rw [Nat.zero_mul, Nat.mul_zero]
    exact Stage.costs_skip r b
  | succ s ih =>
    rw [show 2 * ((s + 1) * m) = 2 * m + 2 * (s * m) by ring]
    exact (costs_patience bits m).thenIf ih _

variable {U : Type w} [Fintype U] {F : U → (I → Bool) → Y} {w : U → ℝ} {S R : Finset I} {γ : ℝ}

theorem keeps_patience (bits : Fintype.card I ≤ 2 ^ b) (signal : ParentSignal F w S γ) (m : ℕ) :
    (patience I Y r b m).Keeps F w (· ⊆ S) := by
  induction m with
  | zero => exact fun _ _ _ hR _ => hR
  | succ m ih => exact (keeps_attempt bits signal).thenIf ih _

/-- An attempt finds nothing with probability at most `1 - γ / 2^r` while a parent is missing. -/
theorem attempt_stays_le (law : IsProbVec w)
    (signal : ParentSignal F w S γ) (pos : 0 < γ) (size : #S ≤ r) (known : R ⊆ S) (more : R ≠ S)
    (bits : Fintype.card I ≤ 2 ^ b) :
    (attempt I Y r b).mean F w (fun R' => if R' = R then 1 else 0) R ≤ 1 - γ / 2 ^ r := by
  have lt := card_lt_card (known.ssubset_of_ne more)
  have value (u : U) (x y : I → Bool) :
      (if QueryTree.run (F u) (if #R < r then pairedPolicy b R x y else .done R) = R
        then (1 : ℝ) else 0) = if F u y ≠ F u (R.piecewise y x) then 0 else 1 := by
    rw [ite_eq_left (lt.trans_le size)]
    by_cases h : F u y = F u (R.piecewise y x)
    · rw [(pairedPolicy_same b R x y (F u) h).1, ite_eq_left rfl, ite_eq_right (not_not.mpr h)]
    · obtain ⟨⟨j, hj, _, out⟩, _⟩ := pairedPolicy_diff bits R x y (F u) h
      rw [out, ite_eq_left h, ite_eq_right fun e => hj (insert_eq_self.mp e)]
  rw [mean_attempt]
  simp only [value]
  rw [sum_on_disagreement law, sub_zero, mul_one]
  exact sub_le_sub_left ((le_stageChance pos.le r (by omega)).trans
    (stageChance_le_discoveryMass law signal pos size known more)) 1

/-- A stage times out with probability at most `(1 - γ / 2^r) ^ m` while a parent is missing. -/
theorem patience_stays_le (bits : Fintype.card I ≤ 2 ^ b) (law : IsProbVec w)
    (signal : ParentSignal F w S γ) (pos : 0 < γ) (le : γ ≤ 1) (size : #S ≤ r) (known : R ⊆ S)
    (more : R ≠ S) (m : ℕ) :
    (patience I Y r b m).mean F w (fun R' => if R' = R then 1 else 0) R ≤
      (1 - γ / 2 ^ r) ^ m := by
  have p1 : γ / 2 ^ r ≤ 1 := (div_le_one (by positivity)).mpr
    (le.trans (one_le_pow₀ (by norm_num)))
  induction m with
  | zero => simp [patience]
  | succ m ih =>
    rw [patience, Stage.mean_thenIf _ _ _ law]
    calc _ ≤ (attempt I Y r b).mean F w
          (fun R' => (1 - γ / 2 ^ r) ^ m * if R' = R then 1 else 0) R := by
          refine Stage.mean_mono _ law fun k z _ => ?_
          split_ifs with h
          · rw [h, mul_one]
            exact ih
          · rw [mul_zero]
      _ = (1 - γ / 2 ^ r) ^ m *
          (attempt I Y r b).mean F w (fun R' => if R' = R then 1 else 0) R :=
          Stage.mean_const_mul ..
      _ ≤ (1 - γ / 2 ^ r) ^ m * (1 - γ / 2 ^ r) :=
          mul_le_mul_of_nonneg_left (attempt_stays_le law signal pos size known more bits)
            (pow_nonneg (sub_nonneg.mpr p1) m)
      _ = _ := (pow_succ _ _).symm

/-- **Union bound over the stages.** Every missing parent adds at most one stage that can time out,
so the search misses a parent with probability at most `(1 - γ / 2^r) ^ m` for each of them. -/
theorem mean_timeouts_le (bits : Fintype.card I ≤ 2 ^ b) (law : IsProbVec w)
    (signal : ParentSignal F w S γ) (pos : 0 < γ) (le : γ ≤ 1) (size : #S ≤ r) (m : ℕ) {s : ℕ}
    (known : R ⊆ S) (stages : #S - #R ≤ s) :
    (timeouts I Y r b m s).mean F w (fun R' => if R' = S then 0 else 1) R ≤
      ((#S - #R : ℕ) : ℝ) * (1 - γ / 2 ^ r) ^ m := by
  have p1 : γ / 2 ^ r ≤ 1 := (div_le_one (by positivity)).mpr
    (le.trans (one_le_pow₀ (by norm_num)))
  have θ0 : 0 ≤ (1 - γ / 2 ^ r) ^ m := pow_nonneg (sub_nonneg.mpr p1) m
  induction s generalizing R with
  | zero =>
    have eq : R = S := eq_of_subset_of_card_le known (by omega)
    simp [timeouts, eq]
  | succ s ih =>
    rw [timeouts, Stage.mean_thenIf _ _ _ law]
    have grow (k) (z : (patience I Y r b m).J → U) :
        R ⊆ ((patience I Y r b m).tree k R).run (unitAnswers F z) :=
      (costs_patience bits m k R _ ((card_le_card known).trans size)).1
    by_cases eq : R = S
    · subst eq
      refine le_trans (Stage.mean_mono (ψ := fun _ => 0) _ law fun k z hz => ?_) ?_
      · have same := Subset.antisymm (keeps_patience bits signal m k R z known hz) (grow k z)
        simp [same]
      · rw [Stage.mean_const _ law]
        positivity
    · have lt := card_lt_card (known.ssubset_of_ne eq)
      calc _ ≤ (patience I Y r b m).mean F w (fun R' =>
            ((#S - #R - 1 : ℕ) : ℝ) * (1 - γ / 2 ^ r) ^ m + if R' = R then 1 else 0) R := by
            refine Stage.mean_mono _ law fun k z hz => ?_
            have inside := keeps_patience bits signal m k R z known hz
            have outside := grow k z
            set R' := ((patience I Y r b m).tree k R).run (unitAnswers F z)
            by_cases h : R' = R
            · rw [h, ite_eq_right (not_not.mpr rfl), ite_eq_right eq, ite_eq_left rfl]
              have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (#S - #R - 1)) θ0
              linarith
            · have more := card_lt_card (outside.ssubset_of_ne (Ne.symm h))
              rw [ite_eq_left h, ite_eq_right h, add_zero]
              refine (ih inside (by omega)).trans (mul_le_mul_of_nonneg_right ?_ θ0)
              exact_mod_cast (show #S - #R' ≤ #S - #R - 1 by omega)
        _ = ((#S - #R - 1 : ℕ) : ℝ) * (1 - γ / 2 ^ r) ^ m +
            (patience I Y r b m).mean F w (fun R' => if R' = R then 1 else 0) R := by
            rw [Stage.mean_add, Stage.mean_const _ law]
        _ ≤ ((#S - #R - 1 : ℕ) : ℝ) * (1 - γ / 2 ^ r) ^ m + (1 - γ / 2 ^ r) ^ m :=
            add_le_add_right (patience_stays_le bits law signal pos le size known eq m) _
        _ = _ := by
            rw [show #S - #R = #S - #R - 1 + 1 by omega]
            push_cast
            ring

/-- **Stage timeouts.** Let `s ≥ r` and `m = ⌈log(s / δ) / p⌉` with `p = γ / 2^r`. The search that
gives up after `m` attempts in a row without a disagreement has error at most `δ`. It makes at most
`r m ≤ s m` attempts and at most `2 s m + r b` reads. -/
theorem timeoutCost {δ : ℝ} {s : ℕ} (bits : Fintype.card I ≤ 2 ^ b) (pos : 0 < γ) (le : γ ≤ 1)
    (hδ : 0 < δ) (hs : r ≤ s) (hs1 : 1 ≤ s) :
    Recovers I Y r γ δ (2 * (s * ⌈2 ^ r / γ * Real.log (s / δ)⌉₊) + r * b) := by
  set m := ⌈2 ^ r / γ * Real.log (s / δ)⌉₊ with hm
  have s0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have small : (s : ℝ) * (1 - γ / 2 ^ r) ^ m ≤ δ := by
    have p1 : γ / 2 ^ r ≤ 1 := (div_le_one (by positivity)).mpr
      (le.trans (one_le_pow₀ (by norm_num)))
    have enough : Real.log (s / δ) ≤ m * (γ / 2 ^ r) := by
      have h := mul_le_mul_of_nonneg_right (Nat.le_ceil (2 ^ r / γ * Real.log (s / δ)))
        (show 0 ≤ γ / 2 ^ r by positivity)
      have e : 2 ^ r / γ * Real.log (s / δ) * (γ / 2 ^ r) = Real.log (s / δ) := by field_simp
      rwa [e] at h
    have bound : (1 - γ / 2 ^ r) ^ m ≤ δ / s := by
      calc (1 - γ / 2 ^ r) ^ m ≤ Real.exp (-(γ / 2 ^ r)) ^ m :=
            pow_le_pow_left₀ (sub_nonneg.mpr p1) (Real.one_sub_le_exp_neg _) m
        _ = Real.exp (-(m * (γ / 2 ^ r))) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-Real.log (s / δ)) := Real.exp_le_exp.mpr (neg_le_neg enough)
        _ = δ / s := by rw [Real.exp_neg, Real.exp_log (div_pos s0 hδ), inv_div]
    calc (s : ℝ) * (1 - γ / 2 ^ r) ^ m ≤ s * (δ / s) := mul_le_mul_of_nonneg_left bound s0.le
      _ = δ := by field_simp
  have base : Recovers I Y r γ δ (2 * (r * m) + b * r) := by
    refine Stage.recovers (timeouts I Y r b m r) (costs_timeouts bits m r) ?_
    intro U _ F w S law signal size
    refine (mean_timeouts_le bits law signal pos le size m (empty_subset S)
      (by simpa using size)).trans (le_trans ?_ small)
    have p1 : γ / 2 ^ r ≤ 1 := (div_le_one (by positivity)).mpr
      (le.trans (one_le_pow₀ (by norm_num)))
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (sub_nonneg.mpr p1) m)
    exact_mod_cast (Nat.sub_le _ _).trans (size.trans hs)
  refine base.mono le_rfl ?_
  rw [Nat.mul_comm b r]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right m hs)) _

end WhichStep.Parents
