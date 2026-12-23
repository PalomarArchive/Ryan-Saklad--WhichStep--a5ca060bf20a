module

public import WhichStep.Basic.Compatibility

/-! # Many events at once, over all joint laws

Take finitely many laws `p i` on a finite set and an event `B i` for each. In every joint law of
them, the chance that all events hold is at most the least of the numbers `p i (B i)`, and it is
at least `1 - ∑ i, (1 - p i (B i))`. Here both bounds are attained.

* `exists_coupling_min`: all events hold together with the least of the probabilities.
* `exists_coupling_max`: they hold together with probability `max 0 (1 - ∑ i, (1 - p i (B i)))`.
* `exists_coupling_between`: every value between these two occurs.

The joint laws are mixtures of products. For the first take a part of equal mass out of every law
and let these parts occur together. For the second let the failures of the events exclude each
other as far as there is room.
-/

@[expose] public section

namespace WhichStep.Joint.Linked

open Basic.Probability Basic.Compatibility

variable {ι J X : Type*} [Fintype X]

/-- The mass of an event under a multiple of a law. -/
theorem eventMass_mul (M : X → ℝ) (l : ℝ) (S : Set X) :
    eventMass (fun t => l * M t) S = l * eventMass M S := by
  classical
  simp only [eventMass_def, Finset.mul_sum, mul_ite, mul_zero]

/-- The mass of an event under a mixture of two laws. -/
theorem eventMass_mix (M N : X → ℝ) (l m : ℝ) (S : Set X) :
    eventMass (fun t => l * M t + m * N t) S = l * eventMass M S + m * eventMass N S := by
  classical
  simp only [eventMass_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => by by_cases ht : t ∈ S <;> simp [ht]

/-- Take a part of mass `l` out of an event of a law. The part is `r` and the rest is `q`. -/
theorem exists_split {p : X → ℝ} (hp : IsProbVec p) (B : Set X) {l : ℝ} (l0 : 0 ≤ l)
    (hl : l ≤ eventMass p B) :
    ∃ r q : X → ℝ, IsProbVec r ∧ IsProbVec q ∧ (∀ x, l * r x + (1 - l) * q x = p x) ∧
      l * eventMass r B = l := by
  classical
  rcases eq_or_lt_of_le l0 with zero | pos
  · subst zero
    exact ⟨p, p, hp, hp, fun x => by ring, zero_mul _⟩
  rcases eq_or_lt_of_le (hl.trans (eventMass_le_one hp B)) with one | less
  · subst one
    have full : eventMass p B = 1 := le_antisymm (eventMass_le_one hp B) hl
    exact ⟨p, p, hp, hp, fun x => by ring, by rw [full, one_mul]⟩
  have mpos : 0 < eventMass p B := pos.trans_le hl
  have rest : 0 < 1 - l := sub_pos.mpr less
  let r (x : X) : ℝ := (if x ∈ B then p x else 0) / eventMass p B
  have hr : IsProbVec r := by
    refine ⟨fun x => div_nonneg (by split_ifs <;> simp [hp.nonneg]) mpos.le, ?_⟩
    rw [← Finset.sum_div, ← eventMass_def, div_self mpos.ne']
  have part (x : X) : l * r x ≤ p x := by
    by_cases hx : x ∈ B
    · simp only [r, hx, ite_true]
      rw [mul_div_assoc', div_le_iff₀ mpos, mul_comm]
      exact mul_le_mul_of_nonneg_left hl (hp.nonneg x)
    · simpa [r, hx] using hp.nonneg x
  refine ⟨r, fun x => (p x - l * r x) / (1 - l), hr, ⟨fun x => ?_, ?_⟩, fun x => ?_, ?_⟩
  · exact div_nonneg (sub_nonneg.mpr (part x)) rest.le
  · rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hp.sum_eq_one, hr.sum_eq_one,
      mul_one, div_self rest.ne']
  · rw [mul_div_cancel₀ _ rest.ne']
    ring
  · have inside : eventMass r B = 1 := by
      rw [← hr.sum_eq_one, eventMass_def]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ B <;> simp [r, hx]
    rw [inside, mul_one]

/-- The mass of an event for a law that is put together from two parts. -/
theorem eventMass_parts {p r q : X → ℝ} {l : ℝ} (eq : ∀ x, l * r x + (1 - l) * q x = p x)
    (B : Set X) : l * eventMass r B + (1 - l) * eventMass q B = eventMass p B := by
  classical
  simp only [eventMass_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ B <;> simp [hx, eq]

variable [Fintype ι] [DecidableEq ι] [DecidableEq X] [Fintype J] {p : ι → X → ℝ}

/-- Mix products of laws with the same weights for every coordinate. This is a joint law of the
mixed coordinates, and the chance that all events hold is the mixture of the products. -/
theorem exists_mixture {w : J → ℝ} (hw : IsProbVec w) {q : J → ι → X → ℝ}
    (hq : ∀ j i, IsProbVec (q j i)) (eq : ∀ i x, ∑ j, w j * q j i x = p i x) (B : ι → Set X) :
    ∃ M ∈ tablePolytope p,
      eventMass M {c | ∀ i, c i ∈ B i} = ∑ j, w j * ∏ i, eventMass (q j i) (B i) := by
  classical
  refine ⟨fun c => ∑ j, w j * tensor (q j) c, ⟨fun c => ?_, ?_, fun i x => ?_⟩, ?_⟩
  · exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (hw.nonneg j) ((isProbVec_tensor (hq j)).nonneg c)
  · rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, (isProbVec_tensor (hq _)).sum_eq_one, mul_one, hw.sum_eq_one]
  · rw [← eq i x]
    have one (j : J) : pushMass (fun c : ι → X => c i) (tensor (q j)) x = q j i x :=
      congrFun (pushMass_eval_tensor_of_normalized (q j) i fun k _ => (hq j k).sum_eq_one) x
    simp only [← one, pushMass, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : c i = x <;> simp [hc]
  · have box (j : J) : ∏ i, eventMass (q j i) (B i) =
        eventMass (tensor (q j)) {c | ∀ i, c i ∈ B i} := (eventMass_tensor_pi _ _).symm
    simp only [box]
    simp only [eventMass_def, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : c ∈ {c : ι → X | ∀ i, c i ∈ B i} <;> simp [hc]

/-- **All events together as often as possible.** Some joint law makes all events hold together with
the least of their probabilities. -/
theorem exists_coupling_min [Nonempty ι] (hp : ∀ i, IsProbVec (p i)) (B : ι → Set X) :
    ∃ M ∈ tablePolytope p, eventMass M {c | ∀ i, c i ∈ B i} = ⨅ i, eventMass (p i) (B i) := by
  classical
  obtain ⟨k, hk⟩ := exists_eq_ciInf_of_finite (f := fun i => eventMass (p i) (B i))
  set l := ⨅ i, eventMass (p i) (B i)
  have low (i : ι) : l ≤ eventMass (p i) (B i) := ciInf_le (Set.finite_range _).bddBelow i
  have l0 : 0 ≤ l := hk ▸ eventMass_nonneg (hp k).nonneg _
  have l1 : l ≤ 1 := (low k).trans (eventMass_le_one (hp k) _)
  choose r q hr hq eq inside using fun i => exists_split (hp i) (B i) l0 (low i)
  obtain ⟨M, hM, mass⟩ := exists_mixture (J := Bool) (p := p) (w := fun j => cond j l (1 - l))
    ⟨fun j => by cases j <;> simp [l0, l1], by simp⟩ (q := fun j i => cond j (r i) (q i))
    (fun j i => by cases j <;> simp [hr, hq]) (fun i x => by simp [eq]) B
  refine ⟨M, hM, mass.trans ?_⟩
  have first : l * ∏ i, eventMass (r i) (B i) = l := by
    by_cases zero : l = 0
    · rw [zero, zero_mul]
    · rw [Finset.prod_eq_one fun i _ => mul_left_cancel₀ zero ((inside i).trans (mul_one l).symm),
        mul_one]
  have second : (1 - l) * ∏ i, eventMass (q i) (B i) = 0 := by
    have parts := eventMass_parts (eq k) (B k)
    rw [inside k, hk, add_eq_left] at parts
    rcases mul_eq_zero.mp parts with h | h
    · rw [h, zero_mul]
    · rw [Finset.prod_eq_zero (Finset.mem_univ k) h, mul_zero]
  simp [first, second]

/-- **All events together as rarely as possible.** Some joint law makes all events hold together
with probability `max 0 (1 - ∑ i, (1 - p i (B i)))`. -/
theorem exists_coupling_max (hp : ∀ i, IsProbVec (p i)) (B : ι → Set X) :
    ∃ M ∈ tablePolytope p,
      eventMass M {c | ∀ i, c i ∈ B i} = max 0 (1 - ∑ i, (1 - eventMass (p i) (B i))) := by
  classical
  let γ (i : ι) : ℝ := eventMass (p i) (B i)ᶜ
  have γ_eq (i : ι) : 1 - eventMass (p i) (B i) = γ i := (eventMass_compl_eq (hp i) _).symm
  have γ0 (i : ι) : 0 ≤ γ i := eventMass_nonneg (hp i).nonneg _
  let S : ℝ := ∑ i, γ i
  have S0 : 0 ≤ S := Finset.sum_nonneg fun i _ => γ0 i
  have room : 0 < max 1 S := zero_lt_one.trans_le (le_max_left _ _)
  let l (i : ι) : ℝ := γ i / max 1 S
  have l0 (i : ι) : 0 ≤ l i := div_nonneg (γ0 i) room.le
  have low (i : ι) : l i ≤ γ i := div_le_self (γ0 i) (le_max_left _ _)
  have total : ∑ i, l i = S / max 1 S := (Finset.sum_div _ _ _).symm
  have total_le : ∑ i, l i ≤ 1 := by
    rw [total, div_le_one room]
    exact le_max_right _ _
  choose r q hr hq eq outside using fun i => exists_split (hp i) (B i)ᶜ (l0 i) (low i)
  obtain ⟨M, hM, mass⟩ := exists_mixture (J := Option ι) (p := p)
    (w := fun j => j.elim (1 - ∑ i, l i) l)
    ⟨fun j => by cases j <;> simp [l0, total_le], by simp [Fintype.sum_option]⟩
    (q := fun j i => if j = some i then r i else q i)
    (fun j i => by split_ifs <;> simp [hr, hq]) (fun i x => by
      rw [← eq i x, Fintype.sum_option]
      have split (j : ι) : l j * (if some j = some i then r i else q i) x =
          l j * q i x + if j = i then l i * (r i x - q i x) else 0 := by
        by_cases hj : j = i
        · subst hj
          simp
          ring
        · simp [hj]
      simp only [Option.elim_some, Option.elim_none, split, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul]
      simp
      ring) B
  refine ⟨M, hM, mass.trans ?_⟩
  rw [Fintype.sum_option]
  have gone (j : ι) :
      l j * ∏ i, eventMass (if some j = some i then r i else q i) (B i) = 0 := by
    by_cases zero : l j = 0
    · rw [zero, zero_mul]
    · have all : eventMass (r j) (B j)ᶜ = 1 :=
        mul_left_cancel₀ zero ((outside j).trans (mul_one _).symm)
      have none : eventMass (r j) (B j) = 0 := by
        have := eventMass_compl_eq (hr j) (B j)
        linarith
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simpa using none), mul_zero]
  simp only [Option.elim_some, Option.elim_none, gone, Finset.sum_const_zero, add_zero, γ_eq]
  change _ = max 0 (1 - S)
  rcases le_total 1 S with big | small
  · rw [total, max_eq_right big, div_self (zero_lt_one.trans_le big).ne', sub_self, zero_mul,
      max_eq_left (by linarith)]
  · have same (i : ι) : l i = γ i := by simp [l, max_eq_left small]
    have sum_same : ∑ i, l i = S := Finset.sum_congr rfl fun i _ => same i
    rw [sum_same, max_eq_right (by linarith)]
    by_cases one : 1 - S = 0
    · rw [one, zero_mul]
    · have each (i : ι) : eventMass (q i) (B i) = 1 := by
        have parts := eventMass_parts (eq i) (B i)ᶜ
        rw [outside i, same i, add_eq_left] at parts
        have less : γ i ≤ S := Finset.single_le_sum (fun j _ => γ0 j) (Finset.mem_univ i)
        have pos : 1 - γ i ≠ 0 := by
          intro h
          exact one (le_antisymm (by linarith) (by linarith))
        have zero := (mul_eq_zero.mp parts).resolve_left pos
        rw [eventMass_compl_eq (hq i)] at zero
        linarith
      simp [each]

/-- **Every value between the two bounds occurs.** -/
theorem exists_coupling_between [Nonempty ι] (hp : ∀ i, IsProbVec (p i)) (B : ι → Set X) {t : ℝ}
    (low : max 0 (1 - ∑ i, (1 - eventMass (p i) (B i))) ≤ t)
    (high : t ≤ ⨅ i, eventMass (p i) (B i)) :
    ∃ M ∈ tablePolytope p, eventMass M {c | ∀ i, c i ∈ B i} = t := by
  classical
  obtain ⟨M, hM, least⟩ := exists_coupling_max hp B
  obtain ⟨N, hN, most⟩ := exists_coupling_min hp B
  have mem := Set.mem_Icc.mpr ⟨low, high⟩
  rw [← segment_eq_Icc (low.trans high)] at mem
  obtain ⟨a, b, a0, b0, ab, rfl⟩ := mem
  refine ⟨fun c => a * M c + b * N c, ⟨fun c => ?_, ?_, fun i x => ?_⟩, ?_⟩
  · exact add_nonneg (mul_nonneg a0 (hM.1 c)) (mul_nonneg b0 (hN.1 c))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hM.2.1, hN.2.1, mul_one,
      mul_one, ab]
  · have one := hM.2.2 i x
    have two := hN.2.2 i x
    rw [← eventMass_fiber] at one two ⊢
    rw [eventMass_mix, one, two, ← add_mul, ab, one_mul]
  · rw [eventMass_mix, least, most, smul_eq_mul, smul_eq_mul]

end WhichStep.Joint.Linked
