module

public import WhichStep.Joint.PassGridStatement
public import WhichStep.Joint.QuantileRows

/-! # An additive bound for rounding the upper envelope of the quantiles

At a right endpoint rounding up commutes with taking the maximum. Thus the horizontal
error is bounded by comparing the two rectangle sums of a single nondecreasing function.
The height rounded upwards in each column adds at most one further mesh in area.
-/

@[expose] public section

namespace WhichStep.Joint.PassGrid

open MeasureTheory Set

variable {m : ℕ} {p : ℝ → ℝ}

/-- Adding the column index to its height gives a strictly increasing list of `m`
positions among `2 * m`. Thus the number of grids is at most `4 ^ m`. -/
theorem card_le (m : ℕ) : Fintype.card (Grid m) ≤ 4 ^ m := by
  let code (e : Grid m) (j : Fin m) : Fin (2 * m) :=
    ⟨j.val + (e.val j).val, by have := (e.val j).isLt; omega⟩
  have strict (e : Grid m) : StrictMono (code e) :=
    fun _ _ lt => Nat.add_lt_add_of_lt_of_le lt (e.property lt.le)
  have inj : Function.Injective (fun e => Set.range (code e)) := by
    intro e e' eq
    have same := ((strict e).range_inj_of_wellFoundedLT (strict e')).mp eq
    exact Subtype.ext (funext fun j => Fin.ext (Nat.add_left_cancel
      (congrArg Fin.val (congrFun same j))))
  apply (Fintype.card_le_of_injective _ inj).trans
  rw [Fintype.card_set, Fintype.card_fin, pow_mul]
  norm_num

private theorem level (hm : 0 < m) (j : Fin m) : (j.val + 1 : ℝ) / m ∈ Ioc (0 : ℝ) 1 := by
  have h : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨by positivity, (div_le_one h).mpr ?_⟩
  exact_mod_cast j.isLt

private theorem height_valid (hm : 0 < m) (hp : IsProfile p) :
    Monotone (height (m := m) p) ∧ ∀ j : Fin m, height p j ≤ m := by
  constructor
  · intro i j le
    apply Nat.ceil_mono
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
    exact hp.1 (level hm i) (level hm j) (div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.add_le_add_right le 1) (Nat.cast_nonneg m))
  · intro j
    apply Nat.ceil_le.mpr
    exact mul_le_of_le_one_right (Nat.cast_nonneg m) (hp.2 (level hm j)).2

/-- A right rectangle sum exceeds the integral times `m` by at most one. There is no
condition on the value assigned to the quantile at level zero. -/
private theorem right_rectangles (hm : 0 < m) (hp : IsProfile p) :
    (∑ j : Fin m, p ((j.val + 1 : ℝ) / m)) ∈
      Icc ((m : ℝ) * ∫ t in (0 : ℝ)..1, p t)
        ((m : ℝ) * (∫ t in (0 : ℝ)..1, p t) + 1) := by
  have h : (0 : ℝ) < m := by exact_mod_cast hm
  let q (t : ℝ) := if t = 0 then 0 else p (t / m)
  have arg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (0 + m)) (ne : t ≠ 0) :
      t / m ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos (lt_of_le_of_ne ht.1 ne.symm) h, (div_le_one h).mpr (by simpa using ht.2)⟩
  have mono : MonotoneOn q (Icc (0 : ℝ) (0 + m)) := by
    intro t ht u hu le
    by_cases uz : u = 0
    · exact le_of_eq (congrArg q (le_antisymm le (uz ▸ ht.1)))
    rw [show q u = p (u / m) from ite_eq_right uz]
    by_cases tz : t = 0
    · rw [show q t = 0 from ite_eq_left tz]
      exact (hp.2 (arg hu uz)).1
    rw [show q t = p (t / m) from ite_eq_right tz]
    exact hp.1 (arg ht tz) (arg hu uz) (div_le_div_of_nonneg_right le h.le)
  have mass : (∫ t in (0 : ℝ)..0 + m, q t) = (m : ℝ) * ∫ t in (0 : ℝ)..1, p t := by
    rw [zero_add]
    calc
      _ = ∫ t in (0 : ℝ)..m, p (t / m) := by
        rw [intervalIntegral.integral_of_le h.le, intervalIntegral.integral_of_le h.le]
        exact setIntegral_congr_fun measurableSet_Ioc (fun t ht => ite_eq_right ht.1.ne')
      _ = _ := by rw [intervalIntegral.integral_comp_div p h.ne', zero_div, div_self h.ne',
        smul_eq_mul]
  have right : (∑ j : Fin m, p ((j.val + 1 : ℝ) / m)) =
      ∑ j ∈ Finset.range m, q (0 + ↑(j + 1)) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => p ((j + 1 : ℝ) / m))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [zero_add]
    unfold q
    rw [ite_eq_right (by positivity)]
    push_cast
    rfl
  rw [right, ← mass]
  refine ⟨mono.integral_le_sum, ?_⟩
  have shift := (Finset.sum_range_succ' (fun j : ℕ => q (0 + j)) m).symm.trans
    (Finset.sum_range_succ _ m)
  have endpt : q (0 + m) ≤ 1 := by simpa [q, h.ne'] using (hp.2 (right_mem_Ioc.mpr
    (zero_lt_one : (0 : ℝ) < 1))).2
  have start : q (0 + ↑(0 : ℕ)) = 0 := by simp [q]
  linarith [mono.sum_le_integral]

private theorem height_area (hm : 0 < m) (hp : IsProfile p) :
    (∑ j : Fin m, (height p j : ℝ)) / (m : ℝ) ^ 2 ∈
      Icc (∫ t in (0 : ℝ)..1, p t) ((∫ t in (0 : ℝ)..1, p t) + 2 / m) := by
  have h : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨lo, hi⟩ := right_rectangles hm hp
  constructor
  · rw [le_div_iff₀ (by positivity), pow_two]
    calc
      _ = (m : ℝ) * (m * ∫ t in (0 : ℝ)..1, p t) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left lo h.le).trans (by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => Nat.le_ceil _)
  · rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ ∑ j : Fin m, ((m : ℝ) * p ((j.val + 1 : ℝ) / m) + 1) :=
        Finset.sum_le_sum fun j _ =>
          (Nat.ceil_lt_add_one (mul_nonneg h.le (hp.2 (level hm j)).1)).le
      _ = (m : ℝ) * (∑ j : Fin m, p ((j.val + 1 : ℝ) / m)) + m := by
        simp [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by
        apply (add_le_add_left (mul_le_mul_of_nonneg_left hi h.le) (m : ℝ)).trans
        field_simp
        linarith

variable {H V : Type} [Fintype H] [Nonempty H] {f : H → V → ℝ → ℝ}

/-- A finite maximum of profiles is still a profile. -/
theorem profile_sup {ι : Type} {B : Finset ι} (ne : B.Nonempty) {p : ι → ℝ → ℝ}
    (all : ∀ i ∈ B, IsProfile (p i)) : IsProfile fun t => B.sup' ne fun i => p i t := by
  constructor
  · intro t ht u hu le
    exact Finset.sup'_le _ _ fun i hi =>
      ((all i hi).1 ht hu le).trans (Finset.le_sup' (fun i => p i u) hi)
  · intro t ht
    obtain ⟨i, hi, eq⟩ := Finset.exists_mem_eq_sup' ne fun i => p i t
    change (B.sup' ne fun i => p i t) ∈ Icc (0 : ℝ) 1
    rw [eq]
    exact (all i hi).2 ht

theorem highest_profile (hf : ∀ h b, IsProfile (f h b)) (z : H → V) :
    IsProfile (highest f z) :=
  profile_sup (p := fun h => f h (z h)) Finset.univ_nonempty fun h _ => hf h (z h)

theorem mark_val (hm : 0 < m) (hf : ∀ h b, IsProfile (f h b)) (z : H → V) (j : Fin m) :
    ((mark m f z).val j).val = height (highest f z) j := by
  simp only [mark, dite_eq_left (height_valid hm (highest_profile hf z))]

/-- The integer height of the largest profile is the maximum of the integer heights. -/
theorem height_highest (z : H → V) (j : Fin m) :
    height (highest f z) j =
      Finset.univ.sup' Finset.univ_nonempty (fun h => height (f h (z h)) j) := by
  apply le_antisymm
  · obtain ⟨h, hh, eq⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := H))
      fun h => f h (z h) ((j.val + 1 : ℝ) / m)
    rw [height, highest, eq]
    exact Finset.le_sup' (fun h => height (f h (z h)) j) hh
  · apply Finset.sup'_le
    intro h hh
    apply Nat.ceil_mono
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun h => f h (z h) ((j.val + 1 : ℝ) / m)) hh) (Nat.cast_nonneg _)

/-- Among fitting grids, taking the upper envelope gives least cost. -/
theorem area_mark_le (hm : 0 < m) (hf : ∀ h b, IsProfile (f h b))
    (z : H → V) (e : Grid m) (ok : ∀ h, fits f h (z h) e) :
    area (mark m f z) ≤ area e := by
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => ?_) (sq_nonneg _)
  rw [mark_val hm hf, height_highest]
  exact Nat.cast_le.mpr (Finset.sup'_le _ _ fun h _ => ok h j)

/-- Both rounding losses are paid only once for the whole maximum. -/
theorem bounds : Bounds := by
  intro H V _ _ m f hm hf
  have bound (z : H → V) : area (mark m f z) ∈ Icc (value f z) (value f z + 2 / m) := by
    simp only [area, mark_val hm hf]
    exact height_area hm (highest_profile hf z)
  refine ⟨?_, fun z e fit => (bound z).1.trans (area_mark_le hm hf z e fit),
    fun z => (bound z).2⟩
  intro z h j
  rw [mark_val hm hf, height_highest]
  exact Finset.le_sup' (fun i => height (f i (z i)) j) (Finset.mem_univ h)

open Basic.Sequence Basic.Probability
open Frequency Quantile

variable [Fintype V] [Nonempty V] {T : ℕ} {K : TokenKernel V} {s : Fin T → V}

/-- The score quantiles of the pass recursion meet the profile conditions, including the
constant score at the recorded history. -/
theorem rowQuantile_profile (hK : IsRowStochastic K) (hs : Observed K s)
    (g : List V → Bool) (D : Finset (Fin T)) (r : Fin T) (x : Fin r → V) :
    IsProfile (rowQuantile K s r (answerScore K s g D r) x) := by
  classical
  let c := answerScore K s g D r x
  have unit (b : V) : c b ∈ Icc (0 : ℝ) 1 := by
    have aux (a : V) := passBound_mem_Icc (g := g) (D := D) hK hs
      (T - (r.val + 1)) (List.ofFn x ++ [a])
    exact ⟨(aux (s r)).1.trans (le_max_left _ _), max_le (aux (s r)).2 (aux b).2⟩
  unfold rowQuantile
  by_cases fact : x = past s r
  · simp only [ite_eq_left fact]
    exact ⟨monotoneOn_const, fun _ _ => unit (s r)⟩
  simp only [ite_eq_right fact]
  let a := K (before [] s r) (s r)
  have pos : 0 < a := hs r
  have le : a ≤ 1 := (hK _).le_one _
  have ok {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : a * t ∈ Ioc (0 : ℝ) 1 :=
    ⟨mul_pos pos ht.1, (mul_le_of_le_one_right pos.le ht.2).trans le⟩
  have prob := hK (List.ofFn x)
  constructor
  · intro t ht u hu tu
    apply (scoreQuantile_le_iff prob (ok ht).1 (ok ht).2).mpr
    exact (mul_le_mul_of_nonneg_left tu pos.le).trans
      ((scoreQuantile_le_iff (c := c) prob (ok hu).1 (ok hu).2).mp le_rfl)
  · intro t ht
    obtain ⟨b, least⟩ := exists_isLeast_level (c := c) prob (ok ht).1 (ok ht).2
    change scoreQuantile (K (List.ofFn x)) c (a * t) ∈ Icc (0 : ℝ) 1
    rw [scoreQuantile, least.csInf_eq]
    exact unit b

/-- The profiles sent to the first variable depth are maxima of these quantiles over
the sets of histories they can reach. -/
theorem rowQuantile_max_profile (hK : IsRowStochastic K) (hs : Observed K s)
    (g : List V → Bool) (D : Finset (Fin T)) (r : Fin T)
    {B : Finset (Fin r → V)} (ne : B.Nonempty) :
    IsProfile fun t => B.sup' ne fun x => rowQuantile K s r (answerScore K s g D r) x t :=
  profile_sup (p := rowQuantile K s r (answerScore K s g D r)) ne fun x _ =>
    rowQuantile_profile hK hs g D r x

end WhichStep.Joint.PassGrid
