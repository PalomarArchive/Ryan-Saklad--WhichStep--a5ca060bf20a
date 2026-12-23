module

public import WhichStep.Joint.GeometricGridStatement
public import WhichStep.Joint.PassGrid

/-! # Bounding the relative error of a shared grid

Move each boundary `x` to `1 - (1-x)/ρ`. This contracts every column by the same factor
and moves its left endpoint at least as far as the old right endpoint, except in the last
column. There the profile is constant. Thus the horizontal upper sum costs at most one
factor of `ρ` and rounding heights upwards costs at most another.
-/

@[expose] public section

namespace WhichStep.Joint.GeometricGrid

open Set MeasureTheory PassGrid

variable {ρ : ℝ} {m D : ℕ} {p : ℝ → ℝ}

section Heights

private theorem level_mono (hρ : 1 < ρ) (m : ℕ) : Monotone (level ρ m) := by
  intro i j ij
  have pos := inv_pos.mpr (zero_lt_one.trans hρ)
  by_cases hi : i = 0
  · rw [hi, level, ite_eq_left rfl, level]
    split <;> positivity
  have hj : j ≠ 0 := by omega
  simp only [level, ite_eq_right hi, ite_eq_right hj]
  exact pow_le_pow_of_le_one pos.le (inv_lt_one_of_one_lt₀ hρ).le (by omega)

private theorem rank_spec (ρ : ℝ) (m : ℕ) {x : ℝ} (hx : x ≤ 1) :
    x ≤ level ρ m (rank ρ m x).val ∧
    ∀ j : Fin (m + 1 + 1), x ≤ level ρ m j.val → rank ρ m x ≤ j := by
  let s := Finset.univ.filter fun i : Fin (m + 1 + 1) => x ≤ level ρ m i.val
  have ne : s.Nonempty := by
    refine ⟨Fin.last (m + 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [level] using hx
  have eq : rank ρ m x = s.min' ne := dite_eq_left ne
  rw [eq]
  exact ⟨(Finset.mem_filter.mp (s.min'_mem ne)).2, fun j hj =>
    Finset.min'_le s j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)⟩

private theorem inv_mesh (hD : 0 < D) (hm : (D : ℝ) ≤ ρ ^ m) :
    ρ⁻¹ ^ m ≤ 1 / (D : ℝ) := by
  rw [inv_pow, ← one_div]
  exact one_div_le_one_div_of_le (by exact_mod_cast hD) hm

/-- A positive height cannot fall below the first positive grid level. -/
private theorem rank_upper (hρ : 1 < ρ) (hD : 0 < D) (hm : (D : ℝ) ≤ ρ ^ m)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (floor : 0 < x → 1 / (D : ℝ) ≤ x) :
    level ρ m (rank ρ m x).val ≤ ρ * x := by
  have pos := zero_lt_one.trans hρ
  have spec := rank_spec ρ m hx.2
  generalize eq : rank ρ m x = k at *
  by_cases zero : k.val = 0
  · simp only [level, ite_eq_left zero]
    exact mul_nonneg pos.le hx.1
  have smaller (i : ℕ) (lt : i < k.val) : level ρ m i < x := by
    by_contra! bad
    have le := spec.2 ⟨i, lt.trans k.isLt⟩ bad
    exact lt.not_ge le
  by_cases one : k.val = 1
  · have xp : 0 < x := by simpa [level] using smaller 0 (Nat.pos_of_ne_zero zero)
    simp only [one, level, Nat.one_ne_zero, ite_false, Nat.add_sub_cancel]
    exact (inv_mesh hD hm).trans ((floor xp).trans (le_mul_of_one_le_left xp.le hρ.le))
  have prev := smaller (k.val - 1) (by omega)
  have step : level ρ m k.val = ρ * level ρ m (k.val - 1) := by
    have ne : k.val - 1 ≠ 0 := by omega
    have sub : m + 1 - (k.val - 1) = (m + 1 - k.val) + 1 := by omega
    rw [level, ite_eq_right zero, level, ite_eq_right ne, sub, pow_succ]
    field_simp
  rw [step]
  exact mul_le_mul_of_nonneg_left prev.le pos.le

end Heights

section Columns

private theorem endpoints (hρ : 1 < ρ) (m : ℕ) :
    Monotone (edge ρ m) ∧ ∀ j, edge ρ m (j + 1) ∈ Ioc (0 : ℝ) 1 := by
  have pos := inv_pos.mpr (zero_lt_one.trans hρ)
  have small := inv_lt_one_of_one_lt₀ hρ
  constructor
  · intro i j ij
    unfold edge
    split_ifs with hi hj
    · exact sub_le_sub_left (pow_le_pow_of_le_one pos.le small.le ij) _
    · exact sub_le_self _ (pow_nonneg pos.le _)
    · omega
    · exact le_rfl
  · intro j
    unfold edge
    split
    · exact ⟨sub_pos.mpr (pow_lt_one₀ pos.le small (by omega)),
        sub_le_self _ (pow_nonneg pos.le _)⟩
    · exact ⟨zero_lt_one, le_rfl⟩

private theorem integrable (hp : IsProfile p) : IntervalIntegrable p volume 0 1 := by
  let q (x : ℝ) := if x = 0 then 0 else p x
  have mono : MonotoneOn q (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro x hx y hy xy
    by_cases yz : y = 0
    · exact le_of_eq (congrArg q (le_antisymm xy (yz ▸ hx.1)))
    have my : y ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne hy.1 (Ne.symm yz), hy.2⟩
    unfold q
    rw [ite_eq_right yz]
    split_ifs with xz
    · exact (hp.2 my).1
    · exact hp.1 ⟨lt_of_le_of_ne hx.1 (Ne.symm xz), hx.2⟩ my xy
  apply mono.intervalIntegrable.congr_uIoo
  rw [uIoo_of_le zero_le_one]
  exact fun x hx => ite_eq_right hx.1.ne'

private theorem split_integral (hp : IsProfile p) {a : ℕ → ℝ}
    (mon : Monotone a) (lo : 0 ≤ a 0) (hi : a (m + 1) = 1) :
    (∀ j : Fin (m + 1), IntervalIntegrable p volume (a j.val) (a (j.val + 1))) ∧
    (∑ j : Fin (m + 1), ∫ x in a j.val..a (j.val + 1), p x) = ∫ x in a 0..1, p x := by
  have ok (k : ℕ) (lt : k < m + 1) : IntervalIntegrable p volume (a k) (a (k + 1)) := by
    apply (integrable hp).mono_set
    rw [uIcc_of_le zero_le_one, uIcc_of_le (mon (Nat.le_succ _))]
    exact Icc_subset_Icc (lo.trans (mon (Nat.zero_le _))) ((mon lt).trans_eq hi)
  refine ⟨fun j => ok _ j.isLt, ?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun k => ∫ x in a k..a (k + 1), p x)]
  rw [intervalIntegral.sum_integral_adjacent_intervals ok, hi]

private theorem rectangles (hρ : 1 < ρ) (hD : 0 < D) (hm : (D : ℝ) ≤ ρ ^ m)
    (hp : IsMesh D p) :
    (∑ j : Fin (m + 1), (edge ρ m (j.val + 1) - edge ρ m j.val) *
        p (edge ρ m (j.val + 1))) ∈
      Icc (∫ x in (0 : ℝ)..1, p x) (ρ * ∫ x in (0 : ℝ)..1, p x) := by
  have pos := zero_lt_one.trans hρ
  let a := edge ρ m
  have start : a 0 = 0 := by simp [a, edge]
  have last : a (m + 1) = 1 := by simp [a, edge]
  obtain ⟨mon, right⟩ := endpoints hρ m
  have nonneg (k : ℕ) : 0 ≤ a k := start.ge.trans (mon (Nat.zero_le _))
  have width (k : ℕ) : a k ≤ a (k + 1) := mon (Nat.le_succ k)
  have below (k : ℕ) : a (k + 1) ≤ 1 := (right k).2
  constructor
  · obtain ⟨int, sum⟩ := split_integral (a := a) hp.1 mon start.ge last
    rw [start] at sum
    rw [← sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have bound := intervalIntegral.integral_mono_on_of_le_Ioo (width j.val) (int j)
      (intervalIntegrable_const (c := p (a (j.val + 1)))) fun x hx =>
        hp.1.1 ⟨(nonneg j.val).trans_lt hx.1, hx.2.le.trans (below _)⟩ (right _) hx.2.le
    rw [intervalIntegral.integral_const, smul_eq_mul] at bound
    exact bound
  · let b := fun k => 1 - (1 - a k) / ρ
    have bm : Monotone b := fun _ _ h => sub_le_sub_left
      (div_le_div_of_nonneg_right (sub_le_sub_left (mon h) _) pos.le) _
    have bl : 0 ≤ b 0 := by
      unfold b
      rw [start, sub_zero]
      exact sub_nonneg.mpr ((div_le_one pos).mpr hρ.le)
    have br : b (m + 1) = 1 := by simp [b, last]
    have shift (k : ℕ) (lt : k < m) : b k = a (k + 1) := by
      unfold b a
      rw [edge, ite_eq_left lt.le, edge, ite_eq_left (Nat.succ_le_of_lt lt),
        sub_sub_cancel, pow_succ, div_eq_mul_inv]
    have point (j : Fin (m + 1)) (x : ℝ) (hx : x ∈ Ioo (b j.val) (b (j.val + 1))) :
        p (a (j.val + 1)) ≤ p x := by
      have up : x ≤ 1 := hx.2.le.trans ((bm j.isLt).trans_eq br)
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with lt | eq
      · have le := (shift _ lt).ge.trans hx.1.le
        exact hp.1.1 (right _) ⟨(right _).1.trans_le le, up⟩ le
      · have bound : 1 - 1 / (D : ℝ) ≤ b m := by
          have am : a m = 1 - ρ⁻¹ ^ m := by simp [a, edge]
          unfold b
          rw [am, sub_sub_cancel]
          exact sub_le_sub_left ((div_le_self (pow_nonneg (by positivity) _) hρ.le).trans
            (inv_mesh hD hm)) _
        rw [eq] at hx ⊢
        rw [last, hp.2.2 x ⟨bound.trans_lt hx.1, up⟩]
    obtain ⟨int, sum⟩ := split_integral hp.1 bm bl br
    have le : (∫ x in b 0..1, p x) ≤ ∫ x in (0 : ℝ)..1, p x := by
      refine intervalIntegral.integral_mono_interval bl ((bm (Nat.zero_le _)).trans_eq br)
        le_rfl ?_ (integrable hp.1)
      exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => (hp.1.2 hx).1
    apply le_trans _ (mul_le_mul_of_nonneg_left le pos.le)
    rw [← sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have bound := intervalIntegral.integral_mono_on_of_le_Ioo (bm (Nat.le_succ j.val))
      (intervalIntegrable_const (c := p (a (j.val + 1)))) (int j) (point j)
    rw [intervalIntegral.integral_const, smul_eq_mul] at bound
    apply le_trans _ (mul_le_mul_of_nonneg_left bound pos.le)
    change (a _ - a _) * _ ≤ _
    apply le_of_eq
    unfold b
    field_simp
    ring

end Columns

variable {H V : Type} [Fintype H] [Nonempty H] {f : H → V → ℝ → ℝ}

/-- Taking a maximum of profiles preserves both the height floor and the plateau. -/
theorem highest_mesh (hf : ∀ h b, IsMesh D (f h b)) (z : H → V) : IsMesh D (highest f z) := by
  refine ⟨highest_profile (fun h b => (hf h b).1) z, ?_, ?_⟩
  · intro t ht
    obtain ⟨h, _, eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun h => f h (z h) t
    rw [highest, eq]
    exact (hf h (z h)).2.1 t ht
  · intro t ht
    unfold highest
    exact Finset.sup'_congr Finset.univ_nonempty rfl fun h _ => (hf h (z h)).2.2 t ht

private theorem mark_val (hρ : 1 < ρ) (hf : ∀ h b, IsMesh D (f h b)) (z : H → V)
    (j : Fin (m + 1)) :
    (mark ρ m f z).val j = rank ρ m (highest f z (edge ρ m (j.val + 1))) := by
  obtain ⟨mon, right⟩ := endpoints hρ m
  have hp := (highest_mesh hf z).1
  have ok : Monotone (fun i : Fin (m + 1) => rank ρ m (highest f z (edge ρ m (i.val + 1)))) := by
    intro i k le
    refine (rank_spec ρ m (hp.2 (right i.val)).2).2 _ ?_
    exact (hp.1 (right _) (right _) (mon (Nat.succ_le_succ le))).trans
      (rank_spec ρ m (hp.2 (right k.val)).2).1
  simp only [mark, dite_eq_left ok]

theorem bounds : Bounds := by
  intro H V _ _ ρ m D f hρ hD hm hf
  obtain ⟨mon, right⟩ := endpoints hρ m
  have pos := zero_lt_one.trans hρ
  have width (j : Fin (m + 1)) : 0 ≤ edge ρ m (j.val + 1) - edge ρ m j.val :=
    sub_nonneg.mpr (mon (Nat.le_succ _))
  have hp := highest_mesh hf
  have upper (z : H → V) (j : Fin (m + 1)) :
      highest f z (edge ρ m (j.val + 1)) ≤ level ρ m ((mark ρ m f z).val j).val := by
    rw [mark_val hρ hf]
    exact (rank_spec ρ m ((hp z).1.2 (right _)).2).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z h j
    apply le_trans _ (upper z j)
    exact Finset.le_sup' (fun i => f i (z i) (edge ρ m (j.val + 1))) (Finset.mem_univ h)
  · intro z e ok
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (width j)
    rw [mark_val hρ hf]
    refine level_mono hρ m ((rank_spec ρ m ((hp z).1.2 (right _)).2).2 (e.val j) ?_)
    exact Finset.sup'_le _ _ fun h _ => ok h j
  · intro z
    exact (rectangles hρ hD hm (hp z)).1.trans (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (upper z j) (width j))
  · intro z
    rw [pow_two, mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (rectangles hρ hD hm (hp z)).2 pos.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_left_comm ρ, mark_val hρ hf]
    exact mul_le_mul_of_nonneg_left (rank_upper hρ hD hm ((hp z).1.2 (right _))
      ((hp z).2.1 _ (right _))) (width j)

end WhichStep.Joint.GeometricGrid
