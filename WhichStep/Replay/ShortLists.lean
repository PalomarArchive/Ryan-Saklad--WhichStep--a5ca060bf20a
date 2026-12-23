module

public import WhichStep.Replay.PairingOnLaws
public import WhichStep.Replay.ShortListsStatement

/-! # Short lists settle how often the answer stays

This file proves `StayingIsForced` and `FewLawsForceStaying`.

From the law `m = stayLaw p q a` to `p` and to `q` no token gains odds against `a`. So if the answer
to `m` is `a`, so are the other two. For every other token `b` the odds of `b` against `a` in `m`
are those in `p` or those in `q`. So if the answer to `m` is `b`, one of the other two answers is
not `a`. For the token with the smallest ratio `q a / p a` the law `m` is `q`, and for the one with
the largest ratio it is `p` (`stayLaw_eq_right`, `stayLaw_eq_left`), so these two tokens need no
further law.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open scoped Finset
open Basic.Probability (IsProbVec)
open Basic.Sampling (agreementCell)

universe u

variable {n : ℕ} {p q : Fin (n + 3) → ℝ} {a : Fin (n + 3)}

private theorem stay_nonneg (hp : IsProbVec p) (a b : Fin (n + 3)) :
    0 ≤ max (p b / p a) (q b / q a) :=
  le_max_of_le_left (div_nonneg (hp.1 b) (hp.1 a))

/-- The weights of `stayLaw p q a` have a positive sum, because the one of `a` is one. -/
private theorem stay_sum_pos (hp : IsProbVec p) (pa : 0 < p a) :
    0 < ∑ c, max (p c / p a) (q c / q a) := by
  refine lt_of_lt_of_le one_pos (le_trans ?_ (Finset.single_le_sum
    (fun c _ => stay_nonneg (q := q) hp a c) (Finset.mem_univ a)))
  rw [div_self pa.ne']
  exact le_max_left _ _

theorem isProbVec_stayLaw (hp : IsProbVec p) (pa : 0 < p a) : IsProbVec (stayLaw p q a) := by
  have pos := stay_sum_pos (q := q) hp pa
  refine ⟨fun b => div_nonneg (stay_nonneg hp a b) pos.le, ?_⟩
  simp only [stayLaw]
  rw [← Finset.sum_div, div_self pos.ne']

/-- The probability of `a` in `stayLaw p q a` is the chance that two Gumbel-max draws from `p` and
`q` with one noise are both `a`. -/
theorem stayLaw_self (pa : 0 < p a) (qa : 0 < q a) : stayLaw p q a a = agreementCell p q a := by
  rw [stayLaw, div_self pa.ne', div_self qa.ne', max_self, agreementCell,
    ite_eq_right (not_or.mpr ⟨pa.ne', qa.ne'⟩)]

/-- If no token has a smaller ratio `q b / p b` than `a`, then `stayLaw p q a` is `q`. -/
theorem stayLaw_eq_right (hq : IsProbVec q) (pa : 0 < p a) (qa : 0 < q a)
    (least : ∀ b, q a * p b ≤ q b * p a) : stayLaw p q a = q := by
  have h (b) : max (p b / p a) (q b / q a) = q b / q a := max_eq_right <|
    (div_le_div_iff₀ pa qa).mpr (by linarith [least b])
  funext b
  simp only [stayLaw, h]
  rw [← Finset.sum_div, hq.2, div_div_div_cancel_right₀ qa.ne', div_one]

/-- If no token has a larger ratio `q b / p b` than `a`, then `stayLaw p q a` is `p`. -/
theorem stayLaw_eq_left (hp : IsProbVec p) (pa : 0 < p a) (qa : 0 < q a)
    (most : ∀ b, q b * p a ≤ q a * p b) : stayLaw p q a = p := by
  have h (b) : max (p b / p a) (q b / q a) = p b / p a := max_eq_left <|
    (div_le_div_iff₀ qa pa).mpr (by linarith [most b])
  funext b
  simp only [stayLaw, h]
  rw [← Finset.sum_div, hp.2, div_div_div_cancel_right₀ pa.ne', div_one]

theorem stayingIsForced : StayingIsForced.{u} := by
  intro n F p q a hp hq vp vq pa qa hm Ω _ μ _ S cal stab
  have total := stay_sum_pos (q := q) vp pa
  have cancel {x y : ℝ} {i j : Fin (n + 3)}
      (h : x * stayLaw p q a j < y * stayLaw p q a i) :
      x * max (p j / p a) (q j / q a) < y * max (p i / p a) (q i / q a) := by
    simp only [stayLaw, mul_div_assoc'] at h
    exact (div_lt_div_iff_of_pos_right total).mp h
  have one : max (p a / p a) (q a / q a) = 1 := by rw [div_self pa.ne', div_self qa.ne', max_self]
  have iff : ∀ᵐ ω ∂μ, S (stayLaw p q a) ω = a ↔ S p ω = a ∧ S q ω = a := by
    filter_upwards [stab.ae_odds_rise hm hp, stab.ae_odds_rise hm hq] with ω up uq
    constructor
    · intro h
      rw [h] at up uq
      constructor <;> by_contra ne
      · have lt := cancel (up (Ne.symm ne))
        have le := (div_le_iff₀ pa).mp (le_max_left (p (S p ω) / p a) (q (S p ω) / q a))
        rw [one] at lt
        linarith
      · have lt := cancel (uq (Ne.symm ne))
        have le := (div_le_iff₀ qa).mp (le_max_right (p (S q ω) / p a) (q (S q ω) / q a))
        rw [one] at lt
        linarith
    · rintro ⟨hp', hq'⟩
      by_contra ne
      rw [hp'] at up
      rw [hq'] at uq
      have lp := cancel (up ne)
      have lq := cancel (uq ne)
      rw [one, mul_one] at lp lq
      rcases max_choice (p (S (stayLaw p q a) ω) / p a) (q (S (stayLaw p q a) ω) / q a) with e | e
      · rw [e, mul_div_cancel₀ _ pa.ne'] at lp
        exact lt_irrefl _ lp
      · rw [e, mul_div_cancel₀ _ qa.ne'] at lq
        exact lt_irrefl _ lq
  refine ⟨iff, ?_⟩
  rw [← stayLaw_self pa qa, ← cal _ hm a]
  exact measureReal_congr (iff.mono fun ω h => h.symm)

theorem fewLawsForceStaying : FewLawsForceStaying.{u} := by
  classical
  intro n p q hp hq pp pq
  obtain ⟨i, hi⟩ := Finite.exists_min fun a => q a / p a
  obtain ⟨j, hji, hj⟩ := {a | a ≠ i}.exists_max_image (fun a => q a / p a) (Set.toFinite _)
    (exists_ne i)
  have least (b) : q i * p b ≤ q b * p i := (div_le_div_iff₀ (pp i) (pp b)).mp (hi b)
  have most (b) : q b * p j ≤ q j * p b := by
    refine (div_le_div_iff₀ (pp b) (pp j)).mp ?_
    by_cases hb : b = i
    · exact hb ▸ hi j
    · exact hj b hb
  refine ⟨((Finset.univ.erase i).erase j).image (stayLaw p q), ?_, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  · intro r hr
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨isProbVec_stayLaw hp (pp a), fun b => div_pos
      (lt_max_of_lt_left (div_pos (pp b) (pp a))) (stay_sum_pos hp (pp a))⟩
  · intro Ω _ μ _ S cal stab a
    let L : Set (Fin (n + 3) → ℝ) := ↑(((Finset.univ.erase i).erase j).image (stayLaw p q))
    have inp : p ∈ {p, q} ∪ L := Set.mem_union_left L (Set.mem_insert p {q})
    have inq : q ∈ {p, q} ∪ L := Set.mem_union_left L (Set.mem_insert_of_mem p rfl)
    refine (stayingIsForced inp inq hp hq (pp a) (pq a) ?_ cal stab).2
    by_cases hai : a = i
    · rw [hai, stayLaw_eq_right hq (pp i) (pq i) least]
      exact inq
    by_cases haj : a = j
    · rw [haj, stayLaw_eq_left hp (pp j) (pq j) most]
      exact inp
    · exact Set.mem_union_right _
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (by simp [hai, haj])))

end WhichStep.Replay
