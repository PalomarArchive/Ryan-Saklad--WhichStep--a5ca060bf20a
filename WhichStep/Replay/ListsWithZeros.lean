module

public import WhichStep.Replay.ShortListsStatement
public import WhichStep.Replay.TiesWithZeros

/-! # Finite lists of laws with zeros

This file proves `PairIsForcedIffLowersOne` and `NoFiniteListIsEnough`. They extend
`PairIsForcedIff` to lists in which laws may give some tokens probability zero.

If a law with all mass on one token takes part, its answer is known, and the pair is forced. If the
list contains a law from which `p` and `q` arise by lowering one token each, the pair is forced as
for positive laws. In all other cases order the tokens by the share `q a / (p a + q a)`. Either
all tokens but the first and the last have the same share, and the list lacks the law in the
middle, or there is a gap with two tokens on each side. In both cases `TiesWithZeros` gives two
samplers with different joint laws.

In `NoFiniteListIsEnough` the condition that no law puts all its mass on one token cannot be dropped
(`Examples/PointMassPairing`).
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Probability (IsProbVec)
open Basic.Sampling (IsCalibratedOn MeasurableFibres)

universe u

variable {n : ℕ} {F : Set (Fin (n + 3) → ℝ)} {p q m : Fin (n + 3) → ℝ} {i j : Fin (n + 3)}

/-! ### Enough -/

/-- A list that contains a law in the middle of `p` and `q` forces their pairing. -/
theorem pairIsForced_of_middle (hp : p ∈ F) (hm : m ∈ F) (hq : q ∈ F) (ne : i ≠ j)
    (gain : ∀ a, a ≠ i → ∀ b, m a * p b ≤ m b * p a)
    (lose : ∀ a, a ≠ j → ∀ b, m a * q b ≤ m b * q a) : PairIsForced.{u} F p q := by
  intro Ω Ω' _ _ μ μ' _ _ S S' fib fib' cal cal' stab stab' x y
  exact (measureReal_eq_measureReal_iff).mp <|
    (pair_law_of_middle fib cal stab hp hm hq ne gain lose x y).trans
      (pair_law_of_middle fib' cal' stab' hp hm hq ne gain lose x y).symm

/-- The factor in `LowersOne` is positive for a law, and it bounds the ratio at all tokens. -/
theorem lowersOne_factor_pos (vm : IsProbVec m) (vp : IsProbVec p) {ρ : ℝ}
    (rest : ∀ a, a ≠ i → p a = ρ * m a) (low : p i ≤ ρ * m i) :
    0 < ρ ∧ ∀ a, p a ≤ ρ * m a := by
  have le (a) : p a ≤ ρ * m a := by
    by_cases ha : a = i
    · exact ha ▸ low
    · exact (rest a ha).le
  refine ⟨?_, le⟩
  have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => le a
  rw [vp.2, ← Finset.mul_sum, vm.2, mul_one] at this
  linarith

/-- If `p` and `q` arise from a law of the list by lowering at most one token each, their pairing is
forced. -/
theorem pairIsForced_of_lowersOne (hp : p ∈ F) (hm : m ∈ F) (hq : q ∈ F) (vp : IsProbVec p)
    (vm : IsProbVec m) (vq : IsProbVec q) (left : LowersOne m p) (right : LowersOne m q) :
    PairIsForced.{u} F p q := by
  obtain ⟨i, ρ, pi, pi'⟩ := left
  obtain ⟨j, σ, qj, qj'⟩ := right
  obtain ⟨ρ0, pm⟩ := lowersOne_factor_pos vm vp pi pi'
  obtain ⟨σ0, qm⟩ := lowersOne_factor_pos vm vq qj qj'
  by_cases ij : i = j
  · subst ij
    obtain ⟨k, hk⟩ := exists_ne i
    rcases le_total (σ * p i) (ρ * q i) with le | le
    · refine pairIsForced_of_middle hp hq hq hk.symm (fun a ha b => ?_)
        fun a _ b => (mul_comm _ _).le
      rw [qj a ha, pi a ha]
      by_cases hb : b = i
      · subst hb
        have := mul_le_mul_of_nonneg_left le (vm.1 a)
        linarith
      · rw [qj b hb, pi b hb]
        exact (by ring : _ = _).le
    · refine pairIsForced_of_middle hp hp hq hk (fun a _ b => (mul_comm _ _).le) fun a ha b => ?_
      rw [qj a ha, pi a ha]
      by_cases hb : b = i
      · subst hb
        have := mul_le_mul_of_nonneg_left le (vm.1 a)
        linarith
      · rw [qj b hb, pi b hb]
        exact (by ring : _ = _).le
  · refine pairIsForced_of_middle hp hm hq ij (fun a ha b => ?_) fun a ha b => ?_
    · rw [pi a ha]
      have := mul_le_mul_of_nonneg_left (pm b) (vm.1 a)
      linarith
    · rw [qj a ha]
      have := mul_le_mul_of_nonneg_left (qm b) (vm.1 a)
      linarith

/-- If `p` puts all mass on the token `c`, the pair law is that of a sure and a random token. -/
private theorem pair_law_of_point {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)}
    (fib : ∀ r, MeasurableFibres (S r)) (cal : IsCalibratedOn F μ S) (hp : p ∈ F) (hq : q ∈ F)
    {c : Fin (n + 3)} (one : p c = 1) (x y : Fin (n + 3)) :
    μ.real {ω | S p ω = x ∧ S q ω = y} = if x = c then q y else 0 := by
  have sure : ∀ᵐ ω ∂μ, S p ω = c := by
    refine (mem_ae_iff_prob_eq_one (fib p c)).mpr ?_
    exact (ENNReal.toReal_eq_one_iff _).mp ((cal p hp c).trans one)
  split_ifs with h
  · subst h
    rw [← cal q hq y]
    exact measureReal_congr (sure.mono fun ω hω => and_iff_right hω)
  · refine (measureReal_congr (t := ∅) (sure.mono fun ω hω => ?_)).trans (by simp)
    exact ⟨fun both => h (both.1.symm.trans hω), fun no => no.elim⟩

/-- A list forces the pairing of a law with all mass on one token and any other law. -/
theorem pairIsForced_of_point (hp : p ∈ F) (hq : q ∈ F) {c : Fin (n + 3)} (one : p c = 1) :
    PairIsForced.{u} F p q := by
  intro Ω Ω' _ _ μ μ' _ _ S S' fib fib' cal cal' _ _ x y
  exact (measureReal_eq_measureReal_iff).mp <|
    (pair_law_of_point fib cal hp hq one x y).trans (pair_law_of_point fib' cal' hp hq one x y).symm

/-- Forced pairings are symmetric in the two laws. -/
theorem PairIsForced.symm (forced : PairIsForced.{u} F p q) : PairIsForced.{u} F q p := by
  intro Ω Ω' _ _ μ μ' _ _ S S' fib fib' cal cal' stab stab' x y
  simpa only [and_comm] using forced fib fib' cal cal' stab stab' y x

/-! ### The theorem -/

/-- A law that does not put all mass on one token has positive mass at a token other than `i`. -/
theorem exists_other_of_not_point (vp : IsProbVec p) (np : ∀ a, p a ≠ 1) (i : Fin (n + 3)) :
    ∃ a, a ≠ i ∧ 0 < p a := by
  by_contra! none
  refine np i ((Finset.sum_eq_single i (fun a _ ha => ?_) (by simp)).symm.trans vp.2)
  exact le_antisymm (none a ha) (vp.1 a)

private theorem undo {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (x : ℝ) : x = t / r * (r * x / t) := by
  field_simp

theorem pairIsForcedIffLowersOne : PairIsForcedIffLowersOne.{u} := by
  intro n F fin laws p hp q hq
  have vp := laws p hp
  have vq := laws q hq
  constructor
  swap
  · rintro (⟨a, one⟩ | ⟨a, one⟩ | ⟨m, hm, left, right⟩)
    · exact pairIsForced_of_point hp hq one
    · exact PairIsForced.symm (pairIsForced_of_point hq hp one)
    · exact pairIsForced_of_lowersOne hp hm hq vp (laws m hm) vq left right
  intro forced
  by_contra! none
  obtain ⟨np, nq, nm⟩ := none
  -- the tokens with positive mass, ordered by the share of `q`
  let T : Set (Fin (n + 3)) := {a | 0 < p a + q a}
  let t : Fin (n + 3) → ℝ := fun a => q a / (p a + q a)
  have inP {a} (h : 0 < p a) : a ∈ T := add_pos_of_pos_of_nonneg h (vq.1 a)
  have inQ {a} (h : 0 < q a) : a ∈ T := add_pos_of_nonneg_of_pos (vp.1 a) h
  have off {a} (h : a ∉ T) : p a = 0 ∧ q a = 0 := by
    have h' : p a + q a ≤ 0 := not_lt.mp h
    have h₁ := vp.1 a
    have h₂ := vq.1 a
    exact ⟨by linarith, by linarith⟩
  have le_iff {a b} (ha : a ∈ T) (hb : b ∈ T) : t a ≤ t b ↔ q a * p b ≤ q b * p a := by
    rw [div_le_div_iff₀ ha hb]
    constructor <;> intro h <;> linarith
  obtain ⟨a₀, -, pa₀⟩ := exists_other_of_not_point vp np 0
  obtain ⟨i, hi, most⟩ := T.exists_max_image t T.toFinite ⟨a₀, inP pa₀⟩
  obtain ⟨a₁, ha₁, pa₁⟩ := exists_other_of_not_point vp np i
  obtain ⟨j, ⟨hj, hji : j ≠ i⟩, least⟩ := (T \ {i}).exists_min_image t (toFinite _)
    ⟨a₁, inP pa₁, ha₁⟩
  -- two tokens on each side of a gap leave a choice
  have gap {k l} (hk : k ∈ T) (hl : l ∈ T) (kj : k ≠ j) (li : l ≠ i) (low : t j ≤ t k)
      (lt : t k < t l) (high : t l ≤ t i) : False := by
    obtain ⟨s, ks, sl⟩ := exists_between lt
    have s0 : 0 < s := (div_nonneg (vq.1 k) (le_of_lt hk)).trans_lt ks
    have s1 : 0 < 1 - s := by
      have : t l ≤ 1 := (div_le_one hl).mpr (by linarith [vp.1 l])
      linarith
    have below {a} (ha : a ∈ T) (h : t a ≤ t k) : q a < s / (1 - s) * p a := by
      have := (div_lt_iff₀ ha).mp (h.trans_lt ks)
      rw [div_mul_eq_mul_div, lt_div_iff₀ s1]
      linarith
    have above {a} (ha : a ∈ T) (h : t l ≤ t a) : s / (1 - s) * p a < q a := by
      have := (lt_div_iff₀ ha).mp (sl.trans_le h)
      rw [div_mul_eq_mul_div, div_lt_iff₀ s1]
      linarith
    exact not_forced_of_two_and_two fin laws hp hq kj li (div_pos s0 s1) (below hj low)
      (below hk le_rfl) (above hl le_rfl) (above hi high) forced
  by_cases third : ∃ k ∈ T, k ≠ i ∧ k ≠ j
  · obtain ⟨k, hk, ki, kj⟩ := third
    by_cases flat : ∀ a ∈ T, a ≠ i → a ≠ j → t a = t k
    · have kp : 0 < p k := by
        by_contra! le
        have zero := le_antisymm le (vp.1 k)
        have kq : 0 < q k := by
          have : 0 < p k + q k := hk
          linarith
        have none {a} (ha : a ∈ T) (h : t k ≤ t a) : p a ≤ 0 := by
          have := (le_iff hk ha).mp h
          rw [zero, mul_zero] at this
          exact nonpos_of_mul_nonpos_right this kq
        obtain ⟨a, haj, pa⟩ := exists_other_of_not_point vp np j
        by_cases hai : a = i
        · exact (none (inP pa) (hai ▸ most k hk)).not_gt pa
        · exact (none (inP pa) (flat a (inP pa) hai haj).ge).not_gt pa
      have kq : 0 < q k := by
        by_contra! le
        have zero := le_antisymm le (vq.1 k)
        have none {a} (ha : a ∈ T) (h : t a ≤ t k) : q a ≤ 0 := by
          have := (le_iff ha hk).mp h
          rw [zero, zero_mul] at this
          exact nonpos_of_mul_nonpos_left this kp
        obtain ⟨a, hai, qa⟩ := exists_other_of_not_point vq nq i
        by_cases haj : a = j
        · exact (none (inQ qa) (haj ▸ least k ⟨hk, ki⟩)).not_gt qa
        · exact (none (inQ qa) (flat a (inQ qa) hai haj).le).not_gt qa
      have ρ0 : 0 < q k / p k := div_pos kq kp
      have rest (a) (hai : a ≠ i) (haj : a ≠ j) : q a = q k / p k * p a := by
        by_cases ha : a ∈ T
        · have eq := flat a ha hai haj
          rw [div_mul_eq_mul_div, eq_div_iff kp.ne']
          exact le_antisymm ((le_iff ha hk).mp eq.le) ((le_iff hk ha).mp eq.ge)
        · rw [(off ha).1, (off ha).2, mul_zero]
      have gain : q k / p k * p i ≤ q i := by
        rw [div_mul_eq_mul_div, div_le_iff₀ kp]
        exact (le_iff hk hi).mp (most k hk)
      have lose : q j ≤ q k / p k * p j := by
        rw [div_mul_eq_mul_div, le_div_iff₀ kp]
        exact (le_iff hj hk).mp (least k ⟨hk, ki⟩)
      obtain ⟨left, right⟩ := max_of_middle rest gain lose
      have total : 0 < ∑ b, max (q k / p k * p b) (q b) :=
        Finset.sum_pos' (fun b _ => le_max_of_le_right (vq.1 b))
          ⟨k, Finset.mem_univ k, lt_max_of_lt_right kq⟩
      refine nm _ (middle_mem_of_isProbVec fin laws hp hq forced hji.symm ρ0 rest gain lose ki kj
        kp) ⟨i, (∑ b, max (q k / p k * p b) (q b)) / (q k / p k), fun a ha => ?_, ?_⟩
        ⟨j, ∑ b, max (q k / p k * p b) (q b), fun a ha => ?_, ?_⟩
      · dsimp only
        rw [left a ha]
        exact undo total ρ0 (p a)
      · dsimp only
        rw [div_mul_div_comm, mul_comm (∑ b, _) (max _ _), mul_div_mul_right _ _ total.ne',
          le_div_iff₀ ρ0, mul_comm]
        exact le_max_left _ _
      · dsimp only
        rw [right a ha, mul_div_cancel₀ _ total.ne']
      · dsimp only
        rw [mul_div_cancel₀ _ total.ne']
        exact le_max_right _ _
    · push Not at flat
      obtain ⟨l, hl, li, lj, ne⟩ := flat
      rcases ne.lt_or_gt with lt | lt
      · exact gap hl hk lj ki (least l ⟨hl, li⟩) lt (most k hk)
      · exact gap hk hl kj li (least k ⟨hk, ki⟩) lt (most l hl)
  · -- with two tokens one of the two laws is the middle
    push Not at third
    have pair {a} (ha : a ∈ T) (hai : a ≠ i) : a = j := third a ha hai
    obtain ⟨a, haj, qa⟩ := exists_other_of_not_point vq nq i
    have qj : 0 < q j := pair (inQ qa) haj ▸ qa
    refine nm q hq ⟨i, p j / q j, fun a ha => ?_, ?_⟩ ⟨i, 1, fun a _ => (one_mul _).symm,
      (one_mul _).ge⟩
    · by_cases haT : a ∈ T
      · rw [pair haT ha, div_mul_cancel₀ _ qj.ne']
      · rw [(off haT).1, (off haT).2, mul_zero]
    · rw [div_mul_eq_mul_div, le_div_iff₀ qj]
      have := (le_iff hj hi).mp (most j hj)
      linarith

theorem noFiniteListIsEnough : NoFiniteListIsEnough.{u} := by
  intro n p q np nq none F fin laws hp hq forced
  rcases (pairIsForcedIffLowersOne fin laws p hp q hq).mp forced with
    ⟨a, one⟩ | ⟨a, one⟩ | ⟨m, hm, left, right⟩
  · exact np a one
  · exact nq a one
  · exact none ⟨m, laws m hm, left, right⟩

end WhichStep.Replay
