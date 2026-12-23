module

public import WhichStep.Replay.PairingOnLaws

/-! # Ties between laws with zeros

`PairingOnLaws` shows for positive laws how a small change of the clocks' law changes the joint law
of two answers. The other laws of a finite list do not see the change. This file does the same for
laws that may give some tokens probability zero.

Let `T` be the set of tokens with positive probability under `p` or under `q`. Look at clocks near
a point where the tokens of `T` tie as they do for a law on `T`. The clocks of all other tokens run
so fast there that a law with mass outside `T` never draws a token of `T` (`exists_base`). So such a
law does not see a change in the order of the tokens of `T`.

There are two cases. In the first, `p` and `q` differ by a factor at all tokens but two, and the
list lacks the law in the middle (`middle_mem_of_isProbVec`). In the second, two tokens gain and two
tokens lose (`not_forced_of_two_and_two`).
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open scoped Topology
open Basic.Probability (IsFullSupport IsProbVec)
open Basic.Sampling (draw draw_respects winner winner_iff_gumbel)

universe u

variable {n : ℕ} {F : Set (Fin (n + 3) → ℝ)} {p q m : Fin (n + 3) → ℝ} {i j : Fin (n + 3)}

/-! ### Clocks near a tie -/

/-- A token with the largest ratio `r a / m a` has positive probability under `r`. -/
theorem pos_of_mem_top (hm : IsFullSupport m) {r : Fin (n + 3) → ℝ} (hr : IsProbVec r)
    {a : Fin (n + 3)} (ha : a ∈ top m r) : 0 < r a := by
  by_contra! le
  have zero (b) : r b = 0 := by
    have h := ha b
    rw [le_antisymm le (hr.1 a), zero_mul] at h
    exact le_antisymm (nonpos_of_mul_nonpos_left h (hm a)) (hr.1 b)
  have := hr.2
  simp [zero] at this

/-- Two tokens with the largest ratio have the same ratio. -/
theorem eq_of_mem_top {r : Fin (n + 3) → ℝ} {a b : Fin (n + 3)} (ha : a ∈ top m r)
    (hb : b ∈ top m r) : r a * m b = r b * m a :=
  le_antisymm (hb a) (ha b)

/-- **Clocks near a tie, with zeros.** Let `m` be positive, and let the tokens have ranks. For every
finite list of laws there are positive clocks at which the winner in the race of each law `r` is the
token of lowest rank among those with the largest ratio `r a / m a`. -/
theorem exists_clocks_of_isProbVec (fin : F.Finite) (laws : ∀ r ∈ F, IsProbVec r)
    (hm : IsFullSupport m) (rank : Fin (n + 3) → ℝ) :
    ∃ x, IsFullSupport x ∧ ∀ r ∈ F, ∀ a, IsFirst rank (top m r) a → x ∈ winner r a := by
  have near : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∀ a, 0 < m a * (1 + δ * rank a)) ∧ ∀ r ∈ F, ∀ a b,
      r b * m a < r a * m b →
        r b * (m a * (1 + δ * rank a)) < r a * (m b * (1 + δ * rank b)) := by
    refine .and (Filter.eventually_all.mpr fun a => ?_) (fin.eventually_all.mpr fun r _ =>
      Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b => ?_)
    · refine nhdsWithin_le_nhds (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_)
      simpa using hm a
    · by_cases h : r b * m a < r a * m b
      · refine nhdsWithin_le_nhds ((ContinuousAt.eventually_lt
          (f := fun δ : ℝ => r b * (m a * (1 + δ * rank a)))
          (g := fun δ => r a * (m b * (1 + δ * rank b)))
          (by fun_prop) (by fun_prop) (by simpa using h)).mono fun δ hδ _ => hδ)
      · exact .of_forall fun δ h' => absurd h' h
  obtain ⟨δ, ⟨hx, lt⟩, hδ⟩ := (near.and self_mem_nhdsWithin).exists
  refine ⟨fun a => m a * (1 + δ * rank a), hx, fun r hr a ⟨topa, first⟩ =>
    ⟨pos_of_mem_top hm (laws r hr) topa, hx a, fun b hb => ?_⟩⟩
  by_cases h : r b * m a < r a * m b
  · exact lt r hr a b h
  · have eq : r b * m a = r a * m b := le_antisymm (topa b) (not_lt.mp h)
    have topb : b ∈ top m r := fun c => by
      refine le_of_mul_le_mul_right ?_ (hm a)
      have := mul_le_mul_of_nonneg_right (topa c) (hm b).le
      linear_combination this - m c * eq
    have less : δ * rank a < δ * rank b := mul_lt_mul_of_pos_left (first b topb hb) hδ
    have := mul_lt_mul_of_pos_left less
      (mul_pos (pos_of_mem_top hm (laws r hr) topa) (hm b))
    linear_combination this + (1 + δ * rank a) * eq

variable {h : Fin (n + 3) → ℝ}

open scoped Classical in
/-- **Signs cancel, with zeros.** Let the pairing of `p` and `q` be forced on the finite list `F`,
and let the tokens have the ranks `h`. A set `B` of tokens from `W` has the weight
`(-1) ^ B.card`, and it changes the sign of the ranks of its tokens. Suppose that for each law of
`F` the sign of some token of `W` does not matter for the token of lowest rank among those that
share the first place at the clocks `m`. Then the sets `B` with which `p` draws `a` and `q` draws
`b` have total weight zero. -/
theorem sum_signs_eq_zero_of_isProbVec (fin : F.Finite) (laws : ∀ r ∈ F, IsProbVec r) (hp : p ∈ F)
    (hq : q ∈ F) (forced : PairIsForced.{u} F p q) (hm : IsFullSupport m) (h0 : ∀ a, 0 ≤ h a)
    (inj : Function.Injective h) {W : Finset (Fin (n + 3))}
    (free : ∀ r ∈ F, ∃ c ∈ W, c ∈ top m r → ∀ b ∈ top m r, h c ≤ h b) (a b : Fin (n + 3)) :
    ∑ B ∈ W.powerset with
      IsFirst (signed h B) (top m p) a ∧ IsFirst (signed h B) (top m q) b, (-1 : ℝ) ^ B.card
        = 0 := by
  choose x hx win using fun B => exists_clocks_of_isProbVec fin laws hm (signed h B)
  have draws (B) {r} (hr : r ∈ F) (a) :
      draw r (x B) = a ↔ IsFirst (signed h B) (top m r) a := by
    have respects {a} (ha : IsFirst (signed h B) (top m r) a) : draw r (x B) = a :=
      draw_respects r _ _ ((winner_iff_gumbel r (laws r hr).1 _ _ (hx B)).mp (win B r hr a ha))
    obtain ⟨c, hc⟩ := exists_isFirst (signed_injective h0 inj B) (top_nonempty hm r)
    exact ⟨fun e => (respects hc).symm.trans e ▸ hc, respects⟩
  have key := sum_draw_eq_zero fin laws hp hq forced W.powerset hx
    (fun B r hr => win B r hr _ ((draws B hr _).mp rfl)) (fun B => (-1) ^ B.card) ?_ a b
  · simpa only [draws _ hp, draws _ hq] using key
  · intro r hr a
    obtain ⟨c, hcW, low⟩ := free r hr
    simp only [draws _ hr]
    rw [Finset.sum_filter, ← Finset.insert_erase hcW,
      Finset.sum_powerset_insert (Finset.notMem_erase c W), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun B hB => ?_
    have hc : c ∉ B := fun h => Finset.notMem_erase c W (Finset.mem_powerset.mp hB h)
    simp only [isFirst_insert h0 inj hc low, Finset.card_insert_of_notMem hc, pow_succ]
    split_ifs <;> ring

/-- Weights `w` that are positive exactly on a set of tokens extend to positive clocks with this
property. A law of the finite list that has mass outside the set never has a token of the set in
the first place. -/
theorem exists_base (fin : F.Finite) {w : Fin (n + 3) → ℝ} (hw : ∀ a, 0 ≤ w a) :
    ∃ m, IsFullSupport m ∧ (∀ a, 0 < w a → m a = w a) ∧
      ∀ r ∈ F, ∀ b, w b = 0 → 0 < r b → ∀ a, 0 < w a → a ∉ top m r := by
  have near : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ r ∈ F, ∀ a b, 0 < r b → 0 < w a → r a * δ < r b * w a := by
    refine fin.eventually_all.mpr fun r _ => Filter.eventually_all.mpr fun a =>
      Filter.eventually_all.mpr fun b => ?_
    by_cases h : 0 < r b ∧ 0 < w a
    · refine nhdsWithin_le_nhds ((ContinuousAt.eventually_lt (f := fun δ : ℝ => r a * δ)
        (g := fun _ => r b * w a) (by fun_prop) (by fun_prop) ?_).mono fun δ hδ _ _ => hδ)
      simpa using mul_pos h.1 h.2
    · exact .of_forall fun δ h₁ h₂ => absurd ⟨h₁, h₂⟩ h
  obtain ⟨δ, small, hδ⟩ := (near.and self_mem_nhdsWithin).exists
  refine ⟨fun a => if w a = 0 then δ else w a, fun a => ?_, fun a ha => ite_eq_right ha.ne',
    fun r hr b hb rb a ha first => ?_⟩
  · dsimp only
    split_ifs with h
    · exact hδ
    · exact (hw a).lt_of_ne' h
  · have := first b
    simp only [hb, ha.ne', ite_true, ite_false] at this
    exact (small r hr a b rb ha).not_ge this

/-! ### The first place under two laws -/

/-- Let `m a` be the larger of `ρ * p a` and `q a` at all tokens where one of these is positive, and
let `q b ≤ ρ * p b` for some token `b` with `p b > 0`. Then the tokens that share the first place
under `p` at the clocks `m` are those with `p a > 0` and `q a ≤ ρ * p a`. -/
theorem mem_top_max_left (hp : IsProbVec p) (hm : IsFullSupport m) {ρ : ℝ} (hρ : 0 < ρ)
    (large : ∀ a, 0 < max (ρ * p a) (q a) → m a = max (ρ * p a) (q a)) {b : Fin (n + 3)}
    (pb : 0 < p b) (hb : q b ≤ ρ * p b) (a : Fin (n + 3)) :
    a ∈ top m p ↔ 0 < p a ∧ q a ≤ ρ * p a := by
  have at_ {c} (pc : 0 < p c) : m c = max (ρ * p c) (q c) :=
    large c (lt_max_of_lt_left (mul_pos hρ pc))
  constructor
  · intro ha
    have pa := pos_of_mem_top hm hp ha
    have le := ha b
    rw [at_ pa, at_ pb, max_eq_left hb] at le
    refine ⟨pa, le_of_mul_le_mul_left ?_ pb⟩
    have := mul_le_mul_of_nonneg_left (le_max_right (ρ * p a) (q a)) pb.le
    linarith
  · rintro ⟨pa, le⟩ c
    rw [at_ pa, max_eq_left le]
    rcases (hp.1 c).eq_or_lt with zero | pc
    · rw [← zero, zero_mul]
      exact mul_nonneg pa.le (hm c).le
    · rw [at_ pc]
      have := mul_le_mul_of_nonneg_left (le_max_left (ρ * p c) (q c)) pa.le
      linarith

/-- The same for `q`, with the tokens that have `q a > 0` and `ρ * p a ≤ q a`. -/
theorem mem_top_max_right (hq : IsProbVec q) (hm : IsFullSupport m) {ρ : ℝ}
    (large : ∀ a, 0 < max (ρ * p a) (q a) → m a = max (ρ * p a) (q a)) {b : Fin (n + 3)}
    (qb : 0 < q b) (hb : ρ * p b ≤ q b) (a : Fin (n + 3)) :
    a ∈ top m q ↔ 0 < q a ∧ ρ * p a ≤ q a := by
  have at_ {c} (qc : 0 < q c) : m c = max (ρ * p c) (q c) := large c (lt_max_of_lt_right qc)
  constructor
  · intro ha
    have qa := pos_of_mem_top hm hq ha
    have le := ha b
    rw [at_ qa, at_ qb, max_eq_right hb] at le
    refine ⟨qa, le_of_mul_le_mul_left ?_ qb⟩
    have := mul_le_mul_of_nonneg_left (le_max_left (ρ * p a) (q a)) qb.le
    linarith
  · rintro ⟨qa, le⟩ c
    rw [at_ qa, max_eq_right le]
    rcases (hq.1 c).eq_or_lt with zero | qc
    · rw [← zero, zero_mul]
      exact mul_nonneg qa.le (hm c).le
    · rw [at_ qc]
      have := mul_le_mul_of_nonneg_left (le_max_right (ρ * p c) (q c)) qa.le
      linarith

/-! ### Two ways to leave a choice -/

/-- **Without the middle law there is a choice.** Let `q` be `ρ * p` at all tokens but `i` and `j`,
at least `ρ * p` at `i` and at most `ρ * p` at `j`, and let a third token have positive
probability. If the pairing of `p` and `q` is forced on the finite list `F`, then `F` contains the
law proportional to `max (ρ * p) q`. -/
theorem middle_mem_of_isProbVec (fin : F.Finite) (laws : ∀ r ∈ F, IsProbVec r) (hp : p ∈ F)
    (hq : q ∈ F) (forced : PairIsForced.{u} F p q) (ne : i ≠ j) {ρ : ℝ} (hρ : 0 < ρ)
    (rest : ∀ a, a ≠ i → a ≠ j → q a = ρ * p a) (gain : ρ * p i ≤ q i) (lose : q j ≤ ρ * p j)
    {k : Fin (n + 3)} (hki : k ≠ i) (hkj : k ≠ j) (pk : 0 < p k) :
    (fun a => max (ρ * p a) (q a) / ∑ b, max (ρ * p b) (q b)) ∈ F := by
  by_contra out
  have vp := laws p hp
  have vq := laws q hq
  let w : Fin (n + 3) → ℝ := fun a => max (ρ * p a) (q a)
  have hw (a) : 0 ≤ w a := le_max_of_le_right (vq.1 a)
  have wk : 0 < w k := lt_max_of_lt_left (mul_pos hρ pk)
  have qk : 0 < q k := (rest k hki hkj).symm ▸ mul_pos hρ pk
  have wp {a} (h : w a = 0) : p a = 0 := by
    have := le_max_left (ρ * p a) (q a)
    exact le_antisymm (nonpos_of_mul_nonpos_right (this.trans_eq h) hρ) (vp.1 a)
  have wq {a} (h : w a = 0) : q a = 0 := le_antisymm ((le_max_right _ _).trans_eq h) (vq.1 a)
  obtain ⟨m, hm, hmw, fast⟩ := exists_base fin hw
  have proper : ∀ r ∈ F, ∃ c, 0 < w c ∧ c ∉ top m r := by
    intro r hr
    by_contra! all
    have off {b} (hb : w b = 0) : r b = 0 := by
      by_contra rb
      exact fast r hr b hb (((laws r hr).1 b).lt_of_ne' rb) k wk (all k wk)
    refine out ?_
    have eq : (fun a => w a / ∑ b, w b) = r := by
      have total : 0 < ∑ b, w b := Finset.sum_pos' (fun b _ => hw b) ⟨k, Finset.mem_univ k, wk⟩
      funext a
      rw [div_eq_iff total.ne', Finset.mul_sum]
      have each (b) : r a * w b = r b * w a := by
        rcases (hw a).eq_or_lt with za | wa
        · rw [off za.symm, ← za, zero_mul, mul_zero]
        rcases (hw b).eq_or_lt with zb | wb
        · rw [off zb.symm, ← zb, zero_mul, mul_zero]
        rw [← hmw a wa, ← hmw b wb]
        exact eq_of_mem_top (all a wa) (all b wb)
      rw [Finset.sum_congr rfl fun b _ => each b, ← Finset.sum_mul, (laws r hr).2, one_mul]
    exact eq ▸ hr
  obtain ⟨left, right⟩ := max_of_middle rest gain lose
  have kk := rest k hki hkj
  have topp (a) (wa : 0 < w a) : a ∈ top m p ↔ a ≠ i := by
    have up (a) (wa : 0 < w a) (ha : a ≠ i) : a ∈ top m p := by
      refine (mem_top_max_left vp hm hρ hmw pk kk.le a).mpr ⟨?_, max_eq_left_iff.mp (left a ha)⟩
      have : 0 < ρ * p a := (left a ha) ▸ wa
      exact pos_of_mul_pos_right this hρ.le
    refine ⟨fun ha eq => ?_, up a wa⟩
    obtain ⟨c, wc, hc⟩ := proper p hp
    exact hc (if hci : c = i then hci ▸ eq ▸ ha else up c wc hci)
  have topq (a) (wa : 0 < w a) : a ∈ top m q ↔ a ≠ j := by
    have up (a) (wa : 0 < w a) (ha : a ≠ j) : a ∈ top m q :=
      (mem_top_max_right vq hm hmw qk kk.ge a).mpr
        ⟨(right a ha) ▸ wa, max_eq_right_iff.mp (right a ha)⟩
    refine ⟨fun ha eq => ?_, up a wa⟩
    obtain ⟨c, wc, hc⟩ := proper q hq
    exact hc (if hcj : c = j then hcj ▸ eq ▸ ha else up c wc hcj)
  have pin {a} (ha : a ∈ top m p) : 0 < w a :=
    lt_max_of_lt_left (mul_pos hρ (pos_of_mem_top hm vp ha))
  have qin {a} (ha : a ∈ top m q) : 0 < w a := lt_max_of_lt_right (pos_of_mem_top hm vq ha)
  have wi : 0 < w i := by
    obtain ⟨c, wc, hc⟩ := proper p hp
    by_cases hci : c = i
    · exact hci ▸ wc
    · exact absurd ((topp c wc).mpr hci) hc
  have wj : 0 < w j := by
    obtain ⟨c, wc, hc⟩ := proper q hq
    by_cases hcj : c = j
    · exact hcj ▸ wc
    · exact absurd ((topq c wc).mpr hcj) hc
  classical
  let W : Finset (Fin (n + 3)) := {a | 0 < w a ∧ a ≠ i}
  have memW {a} : a ∈ W ↔ 0 < w a ∧ a ≠ i := by simp [W]
  have zero := sum_signs_eq_zero_of_isProbVec fin laws hp hq forced hm (number_nonneg i k)
    (number_injective i k) (W := W) (fun r hr => ?_) j i
  · have one : W.powerset.filter (fun B =>
        IsFirst (signed (number i k) B) (top m p) j ∧ IsFirst (signed (number i k) B) (top m q) i)
        = {{j}} := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      constructor
      · rintro ⟨sub, ⟨-, first⟩, -, first'⟩
        have hi : i ∉ B := fun h => (memW.mp (sub h)).2 rfl
        have only (b) (hb : b ≠ j) : b ∉ B := fun h => by
          obtain ⟨wb, hbi⟩ := memW.mp (sub h)
          have lt := first' b ((topq b wb).mpr hb) hbi
          simp only [signed, hi, h, ite_true, ite_false, number_fst] at lt
          linarith [number_nonneg i k b]
        have hj : j ∈ B := by
          by_contra h
          have lt := first k ((topp k wk).mpr hki) hkj
          simp only [signed, h, only k hkj, ite_false, number_snd hki] at lt
          linarith [two_le_number (b := k) ne.symm hkj.symm]
        ext b
        rw [Finset.mem_singleton]
        exact ⟨fun h => by_contra fun hb => only b hb h, fun h => h ▸ hj⟩
      · rintro rfl
        refine ⟨Finset.singleton_subset_iff.mpr (memW.mpr ⟨wj, ne.symm⟩),
          ⟨(topp j wj).mpr ne.symm, fun b _ hbj => ?_⟩, (topq i wi).mpr ne, fun b hb hbi => ?_⟩
        · simp only [signed, Finset.mem_singleton, hbj, ite_true, ite_false]
          linarith [two_le_number (b := k) ne.symm hkj.symm, number_nonneg i k b]
        · have hbj := (topq b (qin hb)).mp hb
          simp only [signed, Finset.mem_singleton, hbj, ne, ite_false, number_fst]
          linarith [one_le_number (b := k) hbi]
    rw [one] at zero
    simp at zero
  · obtain ⟨c, wc, hc⟩ := proper r hr
    by_cases hci : c = i
    · refine ⟨k, memW.mpr ⟨wk, hki⟩, fun _ b hb => ?_⟩
      rw [number_snd hki]
      exact one_le_number fun e => hc (hci ▸ e ▸ hb)
    · exact ⟨c, memW.mpr ⟨wc, hci⟩, fun h => absurd h hc⟩

/-- **Four tokens with a gap leave a choice.** Suppose that for some number `c > 0` the law `q` is
less than `c * p` at two tokens `j` and `k`, and more than `c * p` at two tokens `l` and `i`. Then
no finite list forces the pairing of `p` and `q`. -/
theorem not_forced_of_two_and_two (fin : F.Finite) (laws : ∀ r ∈ F, IsProbVec r) (hp : p ∈ F)
    (hq : q ∈ F) {k l : Fin (n + 3)} (hjk : k ≠ j) (hil : l ≠ i) {c : ℝ} (hc : 0 < c)
    (lj : q j < c * p j) (lk : q k < c * p k) (ml : c * p l < q l) (mi : c * p i < q i) :
    ¬PairIsForced.{u} F p q := by
  intro forced
  have vp := laws p hp
  have vq := laws q hq
  have near : {c : ℝ | 0 < c ∧ (q j < c * p j ∧ q k < c * p k) ∧ c * p l < q l ∧ c * p i < q i}
      ∈ 𝓝 c := by
    have less {a} (h : q a < c * p a) : ∀ᶠ c in 𝓝 c, q a < c * p a :=
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) h
    have more {a} (h : c * p a < q a) : ∀ᶠ c in 𝓝 c, c * p a < q a :=
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) h
    exact (lt_mem_nhds hc).and (((less lj).and (less lk)).and ((more ml).and (more mi)))
  obtain ⟨lo, hi, inside, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  obtain ⟨ρ, hρ, generic⟩ := (Ioo_infinite (inside.1.trans inside.2)).exists_notMem_finite
    (fin.image fun r => r j * q i / (r i * p j))
  obtain ⟨ρ0, ⟨lj, lk⟩, ml, mi⟩ := sub hρ
  have pos_left {a} (ha : q a < ρ * p a) : 0 < p a :=
    pos_of_mul_pos_right ((vq.1 a).trans_lt ha) ρ0.le
  have pos_right {a} (ha : ρ * p a < q a) : 0 < q a := (mul_nonneg ρ0.le (vp.1 a)).trans_lt ha
  have hw (a) : 0 ≤ max (ρ * p a) (q a) := le_max_of_le_right (vq.1 a)
  obtain ⟨m, hm, hmw, -⟩ := exists_base fin hw
  have topp (a) := mem_top_max_left vp hm ρ0 hmw (pos_left lk) lk.le a
  have topq (a) := mem_top_max_right vq hm hmw (pos_right ml) ml.le a
  have apart {a b} (ha : q a < ρ * p a) (hb : ρ * p b < q b) : a ≠ b :=
    fun e => lt_asymm ha (e ▸ hb)
  have hij := (apart lj mi).symm
  have hik := (apart lk mi).symm
  have hjl := apart lj ml
  have hkl := (apart lk ml).symm
  classical
  have zero := sum_signs_eq_zero_of_isProbVec fin laws hp hq forced hm (number_nonneg k l)
    (number_injective k l) (W := {i, j}) (fun r hr => ?_) j i
  · have one : ({i, j} : Finset (Fin (n + 3))).powerset.filter (fun B =>
        IsFirst (signed (number k l) B) (top m p) j ∧ IsFirst (signed (number k l) B) (top m q) i)
        = {{i, j}} := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton, IsFirst, topp, topq]
      constructor
      · rintro ⟨sub, ⟨-, first⟩, -, first'⟩
        have out {b} (hbi : b ≠ i) (hbj : b ≠ j) : b ∉ B := fun h => by
          simpa [hbi, hbj] using sub h
        refine sub.antisymm ?_
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        constructor
        · by_contra h
          have lt := first' l ⟨pos_right ml, ml.le⟩ hil
          simp only [signed, h, out hil hjl.symm, ite_false, number_snd hkl] at lt
          linarith [two_le_number (b := l) hik hil.symm]
        · by_contra h
          have lt := first k ⟨pos_left lk, lk.le⟩ hjk
          simp only [signed, h, out hik.symm hjk, ite_false, number_fst] at lt
          linarith [number_nonneg k l j]
      · rintro rfl
        refine ⟨subset_rfl, ⟨⟨pos_left lj, lj.le⟩, fun b hb hbj => ?_⟩, ⟨pos_right mi, mi.le⟩,
          fun b hb hbi => ?_⟩
        · have hbi : b ≠ i := fun e => mi.not_ge (e ▸ hb.2)
          simp only [signed, Finset.mem_insert, Finset.mem_singleton, hbi, hbj, or_true, or_self,
            ite_true, ite_false]
          linarith [two_le_number (b := l) hjk.symm hjl, number_nonneg k l b]
        · have hbj : b ≠ j := fun e => lj.not_ge (e ▸ hb.2)
          simp only [signed, Finset.mem_insert, Finset.mem_singleton, hbi, hbj, true_or, or_self,
            ite_true, ite_false]
          linarith [two_le_number (b := l) hik hil.symm, number_nonneg k l b]
    rw [one] at zero
    simp [Finset.card_pair hij] at zero
  · by_contra! both
    obtain ⟨hi, -⟩ := both i (by simp)
    obtain ⟨hj, -⟩ := both j (by simp)
    refine generic ⟨r, hr, ?_⟩
    have eq := eq_of_mem_top hi hj
    rw [hmw i (lt_max_of_lt_right (pos_right mi)),
      hmw j (lt_max_of_lt_left (mul_pos ρ0 (pos_left lj))), max_eq_right mi.le,
      max_eq_left lj.le] at eq
    dsimp only
    rw [div_eq_iff (mul_pos (pos_of_mem_top hm (laws r hr) hi) (pos_left lj)).ne']
    linear_combination -eq

end WhichStep.Replay
