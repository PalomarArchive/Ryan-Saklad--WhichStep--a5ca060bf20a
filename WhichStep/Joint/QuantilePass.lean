module

public import WhichStep.Joint.QuantileRows
public import WhichStep.Joint.RowRange

/-! # The smallest probability when at most two steps can vary

Give every step its lowest row (`Quantile.exists_lowRow`), with the values of the recursion
`passBound` as scores.

* `Quantile.successVector_le_passBound`: from a depth on, let at most one step vary. Then the
  lowest rows attain the largest bound of the histories in a set, for all sets at once. Behind the
  last step that can vary every bound is zero or one. So the rows of that step succeed on upper
  intervals of the uniform number, and the largest interval contains the others.
* `passSuffix`: one choice of the row laws works for all incoming sets of histories.
* `quantilePass`: the lowest rows attain the smallest probability, and
  `Quantile.integral_le_rowMean` shows that no rows do better.
* `threeSteps`: the case of three steps.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Basic.Sampling
open Replay

namespace Quantile

open Frequency

variable {V : Type} [Fintype V] {T : ℕ} {K : TokenKernel V} {s : Fin T → V} {g : List V → Bool}
  {D : Finset (Fin T)}

/-! ### Steps that cannot vary -/

section Fixed

omit [Fintype V] in
/-- The first step cannot vary, because the empty history is a recorded one. -/
theorem not_varies_first {r : Fin T} (first : r.val = 0) : ¬ Varies K s D r := by
  rintro ⟨-, h, len, other, -⟩
  apply other
  rw [List.length_eq_zero_iff.mp (len.trans first)]
  simp [before, first]

omit [Fintype V] in
/-- After every history, a step that cannot vary has only one possible answer. -/
theorem allowed_unique {r : Fin T} (out : r ∉ D) (fixed : ¬ Varies K s D r) {h : List V}
    (len : h.length = r.val) {a b : V} (ha : Allowed K s h a) (hb : Allowed K s h b) : a = b := by
  by_cases fact : h = before [] s r
  · exact (ha.2 r fact).trans (hb.2 r fact).symm
  · by_contra ne
    exact fixed ⟨out, h, len, fact, a, b, ne, ha.1, hb.1⟩

variable [Nonempty V]

/-- At a step that cannot vary the bound is the better of the bounds after the recorded token and
after the only possible answer. -/
theorem passBound_fixed (hK : IsRowStochastic K) (hs : Observed K s) {r : Fin T} (out : r ∉ D)
    (fixed : ¬ Varies K s D r) {n : ℕ} {h : List V} (len : h.length = r.val) {b : V}
    (hb : Allowed K s h b) : passBound K s g D (n + 1) h =
      max (passBound K s g D n (h ++ [s r])) (passBound K s g D n (h ++ [b])) := by
  rw [passBound_run len out]
  by_cases fact : h = before [] s r
  · subst fact
    rw [hb.2 r rfl, max_self]
    exact max_eq_left (lowerTail_le_apply (hK _) (hs r) le_rfl _)
  · congr 1
    refine lowerTail_eq_of_forall (hK h) (hs r) ((hK _).le_one _) fun a pos => ?_
    have ok : Allowed K s h a := ⟨pos, fun i eq => (fact ?_).elim⟩
    · rw [allowed_unique out fixed len ok hb]
    · have same : r = i := Fin.ext (by rw [← len, eq, length_before_nil])
      rw [same, eq]

/-- If no later step can vary, every bound is zero or one. -/
theorem passBound_zero_or_one (hK : IsRowStochastic K) (hs : Observed K s) {k n : ℕ}
    (hn : n + k = T) (fixed : ∀ i : Fin T, n ≤ i.val → ¬ Varies K s D i) {h : List V}
    (len : h.length = n) : passBound K s g D k h = 0 ∨ passBound K s g D k h = 1 := by
  induction k generalizing n h with
  | zero =>
    rw [passBound_zero]
    split_ifs <;> simp
  | succ k ih =>
    let r : Fin T := ⟨n, by omega⟩
    have next (a : V) := ih (n := n + 1) (by omega) (fun i le => fixed i (by omega))
      (h := h ++ [a]) (by simp [len])
    by_cases mem : r ∈ D
    · rw [passBound_edit (r := r) len mem]
      obtain ⟨a, -, eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        fun a => passBound K s g D k (h ++ [a])
      rw [eq]
      exact next a
    · obtain ⟨b, hb⟩ := exists_allowed hK hs h
      rw [passBound_fixed (r := r) hK hs mem (fixed r le_rfl) len hb]
      rcases next (s r) with h0 | h0 <;> rcases next b with h1 | h1 <;> simp [h0, h1]

end Fixed

/-! ### The lowest rows -/

section Lowest

/-- A mean is at most a number that bounds every value of positive probability. -/
theorem mean_le {A : Type} [Fintype A] {d F : A → ℝ} (hd : IsProbVec d) {M : ℝ}
    (le : ∀ a, d a ≠ 0 → F a ≤ M) : ∑ a, d a * F a ≤ M := by
  rw [← one_mul M, ← hd.sum_eq_one, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases zero : d a = 0
  · rw [zero, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (le a zero) (hd.nonneg a)

/-- A nonempty set of histories leads to a nonempty set of longer histories. -/
theorem nextStarts_nonempty {r : Fin T} (z : StepRow V r) {B : Finset (Fin r → V)}
    (ne : B.Nonempty) : (nextStarts s D r z B).Nonempty := by
  obtain ⟨x, hx⟩ := ne
  exact ⟨_, mem_nextStarts.mpr ⟨x, hx, s r, .inr (.inl rfl), rfl⟩⟩

variable [Nonempty V]

/-- **The last step that can vary.** If every bound after step `r` is zero or one, the integral of
the largest quantile is at most the largest bound, for every set of histories. -/
theorem integral_le_sup_passBound (hK : IsRowStochastic K) (hs : Observed K s) {r : Fin T}
    (out : r ∉ D) {k : ℕ} (hk : r.val + (k + 1) = T)
    (sharp : ∀ h : List V, h.length = r.val + 1 →
      passBound K s g D k h = 0 ∨ passBound K s g D k h = 1)
    {B : Finset (Fin r → V)} (ne : B.Nonempty) :
    ∫ t, (B.sup' ne fun x => rowQuantile K s r (answerScore K s g D r) x t) ∂uniformRank ≤
      B.sup' ne fun x => passBound K s g D (k + 1) (List.ofFn x) := by
  classical
  have left : T - (r.val + 1) = k := by omega
  have unit (n : ℕ) (h : List V) := passBound_mem_Icc (g := g) (D := D) hK hs n h
  set M := B.sup' ne fun x => passBound K s g D (k + 1) (List.ofFn x) with hM
  have M0 : 0 ≤ M := by
    obtain ⟨x, hx⟩ := ne
    exact (unit (k + 1) (List.ofFn x)).1.trans
      (Finset.le_sup' (fun x => passBound K s g D (k + 1) (List.ofFn x)) hx)
  have M1 : M ≤ 1 := Finset.sup'_le _ _ fun x _ => (unit _ _).2
  have total : ∫ t, (Set.Ici (1 - M)).indicator (fun _ => (1 : ℝ)) t ∂uniformRank = M := by
    rw [integral_indicator_const _ measurableSet_Ici,
      uniformRank_real_Ici (by linarith) (by linarith)]
    simp
  rw [← total]
  refine integral_mono_ae (integrable_sup_rowQuantile hK hs r _ ne)
    ((integrable_const _).indicator measurableSet_Ici) ?_
  have open_unit : ∀ᵐ t ∂uniformRank, t ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [← volume_restrict_Ioo_eq_uniformRank]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [open_unit] with t ht
  have α0 := hs r
  have α1 := (hK (before [] s r)).le_one (s r)
  have level0 : 0 < K (before [] s r) (s r) * t := mul_pos α0 ht.1
  have level1 : K (before [] s r) (s r) * t ≤ 1 := (mul_le_of_le_one_left ht.1.le α1).trans ht.2.le
  refine Finset.sup'_le _ _ fun x hx => ?_
  have score1 (b : V) : answerScore K s g D r x b ≤ 1 := max_le (unit _ _).2 (unit _ _).2
  by_cases high : 1 - M ≤ t
  · rw [Set.indicator_of_mem (Set.mem_Ici.mpr high), rowQuantile]
    split_ifs
    · exact score1 _
    · rw [scoreQuantile_le_iff (hK _) level0 level1,
        Finset.filter_true_of_mem fun b _ => score1 b, (hK _).sum_eq_one]
      exact level1
  · rw [Set.indicator_of_notMem (by simpa using high)]
    have len : (List.ofFn x).length = r.val := List.length_ofFn
    have small : passBound K s g D (k + 1) (List.ofFn x) < 1 - t := by
      have := Finset.le_sup' (fun x => passBound K s g D (k + 1) (List.ofFn x)) hx
      rw [← hM] at this
      linarith
    rw [passBound_run len out, max_lt_iff] at small
    have hold : passBound K s g D k (List.ofFn x ++ [s r]) = 0 := by
      refine (sharp _ (by simp)).resolve_right fun one => ?_
      linarith [small.1, ht.1]
    have score (b : V) :
        answerScore K s g D r x b = passBound K s g D k (List.ofFn x ++ [b]) := by
      rw [answerScore, left, hold]
      exact max_eq_right (unit _ _).1
    rw [rowQuantile]
    split_ifs
    · rw [score, hold]
    · rw [scoreQuantile_le_iff (hK _) level0 level1]
      obtain ⟨c, hc, eq⟩ := exists_eq_lowerTail (hK (List.ofFn x)) α0 α1
        fun b => passBound K s g D k (List.ofFn x ++ [b])
      rw [← eq] at small
      have split : ∑ b with answerScore K s g D r x b ≤ 0, c b +
          ∑ b, c b * passBound K s g D k (List.ofFn x ++ [b]) = 1 := by
        rw [← hc.2, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [score]
        rcases sharp (List.ofFn x ++ [b]) (by simp) with h | h <;> simp [h]
      have cap : ∑ b with answerScore K s g D r x b ≤ 0, c b ≤
          (∑ b with answerScore K s g D r x b ≤ 0, K (List.ofFn x) b) /
            K (before [] s r) (s r) := by
        rw [Finset.sum_div]
        exact Finset.sum_le_sum fun b _ => (hc.1 b).2
      rw [le_div_iff₀ α0] at cap
      nlinarith [small.2]

open Classical in
/-- **One step that can vary.** Give every step its lowest row, and from depth `n` on let at most
one step vary. Then for every set of histories of length `n` the probability that some path from it
succeeds is at most the largest bound of its histories. -/
theorem successVector_le_passBound (hK : IsRowStochastic K) (hs : Observed K s)
    {q : (r : Fin T) → StepRow V r → ℝ} (hq : ∀ r, PosteriorRow K s r (q r))
    (low : ∀ (r : Fin T) (B : Finset (Fin r → V)) (ne : B.Nonempty),
      ∑ z, q r z * B.sup' ne (fun x => answerScore K s g D r x (z x)) =
        ∫ t, (B.sup' ne fun x => rowQuantile K s r (answerScore K s g D r) x t) ∂uniformRank)
    {k n : ℕ} (hn : n + k = T) (one : ∀ i j : Fin T, n ≤ i.val → n ≤ j.val →
      Varies K s D i → Varies K s D j → i = j) {B : Finset (Fin n → V)} (ne : B.Nonempty) :
    successVector s g D q n B ≤ B.sup' ne fun x => passBound K s g D k (List.ofFn x) := by
  induction k generalizing n with
  | zero =>
    obtain rfl : n = T := by omega
    rw [successVector_last fun r => (hq r).law, gradeVector]
    split_ifs with win
    · obtain ⟨x, hx, good⟩ := win
      refine le_of_eq_of_le ?_ (Finset.le_sup' (fun x => passBound K s g D 0 (List.ofFn x)) hx)
      rw [passBound_zero, ite_eq_left good]
    · obtain ⟨x, hx⟩ := ne
      exact (passBound_mem_Icc hK hs 0 (List.ofFn x)).1.trans
        (Finset.le_sup' (fun x => passBound K s g D 0 (List.ofFn x)) hx)
  | succ k ih =>
    let r : Fin T := ⟨n, by omega⟩
    have law := (hq r).law
    have left : T - (r.val + 1) = k := by simp only [r]; omega
    -- it suffices to bound the value after every next token
    have next (z : StepRow V r) {M : ℝ} (bound : ∀ x ∈ B, ∀ a, (r ∈ D ∨ a = s r ∨ a = z x) →
        passBound K s g D k (List.ofFn x ++ [a]) ≤ M) :
        successVector s g D q (r + 1) (nextStarts s D r z B) ≤ M := by
      refine (ih (n := r.val + 1) (by simp only [r]; omega)
        (fun i j hi hj => one i j (by simp only [r] at hi; omega) (by simp only [r] at hj; omega))
        (nextStarts_nonempty z ne)).trans (Finset.sup'_le _ _ fun y hy => ?_)
      obtain ⟨x, hx, a, how, rfl⟩ := mem_nextStarts.mp hy
      rw [ofFn_snoc]
      exact bound x hx a how
    have top {x : Fin n → V} (hx : x ∈ B) : passBound K s g D (k + 1) (List.ofFn x) ≤
        B.sup' ne fun x => passBound K s g D (k + 1) (List.ofFn x) :=
      Finset.le_sup' (fun x => passBound K s g D (k + 1) (List.ofFn x)) hx
    change successVector s g D q r.val B ≤ _
    rw [successVector_step r law, stepBack]
    by_cases mem : r ∈ D
    · refine mean_le law fun z _ => next z fun x hx a _ => le_trans ?_ (top hx)
      rw [passBound_edit (r := r) List.length_ofFn mem]
      exact Finset.le_sup' (fun a => passBound K s g D k (List.ofFn x ++ [a])) (Finset.mem_univ a)
    by_cases fixed : ¬ Varies K s D r
    · refine mean_le law fun z pos => next z fun x hx a how => le_trans ?_ (top hx)
      rw [passBound_fixed (r := r) hK hs mem fixed List.length_ofFn
        (allowed_row hs (hq r) pos x)]
      rcases how with h | rfl | rfl
      · exact (mem h).elim
      · exact le_max_left _ _
      · exact le_max_right _ _
    · have varies := not_not.mp fixed
      have sharp (h : List V) (len : h.length = r.val + 1) :
          passBound K s g D k h = 0 ∨ passBound K s g D k h = 1 := by
        refine passBound_zero_or_one hK hs (n := r.val + 1) (by simp only [r]; omega)
          (fun i le other => ?_) len
        have same := one i r (by simp only [r] at le; omega) le_rfl other varies
        rw [same] at le
        omega
      refine le_trans ?_ (integral_le_sup_passBound (g := g) hK hs mem
        (by simp only [r]; omega) sharp ne)
      rw [← low r B ne]
      refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (next z fun x hx a how => ?_)
        (law.nonneg z)
      refine le_trans ?_ (Finset.le_sup' (fun x => answerScore K s g D r x (z x)) hx)
      rw [answerScore, left]
      rcases how with h | rfl | rfl
      · exact (mem h).elim
      · exact le_max_left _ _
      · exact le_max_right _ _

end Lowest

/-! ### Before the first step that can vary -/

section Before

/-- The histories that can be reached, in terms of their single tokens. -/
theorem mem_allStarts {n : ℕ} {x : Fin n → V} : x ∈ allStarts K s D n ↔
    ∀ (i : Fin T) (lt : i.val < n),
      i ∈ D ∨ x ⟨i, lt⟩ = s i ∨ Allowed K s ((List.ofFn x).take i) (x ⟨i, lt⟩) := by
  simp [allStarts]

theorem allStarts_zero : allStarts K s D 0 = {Fin.elim0} := by
  ext x
  simp [mem_allStarts, Subsingleton.elim x Fin.elim0]

/-- For any possible answers, a step that cannot vary leads from the histories that can be reached
before it to those that can be reached after it. -/
theorem nextStarts_allStarts {r : Fin T} (fixed : ¬ Varies K s D r) {z : StepRow V r}
    (supported : ∀ x, Allowed K s (List.ofFn x) (z x)) :
    nextStarts s D r z (allStarts K s D r) = allStarts K s D (r + 1) := by
  ext y
  rw [mem_nextStarts]
  -- the conditions on the steps before `r` concern only the first `r` tokens
  have early (x : Fin r → V) (a : V) (i : Fin T) (lt : i.val < r.val) :
      (Fin.snoc (α := fun _ => V) x a : Fin (r + 1) → V) ⟨i, by omega⟩ = x ⟨i, lt⟩ ∧
        (List.ofFn (Fin.snoc (α := fun _ => V) x a)).take i = (List.ofFn x).take i := by
    refine ⟨by simp [Fin.snoc, lt], ?_⟩
    rw [ofFn_snoc, List.take_append_of_le_length (by simpa using lt.le)]
  have last (x : Fin r → V) (a : V) :
      (Fin.snoc (α := fun _ => V) x a : Fin (r + 1) → V) ⟨r, by omega⟩ = a ∧
        (List.ofFn (Fin.snoc (α := fun _ => V) x a)).take r = List.ofFn x := by
    refine ⟨by simp [Fin.snoc], ?_⟩
    rw [ofFn_snoc, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  constructor
  · rintro ⟨x, hx, a, how, rfl⟩
    refine mem_allStarts.mpr fun i lt => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with before | same
    · rw [(early x a i before).1, (early x a i before).2]
      exact mem_allStarts.mp hx i before
    · obtain rfl : i = r := Fin.ext same
      rw [(last x a).1, (last x a).2]
      rcases how with h | h | rfl
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (supported x))
  · intro hy
    obtain ⟨x, a, rfl⟩ : ∃ (x : Fin r → V) (a : V), Fin.snoc (α := fun _ => V) x a = y :=
      ⟨Fin.init y, y (Fin.last r), Fin.snoc_init_self y⟩
    rw [mem_allStarts] at hy
    refine ⟨x, mem_allStarts.mpr fun i lt => ?_, a, ?_, rfl⟩
    · have := hy i (by omega)
      rwa [(early x a i lt).1, (early x a i lt).2] at this
    · have := hy r (by omega)
      rw [(last x a).1, (last x a).2] at this
      by_cases mem : r ∈ D
      · exact .inl mem
      · refine .inr ((this.resolve_left mem).imp_right fun ok => ?_)
        exact allowed_unique mem fixed List.length_ofFn ok (supported x)

/-- **Before the first step that can vary** the inputs do not matter. A path from the empty history
succeeds with the same probability as a path from the histories that can be reached. -/
theorem successVector_allStarts (hs : Observed K s) {q : (r : Fin T) → StepRow V r → ℝ}
    (hq : ∀ r, PosteriorRow K s r (q r)) {n : ℕ} (hn : n ≤ T)
    (fixed : ∀ i : Fin T, i.val < n → ¬ Varies K s D i) :
    successVector s g D q 0 {Fin.elim0} = successVector s g D q n (allStarts K s D n) := by
  classical
  induction n with
  | zero => rw [allStarts_zero]
  | succ n ih =>
    let r : Fin T := ⟨n, hn⟩
    rw [ih (by omega) fun i lt => fixed i (by omega)]
    change successVector s g D q r.val _ = successVector s g D q (r.val + 1) _
    rw [successVector_step r (hq r).law, stepBack,
      ← one_mul (successVector s g D q (r.val + 1) _), ← (hq r).law.sum_eq_one, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases zero : q r z = 0
    · rw [zero, zero_mul, zero_mul]
    · rw [nextStarts_allStarts (fixed r (Nat.lt_succ_self n))
        fun x => allowed_row hs (hq r) zero x]

end Before

end Quantile

/-! ### The theorem -/

open Quantile Frequency in
/-- **One choice of the row laws for all incoming sets.** At a step outside the group with
at most one later step that can vary, the lowest rows attain the quantile integral from every
nonempty set of histories. Earlier steps can vary arbitrarily. -/
theorem passSuffix {V : Type} [Fintype V] [Nonempty V] {T : ℕ} {K : TokenKernel V}
    {s : Fin T → V} {g : List V → Bool} {D : Finset (Fin T)} {u : Fin T}
    (hK : IsRowStochastic K) (hs : Observed K s) (out : u ∉ D)
    (after : ∀ i j, u < i → u < j → Varies K s D i → Varies K s D j → i = j) :
    ∃ low : (r : Fin T) → StepRow V r → ℝ, (∀ i, PosteriorRow K s i (low i)) ∧
      ∀ (B : Finset (Fin u → V)) (ne : B.Nonempty),
        IsLeast {x | ∃ q, (∀ i, PosteriorRow K s i (q i)) ∧ successVector s g D q u B = x}
          (∫ t in (0 : ℝ)..1, B.sup' ne fun x => rowQuantile K s u (answerScore K s g D u) x t) ∧
        successVector s g D low u B =
          ∫ t in (0 : ℝ)..1, B.sup' ne fun x => rowQuantile K s u (answerScore K s g D u) x t := by
  classical
  choose low hlow mean using fun r : Fin T => exists_lowRow_mean hK hs r (answerScore K s g D r)
  refine ⟨low, hlow, fun B ne => ?_⟩
  rw [intervalIntegral.integral_of_le zero_le_one, volume_restrict_Ioc_eq_uniformRank]
  have left : u.val + 1 + (T - (u.val + 1)) = T := by omega
  have lower {q : (r : Fin T) → StepRow V r → ℝ} (hq : ∀ r, PosteriorRow K s r (q r)) :
      (∫ t, (B.sup' ne fun x => rowQuantile K s u (answerScore K s g D u) x t) ∂uniformRank)
        ≤ successVector s g D q u B := by
    rw [successVector_step u (hq u).law, stepBack]
    refine (integral_le_rowMean hK hs _ (hq u) ne).trans (Finset.sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ fun x hx => max_le ?_ ?_)
        ((hq u).law.nonneg z))
    · rw [← ofFn_snoc]
      exact passBound_le_successVector hs hq left
        (mem_nextStarts.mpr ⟨x, hx, s u, .inr (.inl rfl), rfl⟩)
    · rw [← ofFn_snoc]
      exact passBound_le_successVector hs hq left
        (mem_nextStarts.mpr ⟨x, hx, z x, .inr (.inr rfl), rfl⟩)
  have eq : successVector s g D low u B =
      ∫ t, (B.sup' ne fun x => rowQuantile K s u (answerScore K s g D u) x t) ∂uniformRank := by
    refine le_antisymm ?_ (lower hlow)
    rw [successVector_step u (hlow u).law, stepBack, ← mean u _ ne]
    refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ ((hlow u).law.nonneg z)
    refine (successVector_le_passBound (g := g) hK hs hlow mean left
      (fun i j hi hj => after i j hi hj) (nextStarts_nonempty z ne)).trans
        (Finset.sup'_le _ _ fun y hy => ?_)
    obtain ⟨x, hx, a, how, rfl⟩ := mem_nextStarts.mp hy
    rw [ofFn_snoc]
    refine le_trans ?_ (Finset.le_sup' (fun x => answerScore K s g D u x (z x)) hx)
    rcases how with h | rfl | rfl
    · exact (out h).elim
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine ⟨⟨⟨low, hlow, eq⟩, ?_⟩, eq⟩
  rintro _ ⟨q, hq, rfl⟩
  exact lower hq

open Quantile Frequency in
/-- **The smallest probability when at most two steps can vary.** -/
theorem quantilePass : QuantilePass := by
  intro V _ _ T K hK s hs g fail D
  classical
  choose low hlow mean using fun r : Fin T => exists_lowRow_mean hK hs r (answerScore K s g D r)
  have few (one : ∀ i j, Varies K s D i → Varies K s D j → i = j) :
      IsLeast (attainable K s (Pass g D)) (passBound K s g D T []) := by
    rw [attainable_eq_image hK hs]
    have lower {q : (r : Fin T) → StepRow V r → ℝ} (hq : ∀ r, PosteriorRow K s r (q r)) :
        passBound K s g D T [] ≤ rowMean q (Pass g D) := by
      rw [rowMean_pass hs hq fail]
      simpa using passBound_le_successVector (g := g) (D := D) hs hq (Nat.zero_add T)
        (Finset.mem_singleton_self (Fin.elim0 : Fin 0 → V))
    refine ⟨⟨low, hlow, le_antisymm ?_ (lower hlow)⟩, ?_⟩
    · dsimp only
      rw [rowMean_pass hs hlow fail]
      simpa using successVector_le_passBound (g := g) hK hs hlow mean (Nat.zero_add T)
        (fun i j _ _ => one i j) (Finset.singleton_nonempty (Fin.elim0 : Fin 0 → V))
    · rintro _ ⟨q, hq, rfl⟩
      exact lower hq
  have general (r : Fin T) (out : r ∉ D) (before : ∀ i < r, ¬ Varies K s D i)
      (after : ∀ i j, r < i → r < j → Varies K s D i → Varies K s D j → i = j) :
      IsLeast (attainable K s (Pass g D)) (quantileValue K s g D r) := by
    have ne : (allStarts K s D r).Nonempty := ⟨_, past_mem_allStarts K s D r⟩
    obtain ⟨_, _, opt⟩ := passSuffix (g := g) hK hs out after
    have eq : attainable K s (Pass g D) =
        {x | ∃ q, (∀ i, PosteriorRow K s i (q i)) ∧
          successVector s g D q r (allStarts K s D r) = x} := by
      rw [attainable_eq_image hK hs]
      ext x
      refine exists_congr fun q => and_congr_right fun hq => ?_
      dsimp only
      rw [rowMean_pass hs hq fail, successVector_allStarts hs hq r.isLt.le fun i lt => before i lt]
    rw [eq]
    exact (opt _ ne).1
  refine ⟨few, fun r r' lt only => ?_, general⟩
  refine general r ((only r).mpr (.inl rfl)).1 (fun i hi varies => ?_) fun i j hi hj vi vj => ?_
  · rcases (only i).mp varies with rfl | rfl
    · exact hi.false
    · exact hi.asymm lt
  · rw [((only i).mp vi).resolve_left hi.ne', ((only j).mp vj).resolve_left hj.ne']

open Quantile in
/-- **Runs of three steps.** At most two steps can vary, and the smallest probability is `passBound`
or `quantileValue`. -/
theorem threeSteps : ThreeSteps := by
  intro V _ _ K hK s hs g fail D
  classical
  have first (i : Fin 3) (varies : Varies K s D i) : i = 1 ∨ i = 2 := by
    have ne : i.val ≠ 0 := fun zero => not_varies_first zero varies
    omega
  constructor
  · refine (Finset.card_le_card (t := {1, 2}) fun i mem => ?_).trans Finset.card_le_two
    simpa using first i (Finset.mem_filter.mp mem).2
  · split_ifs with mem
    · refine (quantilePass hK hs fail D).1 fun i j vi vj => ?_
      have two (i : Fin 3) (varies : Varies K s D i) : i = 2 :=
        (first i varies).resolve_left fun one => varies.1 (one ▸ mem)
      rw [two i vi, two j vj]
    · refine (quantilePass hK hs fail D).2.2 1 mem (fun i lt => not_varies_first ?_)
        fun i j hi hj _ _ => ?_
      · omega
      · omega

end WhichStep.Joint
