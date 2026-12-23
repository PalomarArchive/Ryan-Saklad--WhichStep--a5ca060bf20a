module

public import WhichStep.Replay.StepBlameStatement

/-! # When reruns settle the blame of a step

After a change, the blame lies in an interval that one backward pass over the kernel finds. The
ends of the interval are the worst case (`worst`) and the best case (`best`). This file compares
the interval with the expected outcome of plain reruns (`value`).

* `worst_le_value`, `value_le_best`: the expected outcome of reruns always lies in the interval.
* `blameCases`: in the settled case both ends agree with it, and otherwise it is strictly
  between them.
* `worst_eq_iff_heavyTree`: for an outcome that is at least `c`, the worst case is `c` exactly when
  there is a heavy tree whose complete runs all have the outcome `c`.
* `best_eq_iff_heavyTree`: for an outcome that is at most `c`, the best case is `c` exactly when
  there is a heavy tree whose complete runs all have the outcome `c`.
* `blameFullRange`: these two facts for an outcome with the values `0` and `1`.
* `worst_of_flat`, `best_of_flat`: a step after which the worst case or the best case is always the
  same number does not change this number.

One step of the backward pass for the worst case takes the mean over the worst part of mass `α`
of the next-token law (`lowerTail`). This is the mean over the whole law when `α = 1` or when all
possible tokens have the same value. It is strictly smaller when `α < 1` and two possible tokens
have different values.
-/

@[expose] public section

namespace WhichStep.Replay

open Basic.Bounds (envelope_compact lowerTail nominal_mem_envelope rowEnvelope upperTail)
open Basic.Decision (expectation)
open Basic.Probability (IsProbVec IsRowStochastic)
open Basic.Sequence (TokenKernel sum_cons traceMass_cons traceMass_nonneg traceMass_sum)

universe u

/-! ### One step: the mean over the worst part of a law -/

section Tail

variable {V : Type*} [Fintype V] {q : V → ℝ} {α : ℝ}

private theorem exists_eq_lowerTail (hq : IsProbVec q) (h0 : 0 < α) (h1 : α ≤ 1) (w : V → ℝ) :
    ∃ r ∈ rowEnvelope q α, ∑ a, r a * w a = lowerTail q α w := by
  have cont : Continuous fun r : V → ℝ => ∑ a, r a * w a := by fun_prop
  have ne : (rowEnvelope q α).Nonempty := ⟨q, nominal_mem_envelope q hq h0 h1⟩
  exact ((envelope_compact q α).image cont).sInf_mem (ne.image _)

private theorem lowerTail_le_mean {r : V → ℝ} (hr : r ∈ rowEnvelope q α) (w : V → ℝ) :
    lowerTail q α w ≤ ∑ a, r a * w a := by
  have cont : Continuous fun r : V → ℝ => ∑ a, r a * w a := by fun_prop
  exact csInf_le ((envelope_compact q α).image cont).bddBelow ⟨r, hr, rfl⟩

private theorem part_eq_zero {r : V → ℝ} (hr : r ∈ rowEnvelope q α) {a : V} (zero : q a = 0) :
    r a = 0 :=
  le_antisymm ((hr.1 a).2.trans (by rw [zero, zero_div])) (hr.1 a).1

/-- The mean over the worst part does not fall when no possible token loses value. -/
theorem lowerTail_mono (hq : IsProbVec q) (h0 : 0 < α) (h1 : α ≤ 1) {w w' : V → ℝ}
    (le : ∀ a, 0 < q a → w a ≤ w' a) : lowerTail q α w ≤ lowerTail q α w' := by
  obtain ⟨r, hr, eq⟩ := exists_eq_lowerTail hq h0 h1 w'
  rw [← eq]
  refine (lowerTail_le_mean hr w).trans (Finset.sum_le_sum fun a _ => ?_)
  rcases (hq.nonneg a).eq_or_lt with zero | pos
  · rw [part_eq_zero hr zero.symm, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (le a pos) (hr.1 a).1

/-- The mean over the worst part is the mean when the part is the whole law, and when all
possible tokens have the same value. -/
theorem lowerTail_eq_mean (hq : IsProbVec q) (h0 : 0 < α) (h1 : α ≤ 1) {w : V → ℝ}
    (flat : α = 1 ∨ ∀ b b', 0 < q b → 0 < q b' → w b = w b') :
    lowerTail q α w = ∑ a, q a * w a := by
  obtain ⟨r, hr, eq⟩ := exists_eq_lowerTail hq h0 h1 w
  rw [← eq]
  rcases flat with rfl | flat
  · have le : ∀ a ∈ Finset.univ, r a ≤ q a := fun a _ => by simpa using (hr.1 a).2
    have same := (Finset.sum_eq_sum_iff_of_le le).mp (hr.2.trans hq.sum_eq_one.symm)
    exact Finset.sum_congr rfl fun a ha => by rw [same a ha]
  · obtain ⟨b, hb⟩ := hq.exists_pos
    have const {p : V → ℝ} (hp : ∀ a, q a = 0 → p a = 0) (sum : ∑ a, p a = 1) :
        ∑ a, p a * w a = w b := by
      calc ∑ a, p a * w a = ∑ a, p a * w b := Finset.sum_congr rfl fun a _ => by
            rcases (hq.nonneg a).eq_or_lt with zero | pos
            · rw [hp a zero.symm, zero_mul, zero_mul]
            · rw [flat a b pos hb]
        _ = w b := by rw [← Finset.sum_mul, sum, one_mul]
    rw [const (fun a => part_eq_zero hr) hr.2, const (fun _ h => h) hq.sum_eq_one]

/-- The mean over a worst part of mass less than one is strictly below the mean when two possible
tokens have different values. -/
private theorem lowerTail_lt_mean (hq : IsProbVec q) (h0 : 0 < α) (h1 : α < 1) {w : V → ℝ}
    {b b' : V} (hb : 0 < q b) (hb' : 0 < q b') (lt : w b < w b') :
    lowerTail q α w < ∑ a, q a * w a := by
  classical
  have ne : b ≠ b' := fun e => lt.ne (by rw [e])
  have grow (a : V) : q a ≤ q a / α := le_div_self (hq.nonneg a) h0 h1.le
  have gap : q b < q b / α := (lt_div_iff₀ h0).mpr (mul_lt_of_lt_one_right hb h1)
  let ε := min (q b') (q b / α - q b)
  have pos : 0 < ε := lt_min hb' (sub_pos.mpr gap)
  have le : ε ≤ q b' := min_le_left _ _
  have le' : ε ≤ q b / α - q b := min_le_right _ _
  let r (a : V) : ℝ := q a + ε * ((if a = b then 1 else 0) - if a = b' then 1 else 0)
  have hr : r ∈ rowEnvelope q α := by
    refine ⟨fun a => ?_, ?_⟩
    · have := hq.nonneg a
      have := grow a
      by_cases ha : a = b
      · subst ha
        simp only [r, ite_true, ite_eq_right ne]
        constructor <;> linarith
      · by_cases ha' : a = b'
        · subst ha'
          simp only [r, ite_true, ite_eq_right ha]
          constructor <;> linarith
        · simp only [r, ite_eq_right ha, ite_eq_right ha']
          constructor <;> linarith
    · simp [r, Finset.sum_add_distrib, ← Finset.mul_sum, hq.sum_eq_one]
  have shift : ∑ a, r a * w a = ∑ a, q a * w a + ε * (w b - w b') := by
    simp [r, add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  have := mul_pos pos (sub_pos.mpr lt)
  exact (lowerTail_le_mean hr w).trans_lt (by rw [shift]; linarith)

/-- For values that are at least `c`, the mean over the worst part of mass `α` is `c` exactly
when the tokens of value `c` have total probability at least `α`. -/
private theorem lowerTail_eq_iff (hq : IsProbVec q) (h0 : 0 < α) (h1 : α ≤ 1) {w : V → ℝ} {c : ℝ}
    (hw : ∀ a, c ≤ w a) : lowerTail q α w = c ↔ α ≤ ∑ b, {b | w b = c}.indicator q b := by
  have low {r : V → ℝ} (hr : r ∈ rowEnvelope q α) :
      ∑ a, r a * w a = c + ∑ a, r a * (w a - c) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hr.2]
    ring
  constructor
  · intro eq
    obtain ⟨r, hr, attained⟩ := exists_eq_lowerTail hq h0 h1 w
    rw [eq, low hr, add_eq_left, Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      mul_nonneg (hr.1 a).1 (sub_nonneg.mpr (hw a))] at attained
    have le : ∑ a, r a ≤ ∑ a, {b | w b = c}.indicator q a / α := by
      refine Finset.sum_le_sum fun a _ => ?_
      by_cases ha : w a = c
      · rw [Set.indicator_of_mem ha]
        exact (hr.1 a).2
      · rw [Set.indicator_of_notMem ha, zero_div]
        exact ((mul_eq_zero.mp (attained a (Finset.mem_univ a))).resolve_right
          (sub_ne_zero.mpr ha)).le
    rwa [hr.2, ← Finset.sum_div, le_div_iff₀ h0, one_mul] at le
  · intro heavy
    let m := ∑ b, {b | w b = c}.indicator q b
    have hm : 0 < m := h0.trans_le heavy
    have hr : (fun a => {b | w b = c}.indicator q a / m) ∈ rowEnvelope q α := by
      refine ⟨fun a => ⟨div_nonneg (Set.indicator_nonneg (fun a _ => hq.nonneg a) a) hm.le, ?_⟩, ?_⟩
      · exact div_le_div₀ (hq.nonneg a) (Set.indicator_le_self' (fun a _ => hq.nonneg a) a) h0 heavy
      · rw [← Finset.sum_div, div_self hm.ne']
    refine le_antisymm ((lowerTail_le_mean hr w).trans ?_) ?_
    · rw [low hr]
      refine (add_eq_left.mpr (Finset.sum_eq_zero fun a _ => ?_)).le
      by_cases ha : w a = c
      · rw [ha, sub_self, mul_zero]
      · rw [Set.indicator_of_notMem ha, zero_div, zero_mul]
    · obtain ⟨r, hr, attained⟩ := exists_eq_lowerTail hq h0 h1 w
      rw [← attained, low hr]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun a _ =>
        mul_nonneg (hr.1 a).1 (sub_nonneg.mpr (hw a)))

/-- The mean of `w` over the best part is `c` minus the mean of `c - w` over the worst part. -/
private theorem upperTail_eq_sub (hq : IsProbVec q) (h0 : 0 < α) (h1 : α ≤ 1) (c : ℝ)
    (w : V → ℝ) : upperTail q α w = c - lowerTail q α fun a => c - w a := by
  have flip {r : V → ℝ} (hr : r ∈ rowEnvelope q α) :
      ∑ a, r a * w a = c - ∑ a, r a * (c - w a) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hr.2]
    ring
  obtain ⟨r, hr, attained⟩ := exists_eq_lowerTail hq h0 h1 fun a => c - w a
  refine IsGreatest.csSup_eq ⟨⟨r, hr, ?_⟩, ?_⟩
  · dsimp only
    rw [flip hr, attained]
  · rintro _ ⟨r', hr', rfl⟩
    dsimp only
    rw [flip hr']
    exact sub_le_sub_left (lowerTail_le_mean hr' _) c

end Tail

/-! ### The backward pass -/

section Pass

variable {V : Type u} [Fintype V] {K : TokenKernel V} {α : ℕ → ℝ}

/-- With no token left, the expected outcome is the outcome. -/
theorem value_at_end (K : TokenKernel V) (g : List V → ℝ) (h : List V) : value K g 0 h = g h := by
  simp [value, expectation]

/-- The expected outcome is the mean, over the next token, of the expected outcome after it. -/
theorem value_one_step (K : TokenKernel V) (g : List V → ℝ) (n : ℕ) (h : List V) :
    value K g (n + 1) h = ∑ b, K h b * value K g n (h ++ [b]) := by
  simp only [value, expectation, sum_cons, traceMass_cons, List.ofFn_cons, List.append_assoc,
    List.singleton_append, Finset.mul_sum, mul_assoc]

/-- The expected outcome for `c - g` is `c` minus the expected outcome for `g`. -/
theorem value_const_sub (hK : IsRowStochastic K) (g : List V → ℝ) (c : ℝ) (n : ℕ) (h : List V) :
    value K (fun h' => c - g h') n h = c - value K g n h := by
  simp only [value, expectation, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    traceMass_sum hK.sum_eq_one, one_mul]

/-- The best case for `g` is `c` minus the worst case for `c - g`. -/
theorem best_eq_sub_worst (hK : IsRowStochastic K) (h0 : ∀ r, 0 < α r) (h1 : ∀ r, α r ≤ 1)
    (g : List V → ℝ) (c : ℝ) (n : ℕ) (h : List V) :
    best K α g n h = c - worst K α (fun h' => c - g h') n h := by
  induction n generalizing h with
  | zero => simp [best, worst]
  | succ n ih =>
    rw [best, worst, upperTail_eq_sub (hK h) (h0 _) (h1 _) c]
    simp only [ih, sub_sub_cancel]

/-- **Reruns are not below the interval.** The worst case is at most the expected outcome. -/
theorem worst_le_value (hK : IsRowStochastic K) (h0 : ∀ r, 0 < α r) (h1 : ∀ r, α r ≤ 1)
    (g : List V → ℝ) (n : ℕ) (h : List V) : worst K α g n h ≤ value K g n h := by
  induction n generalizing h with
  | zero => rw [worst, value_at_end]
  | succ n ih =>
    rw [worst, value_one_step]
    exact (lowerTail_le_mean (nominal_mem_envelope _ (hK h) (h0 _) (h1 _)) _).trans
      (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ih _) (hK.nonneg h b))

/-- **Reruns are not above the interval.** The expected outcome is at most the best case. -/
theorem value_le_best (hK : IsRowStochastic K) (h0 : ∀ r, 0 < α r) (h1 : ∀ r, α r ≤ 1)
    (g : List V → ℝ) (n : ℕ) (h : List V) : value K g n h ≤ best K α g n h := by
  have low := worst_le_value hK h0 h1 (fun h' => 0 - g h') n h
  rw [value_const_sub hK] at low
  rw [best_eq_sub_worst hK h0 h1 g 0]
  linarith

/-! ### Three cases -/

/-- Settled with `n + 1` tokens left means: this step is settled, and after every possible next
token the rest is settled. -/
theorem settled_succ_iff (hK : IsRowStochastic K) (g : List V → ℝ) (n : ℕ) (h : List V) :
    Settled K α g (n + 1) h ↔
      (α h.length = 1 ∨ ∀ b b', 0 < K h b → 0 < K h b' →
        value K g n (h ++ [b]) = value K g n (h ++ [b'])) ∧
      ∀ b, 0 < K h b → Settled K α g n (h ++ [b]) := by
  constructor
  · intro settled
    refine ⟨by simpa using settled 0 Fin.elim0 n.succ_pos, fun b hb k y hk hy => ?_⟩
    have next := settled (k + 1) (Fin.cons b y) (Nat.succ_lt_succ hk) (mul_pos hb hy)
    simpa [List.ofFn_cons, Nat.add_assoc, Nat.add_comm 1 k] using next
  · rintro ⟨here, later⟩ k y hk hy
    cases k with
    | zero => simpa using here
    | succ k =>
      obtain ⟨b, y, rfl⟩ : ∃ b y', y = Fin.cons b y' :=
        ⟨y 0, Fin.tail y, (Fin.cons_self_tail y).symm⟩
      rw [traceMass_cons] at hy
      have hb : 0 < K h b := pos_of_mul_pos_left hy (traceMass_nonneg K hK.nonneg _ _ _)
      have next := later b hb k y (Nat.lt_of_succ_lt_succ hk)
        (pos_of_mul_pos_right hy (hK.nonneg _ _))
      simpa [List.ofFn_cons, Nat.add_assoc, Nat.add_comm 1 k] using next

private theorem settled_const_sub (hK : IsRowStochastic K) (g : List V → ℝ) (c : ℝ) (n : ℕ)
    (h : List V) : Settled K α (fun h' => c - g h') n h ↔ Settled K α g n h := by
  simp only [Settled, value_const_sub hK, sub_right_inj]

private theorem worst_eq_value (hK : IsRowStochastic K) (h0 : ∀ r, 0 < α r) (h1 : ∀ r, α r ≤ 1)
    (g : List V → ℝ) (n : ℕ) (h : List V) (settled : Settled K α g n h) :
    worst K α g n h = value K g n h := by
  induction n generalizing h with
  | zero => rw [worst, value_at_end]
  | succ n ih =>
    obtain ⟨here, later⟩ := (settled_succ_iff hK g n h).mp settled
    rw [worst, value_one_step, ← lowerTail_eq_mean (hK h) (h0 _) (h1 _) here]
    exact le_antisymm
      (lowerTail_mono (hK h) (h0 _) (h1 _) fun b hb => (ih _ (later b hb)).le)
      (lowerTail_mono (hK h) (h0 _) (h1 _) fun b hb => (ih _ (later b hb)).ge)

private theorem worst_lt_value (hK : IsRowStochastic K) (h0 : ∀ r, 0 < α r) (h1 : ∀ r, α r ≤ 1)
    (g : List V → ℝ) (n : ℕ) (h : List V) (unsettled : ¬ Settled K α g n h) :
    worst K α g n h < value K g n h := by
  induction n generalizing h with
  | zero => exact (unsettled fun k _ hk => absurd hk k.not_lt_zero).elim
  | succ n ih =>
    have le (b : V) : worst K α g n (h ++ [b]) ≤ value K g n (h ++ [b]) :=
      worst_le_value hK h0 h1 g n _
    rw [worst, value_one_step]
    rw [settled_succ_iff hK, not_and_or] at unsettled
    rcases unsettled with here | later
    · push Not at here
      obtain ⟨part, b, b', hb, hb', ne⟩ := here
      refine (lowerTail_mono (hK h) (h0 _) (h1 _) fun b _ => le b).trans_lt ?_
      rcases ne.lt_or_gt with lt | lt
      · exact lowerTail_lt_mean (hK h) (h0 _) ((h1 _).lt_of_ne part) hb hb' lt
      · exact lowerTail_lt_mean (hK h) (h0 _) ((h1 _).lt_of_ne part) hb' hb lt
    · push Not at later
      obtain ⟨b, hb, later⟩ := later
      refine (lowerTail_le_mean (nominal_mem_envelope _ (hK h) (h0 _) (h1 _)) _).trans_lt ?_
      exact Finset.sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (le a) (hK.nonneg h a))
        ⟨b, Finset.mem_univ b, mul_lt_mul_of_pos_left (ih _ later) hb⟩

end Pass

/-- **Three cases, first part.** In the settled case the worst case and the best case both equal the
expected outcome of plain reruns. Otherwise this value is strictly between them. -/
theorem blameCases : BlameCases.{u} := by
  intro V _ K hK α h0 h1 g n h
  refine ⟨fun settled => ⟨worst_eq_value hK h0 h1 g n h settled, ?_⟩,
    fun unsettled => ⟨worst_lt_value hK h0 h1 g n h unsettled, ?_⟩⟩
  · rw [best_eq_sub_worst hK h0 h1 g 0, worst_eq_value hK h0 h1 _ n h
      ((settled_const_sub hK g 0 n h).mpr settled), value_const_sub hK, sub_sub_cancel]
  · have lt := worst_lt_value hK h0 h1 _ n h (mt (settled_const_sub hK g 0 n h).mp unsettled)
    rw [value_const_sub hK] at lt
    rw [best_eq_sub_worst hK h0 h1 g 0]
    linarith

/-! ### The whole interval -/

section FullRange

variable {V : Type u} [Fintype V] {K : TokenKernel V} {α : ℕ → ℝ} {g : List V → ℝ} {c : ℝ}

/-- If the outcome is at least `c`, then so is the worst case. -/
theorem le_worst (hK : IsRowStochastic K) (h0 : ∀ r, 0 < α r) (h1 : ∀ r, α r ≤ 1)
    (hg : ∀ h, c ≤ g h) (n : ℕ) (h : List V) : c ≤ worst K α g n h := by
  induction n generalizing h with
  | zero => exact hg h
  | succ n ih =>
    obtain ⟨r, hr, attained⟩ :=
      exists_eq_lowerTail (hK h) (h0 _) (h1 _) fun b => worst K α g n (h ++ [b])
    rw [worst, ← attained]
    calc c = ∑ b, r b * c := by rw [← Finset.sum_mul, hr.2, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ih _) (hr.1 b).1

/-- If the outcome is at most `c`, then so is the best case. -/
theorem best_le (hK : IsRowStochastic K) (h0 : ∀ r, 0 < α r) (h1 : ∀ r, α r ≤ 1)
    (hg : ∀ h, g h ≤ c) (n : ℕ) (h : List V) : best K α g n h ≤ c := by
  rw [best_eq_sub_worst hK h0 h1 g c]
  linarith [le_worst hK h0 h1 (g := fun h' => c - g h') (fun h' => sub_nonneg.mpr (hg h')) n h]

/-- **Heavy trees of the lowest outcome.** For an outcome that is at least `c`, the worst case is
`c` exactly when there is a heavy tree whose complete runs all have the outcome `c`. -/
theorem worst_eq_iff_heavyTree (hK : IsRowStochastic K) (h0 : ∀ r, 0 < α r) (h1 : ∀ r, α r ≤ 1)
    (hg : ∀ h, c ≤ g h) (n : ℕ) (h : List V) :
    worst K α g n h = c ↔ HasHeavyTree K α (fun h' => g h' = c) n h := by
  have step (m : ℕ) (h' : List V) : worst K α g (m + 1) h' = c ↔
      α h'.length ≤ ∑ b, {b | worst K α g m (h' ++ [b]) = c}.indicator (K h') b :=
    lowerTail_eq_iff (hK h') (h0 _) (h1 _) fun b => le_worst hK h0 h1 hg m _
  constructor
  · intro eq
    refine ⟨{h' | worst K α g (h.length + n - h'.length) h' = c}, ?_, fun h' mem len => ?_,
      fun h' mem len => ?_⟩
    · simpa using eq
    · simpa [len, worst] using mem
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt len
      have rest : h.length + n - h'.length = m + 1 := by omega
      have next (b : V) : h.length + n - (h' ++ [b]).length = m := by simp; omega
      simp only [Set.mem_ofPred_eq, rest, step] at mem
      simpa only [Set.mem_ofPred_eq, next] using mem
  · rintro ⟨tree, root, complete, heavy⟩
    induction n generalizing h with
    | zero => exact complete h root rfl
    | succ n ih =>
      rw [step]
      refine (heavy h root (by omega)).trans (Finset.sum_le_sum fun b _ => ?_)
      refine Set.indicator_le_indicator_of_subset (fun b mem => ?_) (hK.nonneg h) b
      have len : (h ++ [b]).length + n = h.length + (n + 1) := by simp; omega
      exact ih (h ++ [b]) mem (by rwa [len]) (by rwa [len])

/-- **Heavy trees of the highest outcome.** For an outcome that is at most `c`, the best case is
`c` exactly when there is a heavy tree whose complete runs all have the outcome `c`. -/
theorem best_eq_iff_heavyTree (hK : IsRowStochastic K) (h0 : ∀ r, 0 < α r) (h1 : ∀ r, α r ≤ 1)
    (hg : ∀ h, g h ≤ c) (n : ℕ) (h : List V) :
    best K α g n h = c ↔ HasHeavyTree K α (fun h' => g h' = c) n h := by
  have key := worst_eq_iff_heavyTree hK h0 h1 (g := fun h' => c - g h')
    (fun h' => sub_nonneg.mpr (hg h')) n h
  simp only [sub_eq_zero, eq_comm (a := c)] at key
  rw [best_eq_sub_worst hK h0 h1 g c, sub_eq_self]
  exact key

end FullRange

/-- **Three cases, second part.** For an outcome with the values `0` and `1`, the worst case is `0`
exactly when there is a heavy tree of failures, and the best case is `1` exactly when there is a
heavy tree of successes. -/
theorem blameFullRange : BlameFullRange.{u} := by
  intro V _ K hK α h0 h1 g hg n h
  exact ⟨worst_eq_iff_heavyTree hK h0 h1 (fun h' => by rcases hg h' with e | e <;> simp [e]) n h,
    best_eq_iff_heavyTree hK h0 h1 (fun h' => by rcases hg h' with e | e <;> simp [e]) n h⟩

/-! ### A step that changes nothing -/

section Flat

variable {V : Type u} [Fintype V] {K : TokenKernel V} {α : ℕ → ℝ} {g : List V → ℝ} {n : ℕ}
  {h : List V} {x : ℝ}

/-- **A step that changes nothing.** If the worst case is `x` after every possible next token, then
it is `x` before this token. -/
theorem worst_of_flat (hK : IsRowStochastic K) (h0 : ∀ r, 0 < α r) (h1 : ∀ r, α r ≤ 1)
    (flat : ∀ b, 0 < K h b → worst K α g n (h ++ [b]) = x) : worst K α g (n + 1) h = x := by
  rw [worst, lowerTail_eq_mean (hK h) (h0 _) (h1 _)
    (.inr fun b b' hb hb' => (flat b hb).trans (flat b' hb').symm)]
  calc ∑ b, K h b * worst K α g n (h ++ [b]) = ∑ b, K h b * x :=
        Finset.sum_congr rfl fun b _ => by
          rcases (hK.nonneg h b).eq_or_lt with zero | pos
          · rw [← zero, zero_mul, zero_mul]
          · rw [flat b pos]
    _ = x := by rw [← Finset.sum_mul, hK.sum_eq_one h, one_mul]

/-- **A step that changes nothing.** If the best case is `x` after every possible next token, then
it is `x` before this token. -/
theorem best_of_flat (hK : IsRowStochastic K) (h0 : ∀ r, 0 < α r) (h1 : ∀ r, α r ≤ 1)
    (flat : ∀ b, 0 < K h b → best K α g n (h ++ [b]) = x) : best K α g (n + 1) h = x := by
  rw [best_eq_sub_worst hK h0 h1 g 0, worst_of_flat hK h0 h1 (x := 0 - x) fun b hb => ?_,
    sub_sub_cancel]
  rw [← flat b hb, best_eq_sub_worst hK h0 h1 g 0, sub_sub_cancel]

end Flat

end WhichStep.Replay
