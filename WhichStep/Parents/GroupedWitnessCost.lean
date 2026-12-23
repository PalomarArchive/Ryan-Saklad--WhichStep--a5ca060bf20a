module

public import WhichStep.Parents.GroupedDesignLower
public import WhichStep.Parents.ParentRates

/-! # The information cost of noisy adaptive recovery on one unit

Even with a larger answer alphabet, two values suffice for all the parity tables.
Counting their possible outputs and using the covering bound pays for the bisections.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset Basic.Sequence

variable {I Y : Type*} {r e T : ℕ}

/-- Truthful answers follow one of the paths covered by the guarantee. -/
theorem ReadGuarantee.truthful {Q O : Type*} {f : Q → Y} {out : O} {tree : QueryTree Q Y O}
    (h : ReadGuarantee f out tree e T) : tree.run f = out ∧ tree.depth f ≤ T := by
  induction tree generalizing T with
  | done => exact ⟨h, Nat.zero_le _⟩
  | ask q next ih =>
    rw [ReadGuarantee] at h
    obtain ⟨ok, le⟩ := ih (f q) h.2.1
    refine ⟨ok, ?_⟩
    change (next (f q)).depth f + 1 ≤ T
    omega

variable [Fintype I] [DecidableEq I] [Nontrivial Y]

/-- Every possible support has its own parity table using the same two answer values.
Their truthful paths must have different leaves. -/
theorem AdaptiveReadCorrects.supports (ok : AdaptiveReadCorrects I Y r e T) :
    #{S : Finset I | #S ≤ r} ≤ 2 ^ T := by
  obtain ⟨tree, good⟩ := ok
  obtain ⟨a, b, ne⟩ := exists_pair_ne Y
  let enc (c : Bool) := if c then a else b
  have inj : Function.Injective enc := by
    intro c d h
    cases c <;> cases d <;> simp_all [enc, eq_comm]
  let target := univ.filter (fun S : Finset I => #S ≤ r)
  have correct (S : Finset I) (hs : S ∈ target) :
      (tree.comapAnswer enc).run (parityTable S) = S ∧
      (tree.comapAnswer enc).depth (parityTable S) ≤ T := by
    rw [QueryTree.run_comapAnswer, QueryTree.depth_comapAnswer]
    apply ReadGuarantee.truthful (e := e)
    apply good _ S (mem_filter.mp hs).2
    intro i
    have piv : i ∈ S ↔ Pivotal (parityTable S) i := by
      simpa using mem_iff_pivotal isProbVec_one (parentSignal_parity S le_rfl) one_pos i
    rw [piv]
    exact not_congr ⟨fun h x y eq => congrArg enc (h eq), fun h x y eq => inj (h eq)⟩
  have cap := correct_supports_le parityTable target (tree.comapAnswer enc)
    fun S hs => (correct S hs).2
  rw [filter_true_of_mem (fun S hs => (correct S hs).1)] at cap
  exact cap

/-- In particular, the supports of size exactly `r` cost at least the binary logarithm
of the corresponding binomial coefficient. -/
theorem AdaptiveReadCorrects.choose_le_pow (ok : AdaptiveReadCorrects I Y r e T) :
    (Fintype.card I).choose r ≤ 2 ^ T := by
  rw [← card_univ, ← card_powersetCard]
  refine le_trans (card_le_card ?_) ok.supports
  intro S m
  exact mem_filter.mpr ⟨mem_univ _, (mem_powersetCard.mp m).2.le⟩

private theorem bits_of_choose {d : ℕ} (hr : 1 ≤ r) (hd : r ≤ d)
    (count : d.choose r ≤ 2 ^ T) (cost : 2 ^ r ≤ T) :
    r * Nat.clog 2 d ≤ 3 * T := by
  have roundup : 2 ^ Nat.clog 2 d ≤ 2 * d := by
    rcases (hr.trans hd).eq_or_lt with h | h
    · rw [← h]; norm_num
    · have pos := Nat.clog_pos Nat.one_lt_two h
      rw [← Nat.succ_pred_eq_of_pos pos, pow_succ, mul_comm]
      exact Nat.mul_le_mul_left 2 (Nat.pow_pred_clog_lt_self 2 h).le
  have twice (k : ℕ) : 2 * k ≤ 2 ^ k := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ]
      have := Nat.lt_two_pow_self (n := k)
      omega
  have sq (k : ℕ) : k * k ≤ 2 * 2 ^ k := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ]
      nlinarith [Nat.lt_two_pow_self (n := k)]
  have bits : r * Nat.clog 2 d ≤ r * r + T := by
    apply (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
    calc
      2 ^ (r * Nat.clog 2 d) = (2 ^ Nat.clog 2 d) ^ r := by rw [mul_comm, pow_mul]
      _ ≤ (2 * d) ^ r := Nat.pow_le_pow_left roundup _
      _ = 2 ^ r * d ^ r := mul_pow _ _ _
      _ ≤ 2 ^ r * (r ^ r * 2 ^ T) := Nat.mul_le_mul_left _
        ((pow_le_pow_mul_choose hd).trans (Nat.mul_le_mul_left _ count))
      _ = (2 * r) ^ r * 2 ^ T := by rw [mul_pow, mul_assoc]
      _ ≤ (2 ^ r) ^ r * 2 ^ T := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (twice r) _)
      _ = 2 ^ (r * r + T) := by rw [pow_add, pow_mul]
  have := sq r
  omega

/-- The number of bits required to name one input per discovery is at most three times
the worst-case read budget. -/
theorem AdaptiveReadCorrects.bisection_lower (ok : AdaptiveReadCorrects I Y r e T)
    (hr : 1 ≤ r) (hd : r ≤ Fintype.card I) :
    r * Nat.clog 2 (Fintype.card I) ≤ 3 * T := by
  refine bits_of_choose hr hd ok.choose_le_pow ?_
  have bound := ok.lower hr hd
  rw [add_mul, one_mul] at bound
  omega

/-- A feasible procedure supplies a covering list whose length, plus the error reserve
and the bits for the bisections, is at most four times its budget. -/
theorem AdaptiveReadCorrects.cover_bisection_lower (ok : AdaptiveReadCorrects I Y r e T)
    (hr : 1 ≤ r) (hd : r ≤ Fintype.card I) :
    ∃ xs : List (I → Bool),
      xs.length + e + r * Nat.clog 2 (Fintype.card I) ≤ 4 * T ∧
      ∀ A : Finset I, #A = r → ∀ p : A → Bool, e + 1 ≤ (xs.map (view A)).count p := by
  obtain ⟨xs, len, cover⟩ := adaptiveReadCover I Y r e T hr ok
  have := ok.bisection_lower hr hd
  have := ok.lower hr hd
  exact ⟨xs, by omega, cover⟩

end WhichStep.Parents
