module

public import WhichStep.Replay.EquallyLikelyTokens
public import WhichStep.Replay.TokenClasses

/-! # Tokens with copies: the recursion is exact

Give every token copies that are equally likely (`copies`). The copies of one token form a class,
and the classes follow the kernel itself (`isClassKernel_copies`). So a question that does not ask
for the copies has the same two ends of the recursion as before (`pairLow_copies`,
`pairHigh_copies`). The copied kernel has equally likely tokens, so now all values between the ends
occur (`copiesMakeExact`).
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Probability (IsRowStochastic pushMass)
open Basic.Sequence (TokenKernel)

universe u

variable {V : Type u} {K : TokenKernel V} {N : ℕ}

/-- The possible copies of a token are equally likely. -/
theorem copies_eq_zero_or (g : List (V × Fin N)) (x : V × Fin N) :
    copies K N g x = 0 ∨ copies K N g x = 1 / N := by
  unfold copies
  split_ifs
  · exact .inr rfl
  · exact .inl rfl

/-- A copy has nonnegative probability. -/
theorem copies_nonneg (g : List (V × Fin N)) (x : V × Fin N) : 0 ≤ copies K N g x := by
  unfold copies
  split_ifs <;> positivity

variable [Fintype V]

/-- The copies of a token together have the probability of the token. -/
theorem sum_copies_of_token (hK : IsRowStochastic K) (multiples : ∀ g a, ∃ k : ℕ, K g a = k / N)
    (g : List (V × Fin N)) (a : V) : ∑ j, copies K N g (a, j) = K (g.map Prod.fst) a := by
  obtain ⟨k, hk⟩ := multiples (g.map Prod.fst) a
  rcases Nat.eq_zero_or_pos N with rfl | pos
  · simp [hk]
  have Npos : (0 : ℝ) < N := Nat.cast_pos.mpr pos
  have le : k ≤ N := by
    have := (hK (g.map Prod.fst)).le_one a
    rw [hk, div_le_one Npos] at this
    exact_mod_cast this
  have entry (j : Fin N) : copies K N g (a, j) = if (j : ℕ) < k then 1 / (N : ℝ) else 0 := by
    unfold copies
    simp only [hk, mul_div_cancel₀ _ Npos.ne', Nat.cast_lt]
  have range : (Finset.range N).filter (· < k) = Finset.range k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp only [entry]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then 1 / (N : ℝ) else 0) N,
    ← Finset.sum_filter, range, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hk]
  ring

/-- The rows of the copied kernel are probability vectors. -/
theorem isRowStochastic_copies (hK : IsRowStochastic K)
    (multiples : ∀ g a, ∃ k : ℕ, K g a = k / N) : IsRowStochastic (copies K N) := fun g =>
  ⟨copies_nonneg g, by
    rw [Fintype.sum_prod_type]
    simp only [sum_copies_of_token hK multiples, (hK (g.map Prod.fst)).sum_eq_one]⟩

/-- The token of a copy is its class. The class of the next copied token depends only on the earlier
tokens, and its law is the row of the kernel itself. -/
theorem isClassKernel_copies [DecidableEq V] (hK : IsRowStochastic K)
    (multiples : ∀ g a, ∃ k : ℕ, K g a = k / N) : IsClassKernel Prod.fst (copies K N) K := by
  intro g
  funext a
  rw [← sum_copies_of_token hK multiples g a, pushMass, Fintype.sum_prod_type,
    Finset.sum_eq_single a (fun b _ ne => by simp [ne]) (by simp)]
  simp

/-- **Copies do not change the lower end.** For a question that does not ask for the copies the
lower end of the recursion for the copied kernel is that for the kernel itself. -/
theorem pairLow_copies (hK : IsRowStochastic K) (multiples : ∀ g a, ∃ k : ℕ, K g a = k / N)
    (c : List V → List V → ℝ) (n : ℕ) (g g' : List (V × Fin N)) :
    pairLow (fun g => {copies K N g}) (fun g => {copies K N g})
        (fun g g' => c (g.map Prod.fst) (g'.map Prod.fst)) n g g' =
      pairLow (fun g => {K g}) (fun g => {K g}) c n (g.map Prod.fst) (g'.map Prod.fst) := by
  classical
  exact pairLow_classes (isRowStochastic_copies hK multiples) (isClassKernel_copies hK multiples)
    c n g g'

/-- **Copies do not change the upper end.** -/
theorem pairHigh_copies (hK : IsRowStochastic K) (multiples : ∀ g a, ∃ k : ℕ, K g a = k / N)
    (c : List V → List V → ℝ) (n : ℕ) (g g' : List (V × Fin N)) :
    pairHigh (fun g => {copies K N g}) (fun g => {copies K N g})
        (fun g g' => c (g.map Prod.fst) (g'.map Prod.fst)) n g g' =
      pairHigh (fun g => {K g}) (fun g => {K g}) c n (g.map Prod.fst) (g'.map Prod.fst) := by
  classical
  exact pairHigh_classes (isRowStochastic_copies hK multiples) (isClassKernel_copies hK multiples)
    c n g g'

/-- **Copies make the recursion exact.** Let all probabilities of the kernel be multiples of
`1 / N`, and give the tokens equally likely copies. For every question that does not ask for the
copies the values that occur under samplers are exactly the numbers between the two ends of the
recursion for the kernel itself, for every number of steps. -/
theorem copiesMakeExact : CopiesMakeExact.{u} := by
  intro V _ _ K hK N multiples c m h h' len ne r
  have rows := isRowStochastic_copies hK multiples
  rw [← pairLow_copies hK multiples, ← pairHigh_copies hK multiples]
  constructor
  · rintro ⟨U, _, μ, f, _, sampler, rfl⟩
    exact pairMean_mem_Icc rows _ len sampler
  · exact equallyLikelyRangeAttained rows _ len ne (N := fun _ => N)
      (fun g _ _ x => copies_eq_zero_or g x) r

end WhichStep.Replay
