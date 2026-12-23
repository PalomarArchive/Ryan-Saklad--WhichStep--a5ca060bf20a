module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith

/-! # The answers of one noise to the laws of a grid

A law of the grid is given by a set `M` of tokens and an integer `x a` for every token of `M`. Its
weights are `exp (x a * h)`. One noise gives a token `A M x` for every such law, and the token
changes from `i` to `j` only if `j` gains on `i` (`StableAnswers`). This file is about one such
table `A`, without any probability.

Fix a token `o`. For every other token `a` count the numbers of the grid at which `a` still beats
`o` in a law on the two tokens (`gridWins`). These counts nearly decide all answers.

* `answer_eq_base_iff`: the answer is `o` exactly if no other token has won often enough.
* `duel_of_wins`: the counts of two other tokens say who beats whom, except at one number.
* `score_lt_of_answer`: the answer is the token with the best score, a function of the counts,
  unless two tokens tie (`IsUntied`).
* `duels_of_tie`: a tie means that one of the two tokens beats the other at one number of the grid
  but not two numbers below it.
-/

@[expose] public section

namespace WhichStep.Replay

open Finset

variable {V : Type*} [DecidableEq V]

/-- The numbers `x a` of the tokens in the nonempty set `M` differ by at most `2 * k`. -/
def FitsGrid (k : ℕ) (M : Finset V) (x : V → ℤ) : Prop :=
  M.Nonempty ∧ ∀ a ∈ M, ∀ b ∈ M, x a - x b ≤ 2 * k

/-- The answers of one noise to the laws of a grid. The answer for `M` lies in `M`, and it changes
from `i` to `j` only if the odds of `j` against `i` rise. -/
structure StableAnswers (k : ℕ) (A : Finset V → (V → ℤ) → V) : Prop where
  mem : ∀ {M x}, FitsGrid k M x → A M x ∈ M
  rise : ∀ {M x M' x' i j}, FitsGrid k M x → FitsGrid k M' x' → A M x = i → A M' x' = j → i ≠ j →
    i ∈ M' → j ∈ M → x j - x i < x' j - x' i

/-- The answer for the law on `i` and `j` with the log-odds `t` in favour of `i`. -/
def gridDuel (A : Finset V → (V → ℤ) → V) (i j : V) (t : ℤ) : V := A {i, j} (Pi.single i t)

/-- The number of `m ≤ 2 * k` such that `a ≠ o` beats `o` when `o` has the log-odds `m - k`. -/
def gridWins (A : Finset V → (V → ℤ) → V) (k : ℕ) (o a : V) : ℕ :=
  #{m ∈ range (2 * k + 1) | a ≠ o ∧ gridDuel A o a (((m : ℕ) : ℤ) - k) = a}

variable {A : Finset V → (V → ℤ) → V} {k : ℕ} {i j o a b : V} {s t : ℤ}

theorem fits_pair (ij : i ≠ j) (ht : |t| ≤ 2 * k) : FitsGrid k {i, j} (Pi.single i t) := by
  obtain ⟨lo, hi⟩ := abs_le.mp ht
  refine ⟨insert_nonempty _ _, fun a ha b hb => ?_⟩
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp [ij.symm] <;> omega

theorem StableAnswers.duel_mem (hA : StableAnswers k A) (ij : i ≠ j) (ht : |t| ≤ 2 * k) :
    gridDuel A i j t = i ∨ gridDuel A i j t = j := by
  simpa [gridDuel] using hA.mem (fits_pair ij ht)

/-- An answer beats every other token of its set in the law on the two tokens, at its own odds and
at all better ones. -/
theorem StableAnswers.duel_of_answer (hA : StableAnswers k A) {M : Finset V} {x : V → ℤ}
    (fit : FitsGrid k M x) (ha : A M x = i) (hj : j ∈ M) (ij : i ≠ j) (low : x i - x j ≤ t)
    (high : t ≤ 2 * k) : gridDuel A i j t = i := by
  have hi : i ∈ M := ha ▸ hA.mem fit
  have ht : |t| ≤ 2 * k := abs_le.mpr ⟨by linarith [fit.2 j hj i hi], high⟩
  refine (hA.duel_mem ij ht).resolve_right fun lose => ?_
  have := hA.rise fit (fits_pair ij ht) ha lose ij (by simp) hj
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne ij.symm] at this
  omega

/-- If each of two tokens beats the other, the sum of the two log-odds is positive. -/
theorem StableAnswers.duel_sum_pos (hA : StableAnswers k A) (ij : i ≠ j) (hs : |s| ≤ 2 * k)
    (ht : |t| ≤ 2 * k) (first : gridDuel A i j s = i) (second : gridDuel A j i t = j) :
    0 < s + t := by
  have := hA.rise (fits_pair ij hs) (fits_pair ij.symm ht) first second ij (by simp) (by simp)
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne ij, Pi.single_eq_of_ne ij.symm] at this
  omega

/-- If each of two tokens loses to the other, the sum of the two log-odds is negative. -/
theorem StableAnswers.duel_sum_neg (hA : StableAnswers k A) (ij : i ≠ j) (hs : |s| ≤ 2 * k)
    (ht : |t| ≤ 2 * k) (first : gridDuel A i j s = j) (second : gridDuel A j i t = i) :
    s + t < 0 := by
  have := hA.rise (fits_pair ij hs) (fits_pair ij.symm ht) first second ij.symm (by simp) (by simp)
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne ij, Pi.single_eq_of_ne ij.symm] at this
  omega

private theorem level_le {m : ℕ} (hm : m ≤ 2 * k) : |(m : ℤ) - k| ≤ 2 * k :=
  abs_le.mpr ⟨by omega, by omega⟩

/-- The numbers at which `a` beats `o` are the first `gridWins A k o a` ones. -/
theorem StableAnswers.lt_wins_iff (hA : StableAnswers k A) (oa : o ≠ a) {m : ℕ} (hm : m ≤ 2 * k) :
    m < gridWins A k o a ↔ gridDuel A o a ((m : ℤ) - k) = a := by
  have down {l m : ℕ} (hl : l ≤ m) (hm : m ≤ 2 * k) (h : gridDuel A o a ((m : ℤ) - k) = a) :
      gridDuel A o a ((l : ℤ) - k) = a := by
    refine (hA.duel_mem oa (level_le (hl.trans hm))).resolve_left fun lose => ?_
    have := hA.rise (fits_pair oa (level_le (hl.trans hm))) (fits_pair oa (level_le hm)) lose h oa
      (by simp) (by simp)
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne oa.symm] at this
    omega
  constructor
  · intro lt
    by_contra lose
    have sub : {l ∈ range (2 * k + 1) | a ≠ o ∧ gridDuel A o a (((l : ℕ) : ℤ) - k) = a} ⊆
        range m := by
      intro l hl
      rw [mem_filter, mem_range] at hl
      rw [mem_range]
      by_contra! le
      exact lose (down le (by omega) hl.2.2)
    have := card_le_card sub
    rw [card_range] at this
    exact absurd lt (not_lt.mpr this)
  · intro win
    have sub : range (m + 1) ⊆
        {l ∈ range (2 * k + 1) | a ≠ o ∧ gridDuel A o a (((l : ℕ) : ℤ) - k) = a} := by
      intro l hl
      rw [mem_range] at hl
      rw [mem_filter, mem_range]
      exact ⟨by omega, oa.symm, down (by omega) hm win⟩
    have := card_le_card sub
    rw [card_range] at this
    exact this

theorem StableAnswers.wins_le_iff (hA : StableAnswers k A) (oa : o ≠ a) {m : ℕ} (hm : m ≤ 2 * k) :
    gridWins A k o a ≤ m ↔ gridDuel A o a ((m : ℤ) - k) = o := by
  rw [← not_lt, hA.lt_wins_iff oa hm]
  constructor
  · exact (hA.duel_mem oa (level_le hm)).resolve_right
  · intro win lose
    exact oa (win.symm.trans lose)

/-- The counts of two tokens other than `o` say who beats whom, except at one number. -/
theorem StableAnswers.duel_of_wins (hA : StableAnswers k A) (oa : o ≠ a) (ob : o ≠ b) (ab : a ≠ b)
    (some : 1 ≤ gridWins A k o a) (few : gridWins A k o b ≤ 2 * k)
    (low : (gridWins A k o b : ℤ) - gridWins A k o a + 1 ≤ t) (high : t ≤ 2 * k) :
    gridDuel A a b t = a := by
  have most : gridWins A k o a ≤ 2 * k + 1 := (card_filter_le _ _).trans_eq (card_range _)
  let x : V → ℤ := fun c => if c = a then k - gridWins A k o a + 1 else
    if c = b then k - gridWins A k o b else 0
  have xa : x a = k - gridWins A k o a + 1 := by simp [x]
  have xb : x b = k - gridWins A k o b := by simp [x, ab.symm]
  have xo : x o = 0 := by simp [x, oa, ob]
  have fit : FitsGrid k {o, a, b} x := by
    refine ⟨insert_nonempty _ _, fun c hc d hd => ?_⟩
    simp only [mem_insert, mem_singleton] at hc hd
    rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
      simp only [xa, xb, xo] <;> omega
  have answer : A {o, a, b} x = a := by
    have h := hA.mem fit
    simp only [mem_insert, mem_singleton] at h
    rcases h with h | h | h
    · have win := (hA.lt_wins_iff oa (m := gridWins A k o a - 1) (by omega)).mp (by omega)
      have lose := hA.duel_of_answer fit h (j := a) (by simp) oa
        (t := ((gridWins A k o a - 1 : ℕ) : ℤ) - k) (by rw [xo, xa]; omega) (by omega)
      exact absurd (lose.symm.trans win) oa
    · exact h
    · have win := (hA.wins_le_iff ob few).mp le_rfl
      have lose := hA.duel_of_answer fit h (j := o) (by simp) ob.symm
        (t := (k : ℤ) - gridWins A k o b) (by rw [xo, xb]; omega) (by omega)
      have := hA.duel_sum_pos ob (level_le few) (abs_le.mpr ⟨by omega, by omega⟩) win lose
      omega
  exact hA.duel_of_answer fit answer (by simp) ab (by rw [xa, xb]; omega) high

/-! ### The answer to a law on all tokens -/

/-- The score of a token `j ≠ o` for the law `y` is twice the number of wins against `o` above the
number that it needs. The token `o` has the score `1`. -/
def gridScore (k : ℕ) (o : V) (y : V → ℤ) (N : V → ℕ) (j : V) : ℤ :=
  if j = o then 1 else 2 * (N j + y j - k)

/-- No two tokens that have beaten `o` at some number have equal scores for the law `y`. -/
def IsUntied (o : V) (y : V → ℤ) (N : V → ℕ) : Prop :=
  ∀ a b, a ≠ o → b ≠ o → a ≠ b → 1 ≤ N a → 1 ≤ N b → (N a : ℤ) + y a ≠ N b + y b

variable {y : V → ℤ}

/-- A tie between two tokens means that `a` beats `b` at one number and `b` beats `a` two numbers
below it. -/
theorem StableAnswers.duels_of_tie (hA : StableAnswers k A) (oa : o ≠ a) (ob : o ≠ b) (ab : a ≠ b)
    (someA : 1 ≤ gridWins A k o a) (someB : 1 ≤ gridWins A k o b)
    (fewA : gridWins A k o a ≤ 2 * k) (fewB : gridWins A k o b ≤ 2 * k)
    (tie : (gridWins A k o a : ℤ) + y a = gridWins A k o b + y b) :
    gridDuel A a b (y a - y b + 1) = a ∧ gridDuel A b a (y b - y a + 1) = b :=
  ⟨hA.duel_of_wins oa ob ab someA fewB (by omega) (by omega),
    hA.duel_of_wins ob oa ab.symm someB fewA (by omega) (by omega)⟩

variable [Fintype V]

omit [DecidableEq V] in
theorem fits_univ (o : V) (hy : ∀ a, |y a| ≤ k) : FitsGrid k univ y :=
  ⟨⟨o, mem_univ o⟩, fun a _ b _ => by
    have ha := abs_le.mp (hy a)
    have hb := abs_le.mp (hy b)
    omega⟩

/-- The answer is `o` exactly if every other token `a` has beaten `o` at most `k - y a` times. -/
theorem StableAnswers.answer_eq_base_iff (hA : StableAnswers k A) (y0 : y o = 0)
    (hy : ∀ a, |y a| ≤ k) :
    A univ y = o ↔ ∀ a, a ≠ o → (gridWins A k o a : ℤ) ≤ k - y a := by
  have fit := fits_univ o hy
  have level (a : V) : ∃ m : ℕ, (m : ℤ) = k - y a ∧ m ≤ 2 * k := by
    have ha := abs_le.mp (hy a)
    exact ⟨(k - y a).toNat, by omega, by omega⟩
  constructor
  · intro h a ha
    obtain ⟨m, hm, hm'⟩ := level a
    have := (hA.wins_le_iff ha.symm hm').mpr
      (hA.duel_of_answer fit h (mem_univ a) ha.symm (by rw [y0]; omega) (by omega))
    omega
  · intro h
    by_contra ne
    obtain ⟨m, hm, hm'⟩ := level (A univ y)
    have win := (hA.wins_le_iff (Ne.symm ne) hm').mp (by have := h _ ne; omega)
    have lose := hA.duel_of_answer fit rfl (mem_univ o) ne (t := y (A univ y)) (by rw [y0]; omega)
      (by omega)
    have := hA.duel_sum_pos (Ne.symm ne) (level_le hm') (abs_le.mpr ⟨by omega, by omega⟩) win lose
    omega

/-- Without ties, the answer has a better score than every other token. -/
theorem StableAnswers.score_lt_of_answer (hA : StableAnswers k A) (y0 : y o = 0)
    (hy : ∀ a, |y a| ≤ k) (few : ∀ a, a ≠ o → gridWins A k o a ≤ 2 * k)
    (untied : IsUntied o y (gridWins A k o)) {i j : V} (hi : A univ y = i) (ji : j ≠ i) :
    gridScore k o y (gridWins A k o) j < gridScore k o y (gridWins A k o) i := by
  have fit := fits_univ o hy
  by_cases io : i = o
  · subst io
    have := (hA.answer_eq_base_iff y0 hy).mp hi j ji
    rw [gridScore, gridScore, ite_eq_right ji, ite_eq_left rfl]
    omega
  have hyi := abs_le.mp (hy i)
  -- the answer has beaten `o` often enough
  have often : (k : ℤ) - y i < gridWins A k o i := by
    by_contra! le
    have win := (hA.wins_le_iff (Ne.symm io) (m := (k - y i).toNat) (by omega)).mp (by omega)
    have lose := hA.duel_of_answer fit hi (mem_univ o) io (t := y i) (by rw [y0]; omega) (by omega)
    have := hA.duel_sum_pos (Ne.symm io) (level_le (by omega)) (abs_le.mpr ⟨by omega, by omega⟩)
      win lose
    omega
  by_cases jo : j = o
  · subst jo
    rw [gridScore, gridScore, ite_eq_left rfl, ite_eq_right io]
    omega
  have hyj := abs_le.mp (hy j)
  rw [gridScore, gridScore, ite_eq_right jo, ite_eq_right io]
  by_contra! le
  have ne := untied i j io jo ji.symm (by omega) (by omega)
  have win := hA.duel_of_wins (Ne.symm jo) (Ne.symm io) ji (by omega) (few i io) le_rfl
    (by have := few j jo; omega)
  have back := hA.duel_of_answer fit hi (mem_univ j) ji.symm le_rfl (by omega)
  have := hA.duel_sum_pos ji.symm (abs_le.mpr ⟨by omega, by omega⟩)
    (abs_le.mpr ⟨by have := few j jo; omega, by have := few j jo; omega⟩) back win
  omega

end WhichStep.Replay
