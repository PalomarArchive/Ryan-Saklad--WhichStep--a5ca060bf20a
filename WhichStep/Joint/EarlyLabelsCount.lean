module

public import WhichStep.Joint.EarlyLabelsGuess
public import WhichStep.Joint.EarlyPrefix
public import WhichStep.Joint.PassGrid

/-! # A bound on all guesses independent of the ordinary answer alphabet -/

@[expose] public section

namespace WhichStep.Joint.EarlyLabels

open EarlySlots EarlyComponents PassGrid
open scoped Classical

set_option synthInstance.maxSize 4096

/-- For at most `s` possible schedules, `n` sites including the root, and heavy prefixes
of length at most `k`, count the root list, tables of site schedules and rounded tuple
probabilities. The penalty and probability grids have `N+1` and `Q+1` levels. -/
def guessBound (s n N Q k : ℕ) : ℕ :=
  s * ((s ^ n * ((k + 1) * s ^ k) ^ ((N + 1) ^ s)) ^ n *
    (Q + 1) ^ (n * (s * (N + 1) * n) ^ n))

variable {V : Type} [Fintype V] {T : ℕ}

/-- Padded searches may use any upper bound on the number of lists. No multiplicative
factor for the number of ordinary answers occurs, even at a site with many answers. -/
theorem guess_card_of_lists (m M N Q : ℕ) (τ : ℝ) (P : CutTree V T) {s : ℕ}
    (hs : Fintype.card (Grid m) ^ M ≤ s) :
    Fintype.card (Guess m M N Q τ P) ≤ guessBound s (P.sites.card + 1) N Q ⌊1 / τ⌋₊ := by
  let n := P.sites.card + 1
  have small : Fintype.card ↥P.sites ≤ n := by simp [n]
  have few : Fintype.card ↥P.special ≤ P.sites.card := by simpa using P.special_bound
  have depth : Fintype.card ↥P.depths ≤ n := by
    simpa [n] using P.depth_bound.trans (Nat.le_succ _)
  have grid : Nonempty (Grid m) := ⟨⟨fun _ => 0, monotone_const⟩⟩
  have spos : 0 < s := lt_of_lt_of_le (pow_pos Fintype.card_pos _) hs
  have tuple : Fintype.card (↥P.sites → Label m M N ↥P.special) ≤
      (s * (N + 1) * n) ^ n := by
    rw [Fintype.card_fun, label_card]
    refine le_trans ?_ (Nat.pow_le_pow_right (by unfold n; positivity) small)
    exact Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul_right _ hs)
      (Nat.add_le_add_right few 1)) _
  have counts := card_tupleGuesses (D := ↥P.depths)
    (T := fun _ => ↥P.sites → Label m M N ↥P.special) (fun _ => tuple) Q
  unfold Guess guessBound
  rw [Fintype.card_prod, Fintype.card_prod, card_prefixGuesses]
  refine Nat.mul_le_mul (by simpa using hs) (Nat.mul_le_mul ?_ ?_)
  · simp only [Fintype.card_fin, Fintype.card_fun]
    refine le_trans ?_ (Nat.pow_le_pow_right (by positivity) small)
    refine Nat.pow_le_pow_left (Nat.mul_le_mul ?_ ?_) _
    · exact (Nat.pow_le_pow_left hs _).trans
        (Nat.pow_le_pow_right spos (few.trans (Nat.le_succ _)))
    · refine (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)) _).trans ?_
      exact Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (Nat.succ_pos N) hs)
  · exact counts.trans (Nat.pow_le_pow_right (Nat.succ_pos Q) (Nat.mul_le_mul_right _ depth))

/-- A parameter-only bound using the `4^m` bound for monotone grids. -/
theorem guess_card_pow (m M N Q : ℕ) (τ : ℝ) (P : CutTree V T) :
    Fintype.card (Guess m M N Q τ P) ≤
      guessBound ((4 ^ m) ^ M) (P.sites.card + 1) N Q ⌊1 / τ⌋₊ :=
  guess_card_of_lists m M N Q τ P (Nat.pow_le_pow_left (PassGrid.card_le m) M)

open Basic.Sequence

variable {m M N Q : ℕ} {τ : ℝ} {K : TokenKernel V} {P : CutTree V T}
  {d : Group V T → (Fin M → Grid m) → ℝ}
  {pen : ↥P.sites → V → (Fin M → Grid m) → Fin (N + 1)}

/-- Feasibility selects a subset of the scores of the finite padded guesses. -/
theorem guessScores_finite : (guessScores K P d pen Q τ).Finite := by
  refine (Set.finite_range (fun g : Guess m M N Q τ P => value P d g)).subset ?_
  rintro v ⟨g, _, eq⟩
  exact ⟨g, eq⟩

/-- One feasible guess suffices to ensure that some guess attains the minimum. -/
theorem guessScores_min (h : (guessScores K P d pen Q τ).Nonempty) :
    ∃ v, IsLeast (guessScores K P d pen Q τ) v := by
  obtain ⟨v, hv, low⟩ := guessScores_finite.isCompact.exists_isMinOn h continuous_id.continuousOn
  exact ⟨v, hv, low⟩

end WhichStep.Joint.EarlyLabels
