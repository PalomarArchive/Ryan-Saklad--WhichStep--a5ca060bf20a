module

public import WhichStep.Replay.FewTokensTable
public import WhichStep.Replay.LiteralBinsAgentCounts
public import WhichStep.Replay.RenamedTokens

/-! # The probability rows of the agent for literal bins

The initial step draws a bit. The run then draws an item, a bit and a bit. The replay
draws a bin, a blank and a bit. The two remaining steps check the claims.
-/

@[expose] public section

namespace WhichStep.Replay.LiteralBins

open scoped Finset
open Basic.Reductions.ThreeColouring (Clause)
open Basic.Probability (pushMass uniformVec pushMass_uniformVec_apply)

/-- The six-token agent. The question replaces the first token, zero, by one. -/
def table (n : ℕ) (cs : List Clause) : AgentTable :=
  fewTable (size n cs) (denom n cs) (size n cs) (parts n cs) (mark n cs)

/-- The kernel of the table on the alphabet of the claims. -/
noncomputable abbrev claims (n : ℕ) (cs : List Clause) :
    Basic.Sequence.TokenKernel (Fin (size n cs)) :=
  (table n cs).kernel

variable {n : ℕ} {cs : List Clause}

theorem size_pos (n : ℕ) (cs : List Clause) : 0 < size n cs :=
  lt_of_lt_of_le (by decide : 0 < 2) (two_le_size n cs)

theorem denom_pos (cs : List Clause) (hn : 0 < n) : 0 < denom n cs := by
  unfold denom
  positivity

theorem kernel (h : List (Fin (size n cs))) (short : h.length < 4) (a : Fin (size n cs)) :
    claims n cs h a = (parts n cs (h.map Fin.val) a : ℝ) / denom n cs :=
  fewTable_kernel (T := size n cs) (D := denom n cs) (parts := parts n cs) (mark := mark n cs)
    (size_pos _ _) h short a

private theorem coin_row (hn : 0 < n) (a : Fin (size n cs)) :
    ((if a.val < 2 then n * (cs.length + 1) else 0 : ℕ) : ℝ) / denom n cs =
      pushMass (fun b : Bool => name n cs b.toNat) (uniformVec Bool) a := by
  refine ite_div_eq_pushMass_uniformVec ?_ (denom_pos cs hn) ?_ ?_
  · intro b c eq
    cases b <;> cases c <;> simp [Fin.ext_iff] at eq ⊢
  · rw [Fintype.card_bool, denom]
    ring
  · simp only [Bool.exists_bool, Fin.ext_iff, name_bit, Bool.toNat_false, Bool.toNat_true]
    omega

private theorem blank_row (hn : 0 < n) (a : Fin (size n cs)) :
    ((if a.val = 0 then denom n cs else 0 : ℕ) : ℝ) / denom n cs =
      (Pi.single (name n cs 0) 1 : Fin (size n cs) → ℝ) a := by
  apply ite_div_eq_single (denom_pos cs hn)
  simp [Fin.ext_iff]

theorem start_row (hn : 0 < n) :
    claims n cs [] =
      pushMass (fun b : Bool => name n cs b.toNat) (uniformVec Bool) := by
  funext a
  rw [kernel _ (by simp)]
  exact coin_row hn a

theorem run_entry (a : Fin (size n cs)) :
    claims n cs [name n cs 0] a =
      (itemPart n cs.length a : ℝ) / denom n cs := by
  rw [kernel _ (by simp)]
  simp [parts, List.getD]

theorem run_row (hn : 0 < n) :
    claims n cs [name n cs 0] =
      pushMass (fun z : Ball n cs.length => name n cs (item z)) (uniformVec _) := by
  funext a
  rw [run_entry, pushMass_uniformVec_apply, item_count hn]
  simp [Ball, denom, mul_comm n 2]

theorem replay_row (hn : 0 < n) :
    claims n cs [name n cs 1] =
      pushMass (fun y : Fin n × Bool => name n cs (bin y)) (uniformVec _) := by
  funext a
  rw [kernel _ (by simp), pushMass_uniformVec_apply, bin_count]
  simp [parts, List.getD, denom]
  split <;> simp
  field_simp

theorem other_row (hn : 0 < n) (a : Fin (size n cs))
    (h0 : a ≠ name n cs 0) (h1 : a ≠ name n cs 1) :
    claims n cs [a] = Pi.single (name n cs 0) 1 := by
  funext b
  rw [kernel _ (by simp), ← blank_row hn]
  simp only [Ne, Fin.ext_iff, name_zero, name_one] at h0 h1
  simp [parts, List.getD, h0, h1]

theorem second_row (hn : 0 < n) (x : Fin (size n cs)) :
    claims n cs [name n cs 0, x] =
      pushMass (fun b : Bool => name n cs b.toNat) (uniformVec Bool) := by
  funext a
  rw [kernel _ (by simp), ← coin_row hn]
  simp [parts, List.getD]

theorem fixed_row (hn : 0 < n) (a x : Fin (size n cs)) (ne : a ≠ name n cs 0) :
    claims n cs [a, x] = Pi.single (name n cs 0) 1 := by
  funext b
  rw [kernel _ (by simp), ← blank_row hn]
  simp only [Ne, Fin.ext_iff, name_zero] at ne
  simp [parts, List.getD, ne]

theorem third_row (hn : 0 < n) (a x b : Fin (size n cs)) :
    claims n cs [a, x, b] =
      pushMass (fun b : Bool => name n cs b.toNat) (uniformVec Bool) := by
  funext z
  rw [kernel _ (by simp)]
  exact coin_row hn z

theorem variable_mass (hn : 0 < n) (v : Fin n) :
    claims n cs [name n cs 0] (name n cs v.val) = 1 / ((n : ℝ) * 2) := by
  rw [run_entry, name_val (by unfold size; omega)]
  simp only [itemPart, v.isLt, ite_true, denom, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp

theorem clause_mass (hn : 0 < n) (t : Fin cs.length) :
    0 < claims n cs [name n cs 0] (name n cs (n + t.val)) := by
  rw [run_entry, name_val (by unfold size; omega)]
  simp only [itemPart, ite_eq_right (show ¬n + t.val < n by omega),
    ite_eq_left (show n + t.val < n + cs.length by omega), Nat.cast_one]
  exact one_div_pos.mpr (by exact_mod_cast denom_pos cs hn)

end WhichStep.Replay.LiteralBins
