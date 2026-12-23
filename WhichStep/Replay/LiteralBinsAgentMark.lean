module

public import WhichStep.Replay.FewTokensMark
public import WhichStep.Replay.LiteralBinsAgentCounts

/-! # Reading the two marks for an item and a bin

The first mark is false just at the number encoding the run. At this number the replay
reads the original item and its two bits. Thus the two marks have zero cost exactly for
compatible claims.
-/

@[expose] public section

namespace WhichStep.Replay.LiteralBins

open Basic.Reductions.ThreeColouring (Clause Literal)

variable {n : ℕ} {cs : List Clause}

private theorem bin_eq_literal (y : Fin n × Bool) (l : Literal) :
    bin y = literal l ↔ (y.2, y.1.val) = l := by
  obtain ⟨v, b⟩ := y
  obtain ⟨s, w⟩ := l
  cases b <;> cases s <;> simp [bin, literal] <;> omega

/-- Decoding the two low bits and the sign of the bin gives the condition on claims. -/
theorem fitsNumber_iff (x : ℕ) (c i : Bool) (y : Fin n × Bool) (j : Bool) :
    fitsNumber n cs (4 * x + 2 * c.toNat + i.toNat) (bin y) j.toNat = true ↔
      Fits cs x c i y j := by
  let r := 4 * x + 2 * c.toNat + i.toNat
  have hc := c.toNat_le
  have hi := i.toNat_le
  have hy := y.2.toNat_le
  have itemEq : r / 4 = x := by dsimp [r]; omega
  have first : (r / 2 % 2 == 1) = c := by
    dsimp [r]
    cases c <;> simp <;> omega
  have second : (r % 2 == 1) = i := by
    dsimp [r]
    cases i <;> simp <;> omega
  have bit : (j.toNat == 1) = j := by cases j <;> rfl
  have v : bin y / 2 = y.1.val := by unfold bin; omega
  have sign : (bin y % 2 == 1) = y.2 := by
    unfold bin
    cases y.2 <;> simp
  change fitsNumber n cs r (bin y) j.toNat = true ↔ _
  simp only [fitsNumber, itemEq, first, second, bit, v, sign, Fits]
  split_ifs <;> simp [bin_eq_literal, or_assoc]

/-- The run leaves just its own index unmarked. The replay marks this index precisely
when its bin and bit are incompatible with the run. -/
theorem mark_zero (x : ℕ) (hx : x ≤ n + cs.length) (c i : Bool) (y : Fin n × Bool)
    (j : Bool) :
    markClash (N := size n cs)
      (fun (h : List (Fin (size n cs))) r => mark n cs (h.map Fin.val) r)
      [name n cs 0, name n cs x, name n cs c.toNat, name n cs i.toNat]
      [name n cs 1, name n cs (bin y), name n cs 0, name n cs j.toNat] = 0 ↔
      Fits cs x c i y j := by
  have small : x < size n cs := by unfold size; omega
  let k := 4 * x + 2 * c.toNat + i.toNat
  have lt : k < size n cs := by
    have := i.toNat_le
    have := c.toNat_le
    unfold size
    dsimp [k]
    omega
  rw [markClash, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [List.map_cons, List.map_nil, name_zero, name_one, name_bit, name_bin, name_val small]
  change (∀ r : Fin (size n cs), r ∈ Finset.univ →
    ¬((r.val != k) = false ∧ (!fitsNumber n cs r.val (bin y) j.toNat) = true)) ↔ _
  rw [← fitsNumber_iff]
  constructor
  · intro h
    simpa [k] using h ⟨k, lt⟩ (Finset.mem_univ _)
  · rintro fits r _ ⟨eq, bad⟩
    have e : r.val = k := by simpa using eq
    rw [e, show fitsNumber n cs k (bin y) j.toNat = true from fits] at bad
    contradiction

end WhichStep.Replay.LiteralBins
