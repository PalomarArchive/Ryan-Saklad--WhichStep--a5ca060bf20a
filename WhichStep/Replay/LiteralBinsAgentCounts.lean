module

public import WhichStep.Replay.LiteralBins
public import WhichStep.Replay.LiteralBinsAgentData

/-! # Sizes of the fibres in the allocation of literal bins

The two signs and the variable number determine the bin. The item distribution has one
bin per variable and one slot per clause. All other slots have the same filler item.
-/

@[expose] public section

namespace WhichStep.Replay.LiteralBins

open scoped Finset
open Basic.Reductions.ThreeColouring (Clause)

/-- The alphabet has room for the two possible answers to the last test. -/
theorem two_le_size (n : ℕ) (cs : List Clause) : 2 ≤ size n cs := by
  unfold size
  omega

/-- The natural number `x` as a token. All used numbers lie in the first period. -/
def name (n : ℕ) (cs : List Clause) (x : ℕ) : Fin (size n cs) :=
  ⟨x % size n cs, Nat.mod_lt _ (lt_of_lt_of_le (by decide : 0 < 2) (two_le_size _ _))⟩

variable {n : ℕ} {cs : List Clause}

theorem name_val {x : ℕ} (h : x < size n cs) : (name n cs x : ℕ) = x :=
  Nat.mod_eq_of_lt h

@[simp] theorem name_zero : (name n cs 0 : ℕ) = 0 :=
  name_val (lt_of_lt_of_le (by decide : 0 < 2) (two_le_size _ _))

@[simp] theorem name_one : (name n cs 1 : ℕ) = 1 :=
  name_val (two_le_size _ _)

@[simp] theorem name_bit (b : Bool) : (name n cs b.toNat : ℕ) = b.toNat := by
  cases b <;> simp

theorem name_item (z : Ball n cs.length) : (name n cs (item z) : ℕ) = item z :=
  name_val (by have := item_le z; unfold size; omega)

theorem name_bin (y : Fin n × Bool) : (name n cs (bin y) : ℕ) = bin y :=
  name_val (by have := bin_lt y; unfold size; omega)

/-- Every number below twice the number of variables occurs as one bin number. -/
theorem bin_count (a : Fin (size n cs)) :
    #{y : Fin n × Bool | name n cs (bin y) = a} = if a.val < 2 * n then 1 else 0 := by
  simp only [Fin.ext_iff, name_bin]
  by_cases lt : a.val < 2 * n
  · let y : Fin n × Bool := (⟨a.val / 2, by omega⟩, decide (a.val % 2 = 1))
    have e : bin y = a.val := by
      by_cases h : a.val % 2 = 1 <;> simp [bin, y, h] <;> omega
    have eq : ({z : Fin n × Bool | bin z = a.val} : Finset _) = ({y} : Finset (Fin n × Bool)) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => bin_inj (h.trans e.symm), fun h => h.symm ▸ e⟩
    rw [eq, Finset.card_singleton, ite_eq_left lt]
  · rw [ite_eq_right lt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _ hz
    exact lt (hz ▸ bin_lt z)

private theorem filler_count (hn : 0 < n) (k : ℕ) :
    #{z : Ball n k | item z = n + k} = n * (k + 1) - k := by
  let S : Finset (Ball n k) := {z | z.1.2 = true}
  let slot : Fin k → Ball n k := fun j => ((⟨0, hn⟩, true), j.castSucc)
  have card : S.card = n * (k + 1) := by
    have e : S = (Finset.univ : Finset (Fin n × Fin (k + 1))).image
        (fun p => ((p.1, true), p.2)) := by
      ext ⟨⟨v, b⟩, j⟩
      cases b <;> simp [S]
    rw [e, Finset.card_image_of_injective _ (by
      rintro ⟨v, j⟩ ⟨w, i⟩ eq
      simpa using eq)]
    simp
  have eq : ({z : Ball n k | item z = n + k} : Finset _) = S \ Finset.univ.image slot := by
    ext ⟨⟨v, b⟩, j⟩
    have taken : (∃ i : Fin k, slot i = ((v, b), j)) ↔
        v.val = 0 ∧ b = true ∧ j.val < k := by
      constructor
      · rintro ⟨i, e⟩
        simp only [slot, Prod.mk.injEq] at e
        rcases e with ⟨⟨rfl, rfl⟩, rfl⟩
        exact ⟨rfl, rfl, i.isLt⟩
      · rintro ⟨h, rfl, lt⟩
        exact ⟨⟨j, lt⟩, Prod.ext (Prod.ext (Fin.ext h.symm) rfl) (Fin.ext rfl)⟩
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ,
      true_and, S, taken]
    cases b <;> simp [item] <;> omega
  have sub : Finset.univ.image slot ⊆ S := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    simp [S, slot]
  rw [eq, Finset.card_sdiff_of_subset sub, card, Finset.card_image_of_injective _
    (by intro i j h; exact Fin.ext (congrArg (fun z : Ball n k => z.2.val) h))]
  simp

/-- The number of slots assigned to an item is its numerator. -/
theorem item_count (hn : 0 < n) (a : Fin (size n cs)) :
    #{z : Ball n cs.length | name n cs (item z) = a} = itemPart n cs.length a := by
  simp only [Fin.ext_iff, name_item]
  unfold itemPart
  split_ifs with ha ha' fill
  · let v : Fin n := ⟨a.val, ha⟩
    have e : ({z : Ball n cs.length | item z = a.val} : Finset _) =
        (Finset.univ : Finset (Fin (cs.length + 1))).image (fun j => ((v, false), j)) := by
      ext ⟨⟨w, b⟩, j⟩
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Prod.mk.injEq, exists_and_left, exists_eq, and_true]
      cases b <;> simp [item, v, Fin.ext_iff] <;> (try split_ifs) <;> omega
    rw [e, Finset.card_image_of_injective _ (by intro i j h; simpa using h)]
    simp
  · let j : Fin (cs.length + 1) := ⟨a.val - n, by omega⟩
    have e : ({z : Ball n cs.length | item z = a.val} : Finset _) =
        ({((⟨0, hn⟩, true), j)} : Finset (Ball n cs.length)) := by
      ext ⟨⟨w, b⟩, i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Prod.mk.injEq]
      cases b <;> simp [item, j, Fin.ext_iff] <;> (try split_ifs) <;> omega
    rw [e, Finset.card_singleton]
  · rw [fill, filler_count hn]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _ hz
    have := item_le z
    omega

end WhichStep.Replay.LiteralBins
