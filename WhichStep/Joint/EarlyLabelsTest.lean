module

public import WhichStep.Joint.EarlyLabelsProgram
public import WhichStep.Joint.EarlyLabelsTestStatement
public import WhichStep.Replay.StateElimination

/-! # Integer arithmetic for the feasibility of guessed lists -/

@[expose] public section

namespace WhichStep.Joint.EarlyLabels

open Replay
open EarlySlots Matrix Finset
open scoped Classical

set_option synthInstance.maxSize 512

private def Scaled (D : ℕ) (x : ℝ) := ∃ k : ℕ, (D : ℝ) * x = k

private def Entry (D C : ℕ) (x : ℝ) := ∃ z : ℤ, |z| ≤ (C : ℤ) ∧ (D : ℝ) * x = z

variable {D C : ℕ} {x y : ℝ}

private theorem Scaled.frac {j : ℕ} (hj : 0 < j) (h : j ∣ D) (a : ℕ) :
    Scaled D ((a : ℝ) / j) := by
  obtain ⟨r, rfl⟩ := h
  refine ⟨r * a, ?_⟩
  push_cast
  field_simp

private theorem Scaled.add (hx : Scaled D x) (hy : Scaled D y) : Scaled D (x + y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact ⟨a + b, by rw [mul_add, ha, hb, Nat.cast_add]⟩

private theorem Scaled.min (hx : Scaled D x) (hy : Scaled D y) : Scaled D (_root_.Min.min x y) := by
  rcases min_choice x y with e | e
  · exact e.symm ▸ hx
  exact e.symm ▸ hy

private theorem Scaled.bound (hx : Scaled D x) {B : ℕ} (h : x ≤ B) (hc : B * D ≤ C) :
    Entry D C x := by
  obtain ⟨a, ha⟩ := hx
  have le : (a : ℝ) ≤ (C : ℝ) := by
    rw [← ha]
    exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg D)).trans
      (by rw [mul_comm]; exact_mod_cast hc)
  exact ⟨a, by simpa using le, by simpa using ha⟩

private theorem Entry.neg (h : Entry D C x) : Entry D C (-x) := by
  obtain ⟨z, hz, eq⟩ := h
  exact ⟨-z, by simpa using hz, by simp [eq]⟩

private theorem Entry.zero : Entry D C 0 := ⟨0, by simp, by simp⟩

private theorem Entry.one (h : D ≤ C) : Entry D C 1 := ⟨D, by simpa using h, by simp⟩

private theorem Entry.read (h : Entry D C x) :
    |⌊(D : ℝ) * x⌋| ≤ (C : ℤ) ∧ (D : ℝ) * x = (⌊(D : ℝ) * x⌋ : ℤ) := by
  obtain ⟨z, hz, eq⟩ := h
  simp [eq, hz]

private theorem depthTest {I Y A : Type} [Fintype I] [Fintype Y] [Fintype A]
    [DecidableEq A] [DecidableEq Y]
    (t : A → ℝ) (s : ℝ) (use : I → Prop) (read : I → A → Y) (b : I → Finset Y → ℝ)
    (hD : 0 < D) (hC : D ≤ C)
    (lo : ∀ a, Entry D C (t a)) (hi : ∀ a, Entry D C (t a + s))
    (avail : ∀ i, use i → ∀ S, Entry D C (b i S)) :
    let P := depthProgram t s use read b
    let result := integerTest D P
    let d := Fintype.card A
    (P.IsSolvable ↔ result.value = true) ∧
      result.steps ≤ StateElimination.work d (2 + 3 * d + Fintype.card I * 2 ^ Fintype.card Y) ∧
      result.largest.size ≤ (C.size + 1) * 2 ^ d := by
  intro P result d
  let R := Unit ⊕ Unit ⊕ DepthInequality I Y A ⊕ A
  have rows (i : R) (j) : Entry D C (P.inequalityRows i j) := by
    rcases i with (_ | _ | (x | x | ⟨i, S⟩) | a)
    · exact Entry.one hC
    · exact (Entry.one hC).neg
    · change Entry D C (@ite ℝ (x = j) (Classical.propDecidable _) (-1) 0)
      split
      · exact (Entry.one hC).neg
      exact Entry.zero
    · change Entry D C (@ite ℝ (x = j) (Classical.propDecidable _) 1 0)
      split
      · exact Entry.one hC
      exact Entry.zero
    · change Entry D C (if use i ∧ read i j ∈ S then 1 else 0)
      split
      · exact Entry.one hC
      exact Entry.zero
    · change Entry D C (-(1 : Matrix A A ℝ) a j)
      rw [Matrix.one_apply]
      split
      · exact (Entry.one hC).neg
      exact Entry.zero.neg
  have rhs (i : R) : Entry D C (P.inequalityRhs i) := by
    rcases i with (_ | _ | (x | x | ⟨i, S⟩) | a)
    · exact Entry.one hC
    · exact (Entry.one hC).neg
    · exact (lo x).neg
    · exact hi x
    · change Entry D C (if use i then b i S else 0)
      split
      next h => exact avail i h S
      exact Entry.zero
    exact Entry.zero
  let Z := Matrix.of fun i j => ⌊(D : ℝ) * P.inequalityRows i j⌋
  let v := fun i => ⌊(D : ℝ) * P.inequalityRhs i⌋
  have presents : StateElimination.Presents P D Z v :=
    ⟨fun i j => (rows i j).read.2, fun i => (rhs i).read.2⟩
  refine ⟨StateElimination.solvable_iff hD presents, ?_, ?_⟩
  · have count : Fintype.card R = 2 + 3 * d + Fintype.card I * 2 ^ Fintype.card Y := by
      simp [R, d, Fintype.card_finset]
      omega
    rw [← count]
    exact StateElimination.solve_steps Z v
  have h := StateElimination.solve_size Z v
    (fun i j => (rows i j).read.1) (fun i => (rhs i).read.1)
  rw [Int.toNat_natCast] at h
  exact h

private theorem supply_entry {X L Y : Type} [Fintype X] (b : X → ℝ)
    (code : X → L → Y) (list : Y → L) (forced : X → Option L) {τ : ℝ}
    (hb : ∀ x, Scaled D (b x)) (hu : ∀ x, b x ≤ 1) (ht : Scaled D τ)
    (hc : Fintype.card X * D ≤ C) (S : Finset Y) :
    Entry D C (supply b code list forced τ S) := by
  let A := Basic.Testing.relationImage (accepts code list forced) S
  have terms (x) : Scaled D (limit b forced τ x) ∧ limit b forced τ x ≤ 1 := by
    unfold limit
    split
    · exact ⟨(hb x).min ht, (min_le_left _ _).trans (hu x)⟩
    exact ⟨hb x, hu x⟩
  choose k scaled using fun x => (terms x).1
  have integral : Scaled D (supply b code list forced τ S) :=
    ⟨∑ x ∈ A, k x, by simp [supply, A, mul_sum, scaled]⟩
  refine integral.bound ?_ hc
  calc
    _ ≤ ∑ _x ∈ A, (1 : ℝ) := sum_le_sum fun x _ => (terms x).2
    _ ≤ Fintype.card X := by simpa using card_le_univ A

theorem guessTests : GuessTests := by
  intro V _ T m M N Q F R K hK P hs freq hQ hR a pen g d rows C
  choose k pos up frac using exists_answerCap_eq_div hK hs freq
  let D := fun j : ↥P.depths => k j.val * Q * R
  let τ := (a : ℝ) / R
  let Y := Label m M N ↥P.special
  let U := ↥P.sites → Y
  let t (j : ↥P.depths) (z : U) := ((g.2.2 j z).val : ℝ) / Q
  let read (i : ↥P.sites) (z : U) := z i
  let code := encode P.tag pen
  let forced := fun i => prefixSchedule (P.tag i) (pen i) (cap K P i) (g.2.1 i)
  let available := fun i => supply (cap K P i) (code i) Prod.fst (forced i) τ
  have valid (j : ↥P.depths) :
      let L := guessProgram K P pen g j
      let r := integerTest (D j) L
      0 < D j ∧ D j ≤ F * Q * R ∧ (L.IsSolvable ↔ r.value = true) ∧
        r.steps ≤ StateElimination.work d rows ∧ r.largest.size ≤ (C.size + 1) * 2 ^ d := by
    have hp : 0 < D j := Nat.mul_pos (Nat.mul_pos (pos _) hQ) hR
    have le : D j ≤ F * Q * R := Nat.mul_le_mul_right R (Nat.mul_le_mul_right Q (up _))
    have big : 2 * D j ≤ C := Nat.mul_le_mul (Nat.le_add_left _ _) le
    have hc : D j ≤ C := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans big
    have hQd : Q ∣ D j := dvd_mul_of_dvd_left (dvd_mul_left Q _) R
    have q1 : Scaled (D j) (1 / (Q : ℝ)) := by simpa using Scaled.frac hQ hQd 1
    have q2 : 1 / (Q : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast hQ
    have lower (z) : Scaled (D j) (t j z) := Scaled.frac hQ hQd _
    have bound (z) : t j z ≤ 1 := by
      unfold t
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.lt_succ_iff.mp (g.2.2 j z).2
    have lo (z) : Entry (D j) C (t j z) :=
      (lower z).bound (B := 1) (by simpa using bound z) (by simpa using hc)
    have hi (z) : Entry (D j) C (t j z + 1 / Q) :=
      ((lower z).add q1).bound (by push_cast; linarith [bound z]) big
    have avail (i) (hi : P.depth i = j) (S) : Entry (D j) C (available i S) := by
      have div : k i.val.1 ∣ D j := by
        rw [← hi]
        exact dvd_mul_of_dvd_left (dvd_mul_right _ _) R
      have hb (x) : Scaled (D j) (cap K P i x) := by
        unfold cap
        refine Scaled.min ⟨D j, by simp⟩ ?_
        obtain ⟨z, eq⟩ := frac i.val.1 (i.val.2, x)
        rw [eq]
        exact Scaled.frac (pos _) div z
      exact supply_entry (cap K P i) (code i) Prod.fst (forced i) hb
        (fun _ => min_le_left _ _) (Scaled.frac hR (dvd_mul_left _ _) a)
        (Nat.mul_le_mul (Nat.le_add_right _ _) le) S
    have test := depthTest (t j) (1 / Q) (fun i => P.depth i = j)
      read available hp hc lo hi avail
    rw [Fintype.card_coe] at test
    exact ⟨hp, le, test⟩
  refine ⟨D, ?_, fun j => ⟨(valid j).1, (valid j).2.1, (valid j).2.2.2⟩⟩
  rw [guessPrograms hK P hs (by positivity)]
  exact forall_congr' fun j => (valid j).2.2.1

end WhichStep.Joint.EarlyLabels
