module

public import WhichStep.Joint.EarlySlotsHallScan
public import WhichStep.Joint.PassHallPrepare

/-! # Arithmetic work and bit lengths for one complete penalty calculation

Starting from the indexed coverage bits, compute the projected answer capacities,
then count empirical slots and combine both bounds for each threshold. The cost
includes filling the new table at every threshold as well as solving the systems.
-/

@[expose] public section

namespace WhichStep.Joint.EarlySlots

open Replay Basic.Sequence Replay.Counted Finset
open Basic.Coding (writeBinary)

variable {E : Type} [DecidableEq E] {M N α B : ℕ} {cap : Finset E → ℕ}

/-- Read the schedule and the subset membership table once per slot. -/
def readSlot (σ : Fin M → E) (S : Finset E) (i : Fin M) : Counted ℕ := do
  let e ← look (σ i)
  let hit ← look (decide (e ∈ S))
  Counted.number (if hit then 1 else 0)

/-- Combine the available and empirical bounds after clearing denominators. -/
def prepareCut (α : ℕ) (cap : Finset E → ℕ) (σ : Fin M → E) (N j : ℕ)
    (S : Finset E) : Counted ℕ := do
  let n ← total (readSlot σ S)
  let a ← Counted.number (cap S * M)
  let b ← Counted.number (a * N)
  let c ← Counted.number (n * N)
  let d ← Counted.number (j * M)
  let s ← Counted.number (c + d)
  let r ← Counted.number (α * s)
  Counted.number (min b r)

theorem prepareCut_spec (hM : 0 < M) (hN : 0 < N) (hα : 0 < α)
    (small : α ≤ B) (bound : ∀ S, cap S ≤ B) (σ : Fin M → E) {j : ℕ} (hj : j ≤ N)
    (S : Finset E) :
    (prepareCut α cap σ N j S).value = chargeCap α cap σ N j S ∧
    (prepareCut α cap σ N j S).steps = 4 * M + 7 ∧
    (prepareCut α cap σ N j S).largest ≤ 2 * (B * M * N) := by
  have count : (total (readSlot σ S)).value = slotCount σ S := by
    simp only [readSlot, slotCount, total_value, bind_value, look_value, number_value]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : σ i ∈ S <;> simp [h]
  have hits : (total (readSlot σ S)).largest ≤ M := by
    exact total_largest_le (count.trans_le (slotCount_le σ S)) (by simp)
      fun i => by
        change max 0 (max 0 (if _ then 1 else 0)) ≤ M
        split <;> omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [prepareCut, bind_value, number_value, count, chargeCap]
  · simp only [prepareCut, readSlot, bind_steps, total_steps, look_steps, number_steps,
      sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  · have hb := hα.trans_le small
    have cM := Nat.mul_le_mul_right M (bound S)
    have bM := Nat.le_mul_of_pos_right (B * M) hN
    have bN := Nat.mul_le_mul_right N (Nat.le_mul_of_pos_left M hb)
    have nN := Nat.mul_le_mul_right N (slotCount_le σ S)
    have jM : j * M ≤ M * N := (Nat.mul_le_mul_right M hj).trans_eq (Nat.mul_comm N M)
    have t : slotCount σ S * N + j * M ≤ 2 * (M * N) := by omega
    have last : α * (slotCount σ S * N + j * M) ≤ 2 * (B * M * N) :=
      (Nat.mul_le_mul small t).trans_eq (by ring)
    have le : M ≤ M * N := Nat.le_mul_of_pos_right _ hN
    have b := Nat.mul_le_mul_right N cM
    change max (total (readSlot σ S)).largest
      (max (cap S * M) (max (cap S * M * N)
        (max ((total (readSlot σ S)).value * N) (max (j * M)
          (max ((total (readSlot σ S)).value * N + j * M)
            (max (α * ((total (readSlot σ S)).value * N + j * M)) (min _ _))))))) ≤ _
    rw [count]
    simp only [max_le_iff, number_value]
    omega

variable [Fintype E]

/-- Build the coefficients at this threshold, then solve the integer system. -/
noncomputable def preparedTest (α : ℕ) (cap : Finset E → ℕ) (σ : Fin M → E)
    (N j : ℕ) : Counted Bool := do
  let a ← Counted.number (α * M)
  let b ← Counted.number (a * N)
  let c ← table (prepareCut α cap σ N j)
  hallSolve b c (fun _ => 0) 0

/-- The threshold test including every slot lookup, all integer products and the
construction of the combined cut table. -/
theorem preparedTest_spec (hM : 0 < M) (hN : 0 < N) (hα : 0 < α)
    (small : α ≤ B) (bound : ∀ S, cap S ≤ B) (σ : Fin M → E) {j : ℕ} (hj : j ≤ N) :
    let d := Fintype.card E
    let T := preparedTest α cap σ N j
    T.value = (chargeTest α cap σ N j).value ∧
    T.steps ≤ 2 + 2 ^ d * (4 * M + 8) + StateElimination.work d (3 + 2 ^ d + d) ∧
    T.largest.size ≤ max (max (2 ^ d) (2 * (B * M * N))).size
      (((B * M * N).size + 1) * 2 ^ d) := by
  let d := Fintype.card E
  let L := max (2 ^ d) (2 * (B * M * N))
  let a := table (prepareCut α cap σ N j)
  have cuts := prepareCut_spec hM hN hα small bound σ hj
  have same : a.value = chargeCap α cap σ N j := funext fun S => (cuts S).1
  have cost : a.steps = 2 ^ d * (4 * M + 8) := by
    simp only [a, table_steps, fun S => (cuts S).2.1, sum_const, card_univ, smul_eq_mul,
      Fintype.card_finset, d]
  have size : a.largest ≤ L :=
    table_largest_le (by rw [Fintype.card_finset]; exact le_max_left _ _)
      (fun S => (cuts S).2.2.trans (le_max_right _ _))
  let test := chargeTest α cap σ N j
  obtain ⟨_, work, bits⟩ := hallChargeTest hM hN hα small bound σ j
  have eq : preparedTest α cap σ N j =
      ⟨test.value, 2 + a.steps + test.steps,
        max (α * M) (max (α * M * N) (max a.largest test.largest))⟩ := by
    let run := fun c : Finset E → ℕ => hallSolve (α * M * N) c (fun _ => 0) 0
    change (⟨(run a.value).value, 1 + (1 + (a.steps + (run a.value).steps)),
      max (α * M) (max (α * M * N) (max a.largest (run a.value).largest))⟩ : Counted Bool) = _
    rw [same, ← Nat.add_assoc, ← Nat.add_assoc]
    rfl
  dsimp only
  rw [eq]
  refine ⟨rfl, ?_, ?_⟩
  · rw [cost]
    exact Nat.add_le_add_left work _
  · have ab : α * M * N ≤ L := (Nat.mul_le_mul_right N
      (Nat.mul_le_mul_right M small)).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
        (le_max_right _ _))
    have smallA := (Nat.le_mul_of_pos_right (α * M) hN).trans ab
    have le : max (α * M) (max (α * M * N) (max a.largest test.largest)) ≤
        max L test.largest := by omega
    apply (Nat.size_le_size le).trans
    rcases max_choice L test.largest with left | right
    · rw [left]
      exact le_max_left _ _
    · rw [right]
      exact bits.trans (le_max_right _ _)

variable {A : AgentTable} {s : Fin A.steps → Fin A.tokens}

/-- Calculate the history capacities once and then test all candidate penalty codes. -/
noncomputable def prepareCode (A : AgentTable) (s : Fin A.steps → Fin A.tokens)
    (r : Fin A.steps) (R : (Fin r → Fin A.tokens) → Fin A.tokens → E → Prop)
    [∀ h b e, Decidable (R h b e)] (σ : Fin M → E) (N : ℕ) : Counted ℕ := do
  let caps ← hallPrepare (A := A) s r R
  hallScan N (preparedTest (A.parts (before [] s r) (s r)) caps σ N)

/-- The complete work bound per schedule. For fixed envelope count and resolutions,
the dependence on the explicit input size is linear in this arithmetic model. -/
theorem prepareCode_spec (run : IsFailedRun A s) (r : Fin A.steps)
    (R : (Fin r → Fin A.tokens) → Fin A.tokens → E → Prop) [∀ h b e, Decidable (R h b e)]
    (σ : Fin M → E) (hM : 0 < M) (hN : 0 < N) (question : List ℕ) :
    let d := Fintype.card E
    let n := ((A.numbers ++ question).foldr writeBinary []).length
    let b := A.denominator * M * N
    let alg := prepareCode A s r R σ N
    alg.value = (chargeCode (A.parts (before [] s r) (s r)) (hallParts A s r R) σ N).value ∧
    alg.steps ≤ 2 ^ d * (n * (4 * d + 8) + 1) +
      (N + 1) * (2 + 2 ^ d * (4 * M + 8) + StateElimination.work d (3 + 2 ^ d + d) + 2) ∧
    alg.largest.size ≤ max (max n (d + 1)) (max (N + 1).size
      (max (max (2 ^ d) (2 * b)).size ((b.size + 1) * 2 ^ d))) := by
  let a := A.parts (before [] s r) (s r)
  let pre := hallPrepare (A := A) s r R
  let f := preparedTest a (hallParts A s r R) σ N
  let g := chargeTest a (hallParts A s r R) σ N
  obtain ⟨eq, work, bits⟩ := hallPrepare_spec r R run question
  obtain ⟨pos, small, bound⟩ := part_bounds run r R
  have checks := fun j hj => preparedTest_spec hM hN pos small bound σ (j := j) hj
  have same : (hallScan N f).value = (hallScan N g).value := by
    change univ.fold min N (fun i : Fin (N + 1) => if (f i.val).value then i.val else N) =
      univ.fold min N (fun i : Fin (N + 1) => if (g i.val).value then i.val else N)
    refine congrArg (univ.fold min N) (funext fun i => ?_)
    exact congrArg (fun k : Bool => if k then i.val else N)
      (checks i.val (Nat.le_of_lt_succ i.isLt)).1
  obtain ⟨steps, size⟩ := hallScan_count N f (fun j hj => (checks j hj).2)
  have combined : prepareCode A s r R σ N = ⟨(hallScan N f).value,
      pre.steps + (hallScan N f).steps, max pre.largest (hallScan N f).largest⟩ := by
    let act := fun c => hallScan N (preparedTest a c σ N)
    exact congrArg (fun c => (⟨(act c).value, pre.steps + (act c).steps,
      max pre.largest (act c).largest⟩ : Counted ℕ)) eq
  dsimp only
  rw [combined]
  refine ⟨same, Nat.add_le_add work steps, ?_⟩
  change (max pre.largest (hallScan N f).largest).size ≤ _
  rcases max_choice pre.largest (hallScan N f).largest with left | right
  · rw [left]
    exact bits.trans (le_max_left _ _)
  · rw [right]
    exact size.trans (le_max_right _ _)

end WhichStep.Joint.EarlySlots
