module

public import WhichStep.Joint.EarlyGridStatement
public import WhichStep.Joint.EarlySlotsHall
public import WhichStep.Joint.PassGridBitsScores
public import WhichStep.Joint.PassHallParts
public import WhichStep.Joint.PassHallScan

/-! # Exact integer penalty codes on explicit probability tables -/

@[expose] public section

namespace WhichStep.Joint.EarlySlots

open Replay Basic.Probability Basic.Sequence
open Finset PassGrid

variable {E : Type} [Fintype E] [DecidableEq E] {M N α : ℕ}

/-- The smallest accepted variation threshold in units of `1/N`. -/
noncomputable def chargeCode (α : ℕ) (cap : Finset E → ℕ) (σ : Fin M → E)
    (N : ℕ) : Counted ℕ :=
  hallScan N (chargeTest α cap σ N)

/-- If acceptance is comparison with an integer code, scanning returns that exact code. -/
theorem scan_code {test : ℕ → Counted Bool} {k : ℕ} (small : k ≤ N)
    (ok : ∀ j, (test j).value = true ↔ k ≤ j) : (hallScan N test).value = k := by
  change (univ.fold min N fun i : Fin (N + 1) => if (test i.val).value then i.val else N) = k
  apply le_antisymm
  · exact (fold_min_le _).mpr (.inr ⟨⟨k, Nat.lt_succ_of_le small⟩, mem_univ _,
      by simp [ok]⟩)
  · refine (le_fold_min _).mpr ⟨small, fun i _ => ?_⟩
    split
    · next success => exact (ok _).mp success
    · exact small

/-- A nearest feasible grid law fixes the outcome of every threshold test. -/
theorem chargeCode_exact {B : ℕ} {cap : Finset E → ℕ} {F : Set (E → ℝ)}
    (hM : 0 < M) (hN : 0 < N) (hα : 0 < α) (small : α ≤ B) (bound : ∀ S, cap S ≤ B)
    (σ : Fin M → E) (project : ∀ w, w ∈ F ↔
      IsProbVec w ∧ ∀ S : Finset E, (α : ℝ) * ∑ g ∈ S, w g ≤ cap S)
    {π : E → ℝ} (mem : π ∈ F)
    (best : IsMinOn (fun w => totalVariation w (pushMass σ (uniformVec (Fin M)))) F π) :
    (chargeCode α cap σ N).value =
      ⌈(N : ℝ) * totalVariation π (pushMass σ (uniformVec (Fin M)))⌉₊ ∧
      (chargeCode α cap σ N).value ≤ N := by
  let : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let p := pushMass σ (uniformVec (Fin M))
  have good := (project π).mp mem
  have le : ⌈(N : ℝ) * totalVariation π p⌉₊ ≤ N := Nat.ceil_le.mpr
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (totalVariation_le_one good.1
      (isProbVec_pushMass σ isProbVec_uniformVec)))
  suffices eq : (chargeCode α cap σ N).value = ⌈(N : ℝ) * totalVariation π p⌉₊ from
    ⟨eq, eq.trans_le le⟩
  refine scan_code le fun j => ?_
  rw [(hallChargeTest hM hN hα small bound σ j).1, Nat.ceil_le, mul_comm (N : ℝ),
    ← le_div_iff₀ (Nat.cast_pos.mpr hN)]
  constructor
  · rintro ⟨w, hw, dist⟩
    exact (best ((project w).mpr hw)).trans dist
  exact fun h => ⟨π, good, h⟩

variable {A : AgentTable} {s : Fin A.steps → Fin A.tokens} {X : Type} {m : ℕ}

omit [Fintype E] [DecidableEq E] in
/-- The capacity data for every coverage relation fit below the denominator. -/
theorem part_bounds (run : IsFailedRun A s) (r : Fin A.steps)
    (R : (Fin r → Fin A.tokens) → Fin A.tokens → E → Prop) :
    0 < A.parts (before [] s r) (s r) ∧ A.parts (before [] s r) (s r) ≤ A.denominator ∧
      ∀ S, hallParts A s r R S ≤ A.denominator := by
  refine ⟨PassGridBits.recorded_pos run r,
    PassGridBits.parts_le run (by rw [length_before_nil]; exact r.isLt) _, fun S => ?_⟩
  unfold hallParts
  refine (inf'_le _ (mem_univ (past s r))).trans ?_
  exact PassGridBits.sum_le run (by rw [List.length_ofFn]; exact r.isLt) _

open Classical in
/-- The exact code for any group and any ordered schedule. A supplied coverage table
can use any representation agreeing with the masked profile grid test. -/
theorem chargeCode_eq (run : IsFailedRun A s) (c : Fin A.tokens) (r : Fin A.steps)
    {B : X → Finset (Fin r → Fin A.tokens)}
    {f : (Fin r → Fin A.tokens) → Fin A.tokens → ℝ → ℝ}
    {d : X → (Fin M → Grid m) → ℝ} (hM : 0 < M) (hN : 0 < N)
    (hd : RoundedCharge (EarlyGrid.feasible (completed A.kernel A.steps c) s r m B f) N d)
    (x : X) (σ : Fin M → Grid m)
    (R : (Fin r → Fin A.tokens) → Fin A.tokens → Grid m → Prop)
    (fit : R = PassGrid.fits (EarlyGrid.mask (B x) f)) :
    let code := chargeCode (A.parts (before [] s r) (s r)) (hallParts A s r R) σ N
    code.value ≤ N ∧ d x σ = (code.value : ℝ) / N := by
  subst R
  obtain ⟨π, mem, best, eq, _⟩ := hd x σ
  obtain ⟨pos, small, bound⟩ := part_bounds run r
    (PassGrid.fits (EarlyGrid.mask (B x) f) : _ → _ → Grid m → Prop)
  obtain ⟨same, le⟩ := chargeCode_exact hM hN pos small bound σ
    (passHall_parts run c r _) mem best
  exact ⟨le, by rw [same]; exact eq⟩

end WhichStep.Joint.EarlySlots
