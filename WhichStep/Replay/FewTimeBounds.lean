module

public import WhichStep.Replay.FewTimeFlow
public import WhichStep.Replay.TwoWorldsShort

/-! # The lower and upper endpoints of the flow program -/

@[expose] public section

namespace WhichStep.Replay.FewTime

open Set
open Basic.Probability (IsCoupling IsRowStochastic isCoupling_mul)
open Basic.Sequence (TokenKernel)
open Basic.Feasibility (LinearProgram)

variable {V : Type} [Fintype V] {K : TokenKernel V}

private theorem normalized (hK : IsRowStochastic K) (h h' : List V) {r : ℝ} (hr : 0 ≤ r)
    {J : V → V → ℝ} (joint : IsCoupling (fun b => K h b * r) (fun b => K h' b * r) J) :
    ∃ L, IsCoupling (K h) (K h') L ∧ ∀ x y, J x y = L x y * r := by
  rcases hr.eq_or_lt with h0 | pos
  · subst r
    refine ⟨_, isCoupling_mul (hK h) (hK h'), fun x y => ?_⟩
    rw [mul_zero]
    exact le_antisymm ((joint.le_left x y).trans_eq (mul_zero _)) (joint.nonneg _ _)
  · refine ⟨fun x y => J x y / r, ⟨fun x y => div_nonneg (joint.nonneg x y) pos.le, ?_, ?_⟩,
      fun x y => (div_mul_cancel₀ _ pos.ne').symm⟩
    · intro x
      rw [← Finset.sum_div, joint.row, mul_div_cancel_right₀ _ pos.ne']
    · intro y
      rw [← Finset.sum_div, joint.col, mul_div_cancel_right₀ _ pos.ne']

/-- All the old costs still occur, and every new cost has an old lower bound. -/
def SameLower (S T : Set ℝ) : Prop := S ⊆ T ∧ ∀ t ∈ T, ∃ s ∈ S, s ≤ t

theorem SameLower.trans {S T U : Set ℝ} (a : SameLower S T) (b : SameLower T U) :
    SameLower S U := by
  refine ⟨a.1.trans b.1, fun u hu => ?_⟩
  obtain ⟨t, ht, le⟩ := b.2 u hu
  obtain ⟨s, hs, le'⟩ := a.2 t ht
  exact ⟨s, hs, le'.trans le⟩

namespace PairFlow

variable (hK : IsRowStochastic K) (P : PairFlow V) (c : List V → List V → ℝ)

include hK in
private theorem scaledMean (h h' : List V) {r : ℝ} (hr : 0 ≤ r)
    {J : V → V → ℝ} (joint : IsCoupling (fun b => K h b * r) (fun b => K h' b * r) J)
    (m : ℕ) :
    let lo := pairLow (fun h => {K h}) (fun h => {K h}) c
    lo (m + 1) h h' * r ≤ ∑ x, ∑ y, J x y * lo m (h ++ [x]) (h' ++ [y]) := by
  obtain ⟨L, hL, eq⟩ := normalized hK h h' hr joint
  have bound := pairLow_succ_le (Q := fun h => {K h}) (Q' := fun h => {K h})
    (fun p hp => by rw [mem_singleton_iff.mp hp]; exact hK h)
    (mem_singleton _) (mem_singleton _) hL c m
  refine (mul_le_mul_of_nonneg_right bound hr).trans_eq ?_
  simp only [Finset.sum_mul, eq, mul_right_comm _ r]

omit [Fintype V] in
theorem programFeasible (x : P.Col → ℝ) :
    (P.program c).IsFeasible x ↔ P.rules.IsFeasible x := by
  rw [LinearProgram.isFeasible_iff, LinearProgram.isFeasible_iff]
  rfl

include hK in
private theorem stepLower (nonneg : ∀ j i, 0 ≤ P.weight j i) (m : ℕ) :
    let lo := pairLow (fun h => {K h}) (fun h => {K h}) c
    SameLower (P.program (lo (m + 1))).values ((P.extend K).program (lo m)).values := by
  intro lo
  constructor
  · intro t ht
    obtain ⟨z, hz, rfl⟩ := LinearProgram.mem_values_iff.mp ht
    choose L joint eq using fun j i => exists_coupling_pairLow_kernel hK c m
      (P.left j i) (P.right j i)
    let x : P.Next → ℝ := Sum.elim z fun p => L p.1 p.2.1 p.2.2.1 p.2.2.2 * z p.1
    refine LinearProgram.mem_values_iff.mpr ⟨x, ((P.extend K).programFeasible _ x).mpr
      ((P.feasible (K := K) x).mpr ⟨(P.programFeasible _ z).mp hz, ?_⟩), ?_⟩
    · intro j i
      refine ⟨fun b b' => mul_nonneg ((joint j i).nonneg b b') (hz.nonneg j), ?_, ?_⟩
      · intro b
        simp only [children, x, parent, Sum.elim_inr, Sum.elim_inl, ← Finset.sum_mul,
          (joint j i).row]
      · intro b'
        simp only [children, x, parent, Sum.elim_inr, Sum.elim_inl, ← Finset.sum_mul,
          (joint j i).col]
    · rw [objective]
      apply Finset.sum_congr rfl
      intro j _
      change _ = (∑ i, P.weight j i * lo (m + 1) (P.left j i) (P.right j i)) * z j
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [lo, children, x]
      rw [eq j i]
      simp only [Sum.elim_inr, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
      ring
  · intro t ht
    obtain ⟨x, hx, rfl⟩ := LinearProgram.mem_values_iff.mp ht
    obtain ⟨base, rows⟩ := (P.feasible (K := K) x).mp
      (((P.extend K).programFeasible _ x).mp hx)
    refine ⟨_, LinearProgram.mem_values_iff.mpr
      ⟨P.parent x, (P.programFeasible _ _).mpr base, rfl⟩, ?_⟩
    rw [objective]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [program, Finset.sum_mul, mul_assoc]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (scaledMean hK c _ _ (base.nonneg j) (rows j i) m) (nonneg j i)

include hK in
theorem lower (nonneg : ∀ j i, 0 ≤ P.weight j i) (m : ℕ) :
    SameLower (P.program (pairLow (fun h => {K h}) (fun h => {K h}) c m)).values
      ((P.unroll K m).program c).values := by
  induction m generalizing P with
  | zero => exact ⟨Subset.rfl, fun t ht => ⟨t, ht, le_rfl⟩⟩
  | succ m ih =>
    refine (P.stepLower hK c nonneg m).trans (ih (P.extend K) ?_)
    rintro (j|⟨j,i,b,b'⟩) _
    · exact le_rfl
    · exact nonneg j i

omit [Fintype V] in
theorem neg_mem (x : ℝ) :
    -x ∈ (P.program (fun a b => -c a b)).values ↔ x ∈ (P.program c).values := by
  simp only [LinearProgram.mem_values_iff, programFeasible]
  simp only [program, mul_neg, Finset.sum_neg_distrib,
    neg_mul, neg_inj]

include hK in
theorem upper (nonneg : ∀ j i, 0 ≤ P.weight j i) (m : ℕ) :
    let hi := pairHigh (fun h => {K h}) (fun h => {K h}) c m
    (P.program hi).values ⊆ ((P.unroll K m).program c).values ∧
      ∀ t ∈ ((P.unroll K m).program c).values, ∃ s ∈ (P.program hi).values, t ≤ s := by
  intro hi
  have eq (a b : List V) :
      -hi a b = pairLow (fun h => {K h}) (fun h => {K h}) (fun a b => -c a b) m a b := by
    simp [hi, pairHigh_eq_neg_pairLow]
  have main := P.lower hK (fun a b => -c a b) nonneg m
  rw [← funext fun a => funext (eq a)] at main
  refine ⟨fun x hx => ((P.unroll K m).neg_mem c x).mp (main.1 ((P.neg_mem hi x).mpr hx)), ?_⟩
  intro t ht
  obtain ⟨s, hs, le⟩ := main.2 (-t) (((P.unroll K m).neg_mem c t).mpr ht)
  exact ⟨-s, (P.neg_mem hi _).mp (by simpa using hs), by simpa using neg_le_neg le⟩

end PairFlow

end WhichStep.Replay.FewTime
