module

public import WhichStep.Replay.RescueTimeLinearStatement
public import WhichStep.Replay.TwoWorldsShort

/-! # Denominators under the backward recursion for pairs of histories

The nonintegral cells of a scaled extreme transport plan would form a forest. A leaf
would be the only nonintegral cell in its row or column, contradicting the margin.
Thus the denominator of a backward value grows by at most one factor per step.
-/

@[expose] public section

namespace WhichStep.Replay

open Set
open Basic.Probability (IsCoupling IsRowStochastic)
open Basic.Sequence (TokenKernel)
open Basic.Coupling (cellForest_of_extreme exists_extreme_coupling_le)

namespace RescueTime

private theorem last_entry {X : Type*} [Fintype X] [DecidableEq X] (v : X → ℝ)
    (i : X) (sum : ∑ x, v x ∈ (⊥ : Subring ℝ))
    (rest : ∀ x, x ≠ i → v x ∈ (⊥ : Subring ℝ)) : v i ∈ (⊥ : Subring ℝ) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at sum
  have tail : ∑ x ∈ Finset.univ.erase i, v x ∈ (⊥ : Subring ℝ) :=
    Subring.sum_mem _ fun x hx => rest x (Finset.mem_erase.mp hx).1
  simpa only [add_sub_cancel_right] using (⊥ : Subring ℝ).sub_mem sum tail

/-- Every extreme coupling inherits every common denominator of its two margins. -/
theorem coupling_grid {X Y : Type*} [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ}
    (hp : ∑ x, p x = 1) {J : X → Y → ℝ}
    (vertex : J ∈ {L | IsCoupling p q L}.extremePoints ℝ) {D : ℕ}
    (rows : ∀ x, p x * D ∈ (⊥ : Subring ℝ)) (cols : ∀ y, q y * D ∈ (⊥ : Subring ℝ))
    (x : X) (y : Y) : J x y * D ∈ (⊥ : Subring ℝ) := by
  classical
  let bad := Finset.univ.filter fun z : X × Y => J z.1 z.2 * D ∉ (⊥ : Subring ℝ)
  by_contra no
  have forest := (cellForest_of_extreme hp vertex).mono (T := bad) (by
    intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun zero => ?_⟩
    exact (Finset.mem_filter.mp hz).2 (by simp [zero]))
  obtain ⟨⟨i, j⟩, hij, alone⟩ := forest.exists_alone
    ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, no⟩⟩
  apply (Finset.mem_filter.mp hij).2
  have joint : IsCoupling p q J := vertex.1
  rcases alone with row | col
  · refine last_entry (fun a => J i a * D) j ?_ ?_
    · rw [← Finset.sum_mul, joint.row]; exact rows i
    · intro a ne
      by_contra badCell
      exact ne (congrArg Prod.snd (row (i, a)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, badCell⟩) rfl))
  · refine last_entry (fun a => J a j * D) i ?_ ?_
    · rw [← Finset.sum_mul, joint.col]; exact cols j
    · intro a ne
      by_contra badCell
      exact ne (congrArg Prod.fst (col (a, j)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, badCell⟩) rfl))

variable {V : Type*} [Fintype V] {K : TokenKernel V} {D : ℕ}
  {c : List V → List V → ℝ}

/-- A bounded cost paid after `m` steps. -/
def BoundedCost (D m : ℕ) (x : ℝ) : Prop :=
  x * (D : ℝ) ^ m ∈ (⊥ : Subring ℝ) ∧ |x| ≤ 1

/-- At each step an optimal coupling may be chosen at a vertex. -/
theorem low_grid (hK : IsRowStochastic K) (hc : ∀ h h', BoundedCost D 0 (c h h'))
    (m : ℕ) {h h' : List V} (left : OnGrid K D m h) (right : OnGrid K D m h') :
    BoundedCost D m (pairLow (fun g => {K g}) (fun g => {K g}) c m h h') := by
  classical
  induction m generalizing h h' with
  | zero => exact hc h h'
  | succ m ih =>
    let v b b' := pairLow (fun g => {K g}) (fun g => {K g}) c m (h ++ [b]) (h' ++ [b'])
    obtain ⟨J, feasible, eq⟩ := exists_coupling_pairLow_kernel hK c m h h'
    obtain ⟨L, vertex, le⟩ := exists_extreme_coupling_le (hK h).sum_eq_one feasible v
    have joint : IsCoupling (K h) (K h') L := vertex.1
    have best : pairLow (fun g => {K g}) (fun g => {K g}) c (m + 1) h h' =
        ∑ b, ∑ b', L b b' * v b b' :=
      le_antisymm (pairLow_succ_le
        (fun p hp => by rw [mem_singleton_iff.mp hp]; exact hK h)
        (mem_singleton _) (mem_singleton _) joint c m) (le.trans_eq eq.symm)
    have below (b b' : V) : BoundedCost D m (v b b') :=
      ih (left.2 b) (right.2 b')
    rw [best]
    constructor
    · rw [Finset.sum_mul]
      refine Subring.sum_mem _ fun b _ => ?_
      rw [Finset.sum_mul]
      refine Subring.sum_mem _ fun b' _ => ?_
      rw [pow_succ', mul_mul_mul_comm]
      exact Subring.mul_mem _ (coupling_grid (hK h).sum_eq_one vertex left.1 right.1 b b')
        (below b b').1
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← (hK h).sum_eq_one, ← joint.total]
      refine Finset.sum_le_sum fun b _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun b' _ => ?_
      rw [abs_mul, abs_of_nonneg (joint.nonneg b b')]
      exact mul_le_of_le_one_right (joint.nonneg b b') (below b b').2

theorem high_grid (hK : IsRowStochastic K) (hc : ∀ h h', BoundedCost D 0 (c h h'))
    (m : ℕ) {h h' : List V} (left : OnGrid K D m h) (right : OnGrid K D m h') :
    BoundedCost D m (pairHigh (fun g => {K g}) (fun g => {K g}) c m h h') := by
  have neg {k : ℕ} {x : ℝ} (hx : BoundedCost D k x) : BoundedCost D k (-x) := by
    unfold BoundedCost
    rw [neg_mul, abs_neg]
    exact ⟨Subring.neg_mem _ hx.1, hx.2⟩
  rw [pairHigh_eq_neg_pairLow]
  exact neg (low_grid hK (fun a b => neg (hc a b)) m left right)

end RescueTime

end WhichStep.Replay
