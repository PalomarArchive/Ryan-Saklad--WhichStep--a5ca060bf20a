module

public import WhichStep.Replay.FewTimeStatement
public import WhichStep.Replay.RescueTimeCertificateStatement
public import WhichStep.Replay.RescueTimeDenominator
public import WhichStep.Replay.RescueTimeTransport

/-! # The binary coefficients of the flow program

The same denominator squared suffices at every horizon. Only the products of
the two early coupling entries require that square.
-/

@[expose] public section

namespace WhichStep.Replay.FewTime

open Basic.Probability (IsCoupling IsRowStochastic)
open Basic.Sequence (TokenKernel)
open Basic.Compatibility (pairCostProgram)
open RescueTime (OnGrid BoundedCost CommonScale coupling_grid)

variable {V : Type} [Fintype V] {K : TokenKernel V} {D m : ℕ}

namespace PairFlow

/-- The input bounds propagated along the program. -/
structure GridData (P : PairFlow V) (K : TokenKernel V) (D m : ℕ) : Prop where
  fallback : OnGrid K D m P.fallback
  left : ∀ j i, OnGrid K D m (P.left j i)
  right : ∀ j i, OnGrid K D m (P.right j i)
  weight : ∀ j i, BoundedCost D 2 (P.weight j i)
  matrix : ∀ e j, BoundedCost D 1 (P.rules.eqRow e j)
  rhs : ∀ e, BoundedCost D 1 (P.rules.eqRhs e)

omit [Fintype V] in
private theorem reduce_grid {h : List V} (grid : OnGrid K D (m + 1) h) : OnGrid K D m h := by
  induction m generalizing h with
  | zero => trivial
  | succ m ih => exact ⟨grid.1, fun b => ih (grid.2 b)⟩

private theorem kernel_cost (hK : IsRowStochastic K) {h : List V}
    (grid : OnGrid K D (m + 1) h) (b : V) : BoundedCost D 1 (K h b) := by
  unfold BoundedCost
  rw [pow_one, abs_of_nonneg ((hK h).nonneg b)]
  exact ⟨grid.1 b, (hK h).le_one b⟩

private theorem neg_kernel (hK : IsRowStochastic K) {h : List V}
    (grid : OnGrid K D (m + 1) h) (b : V) : BoundedCost D 1 (-K h b) := by
  have cost := kernel_cost hK grid b
  unfold BoundedCost
  rw [neg_mul, abs_neg]
  exact ⟨Subring.neg_mem _ cost.1, cost.2⟩

variable {P : PairFlow V}

theorem GridData.step (h : P.GridData K D (m + 1)) (hK : IsRowStochastic K) :
    (P.extend K).GridData K D m := by
  classical
  refine ⟨reduce_grid h.fallback, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (j|⟨j,i,x,y⟩) _
    · exact reduce_grid h.fallback
    · exact (h.left j i).2 x
  · rintro (j|⟨j,i,x,y⟩) _
    · exact reduce_grid h.fallback
    · exact (h.right j i).2 y
  · rintro (j|⟨j,i,x,y⟩) _
    · exact (show BoundedCost D 2 0 by simp [BoundedCost])
    · exact h.weight j i
  · rintro (e|⟨a,i,b|b⟩) (j|⟨d,k,x,y⟩) <;> simp only
    · exact h.matrix e j
    · simp [BoundedCost]
    · split
      · exact neg_kernel hK (h.left a i) b
      · simp [BoundedCost]
    · split_ifs <;> simp [BoundedCost]
    · split
      · exact neg_kernel hK (h.right a i) b
      · simp [BoundedCost]
    · split_ifs <;> simp [BoundedCost]
  · rintro (e|e)
    · exact h.rhs e
    · exact (show BoundedCost D 1 0 by simp [BoundedCost])

theorem GridData.full (h : P.GridData K D m) (hK : IsRowStochastic K) :
    (P.unroll K m).GridData K D 0 := by
  induction m generalizing P with
  | zero => exact h
  | succ m ih => exact ih (h.step hK)

private theorem numerator {x : ℝ} {B : ℕ} (h : x ∈ (⊥ : Subring ℝ)) (le : |x| ≤ B) :
    ∃ a : ℤ, x = a ∧ a.natAbs ≤ B := by
  obtain ⟨a, ha⟩ := Subring.mem_bot.mp h
  refine ⟨a, ha.symm, Int.ofNat_le.mp ?_⟩
  rw [Int.natCast_natAbs]
  rw [← ha] at le
  exact_mod_cast le

omit [Fintype V] in
theorem GridData.scale (h : P.GridData K D 0) (pos : 0 < D) {g : List V → ℝ}
    (hg : ∀ u, g u = 0 ∨ g u = 1) :
    CommonScale (P.program (rescues g)) (D ^ 2) ((1 + Fintype.card P.Labels) * D ^ 2) := by
  have small : D ^ 2 ≤ (1 + Fintype.card P.Labels) * D ^ 2 :=
    Nat.le_mul_of_pos_left _ (by omega)
  have lift (x : ℝ) (hx : BoundedCost D 1 x) :
      ∃ z : ℤ, x * ((D ^ 2 : ℕ) : ℝ) = z ∧ z.natAbs ≤ (1 + Fintype.card P.Labels) * D ^ 2 := by
    apply numerator
    · rw [Nat.cast_pow, pow_succ, ← mul_assoc]
      exact Subring.mul_mem _ hx.1 (natCast_mem _ _)
    · rw [abs_mul, Nat.abs_cast]
      exact (mul_le_of_le_one_left (Nat.cast_nonneg _) hx.2).trans (by exact_mod_cast small)
  refine ⟨by positivity, small, fun e j => lift _ (h.matrix e j), fun e => lift _ (h.rhs e),
    fun j => ?_⟩
  let v (i : P.Labels) := P.weight j i * rescues g (P.left j i) (P.right j i)
  have cost (i : P.Labels) : BoundedCost D 2 (v i) := by
    rcases hg (P.left j i) with l|l <;> rcases hg (P.right j i) with r|r <;>
      simp [v, rescues, l, r] <;> first | exact h.weight j i | simp [BoundedCost]
  apply numerator
  · change (∑ i, v i) * (↑(D ^ 2 : ℕ) : ℝ) ∈ _
    rw [Nat.cast_pow, Finset.sum_mul]
    exact Subring.sum_mem _ fun i _ => (cost i).1
  · rw [abs_mul, Nat.abs_cast, Nat.cast_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    change |∑ i, v i| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (fun i _ => (cost i).2)).trans ?_)
    simp

end PairFlow

variable [DecidableEq V] {h h' : List V} {P : TwoStepLaws V}

omit [DecidableEq V] in
private theorem first_product (hK : IsRowStochastic K) (choice : P ∈ extremeLaws K h h')
    (left : OnGrid K D (m + 3) h) (right : OnGrid K D (m + 3) h')
    (x y : (V × V) ⊕ (V × V)) (b b' : V) :
    BoundedCost D 2 (thirdStepCost (fun _ _ => 1) h h' P x y b b') := by
  rcases x with ⟨u,v⟩|⟨u,v⟩ <;> rcases y with ⟨u',v'⟩|⟨u',v'⟩ <;>
    simp only [thirdStepCost, mul_one] <;>
    try exact (show BoundedCost D 2 0 from by simp [BoundedCost])
  by_cases zero : P.1 u u' = 0
  · simp [zero, BoundedCost]
  have fst : IsCoupling (K h) (K h') P.1 := choice.1.1
  have vertex := (choice.2 u u').2 zero
  have snd : IsCoupling (K (h ++ [u])) (K (h' ++ [u'])) (P.2 u u') := vertex.1
  constructor
  · rw [sq, mul_mul_mul_comm]
    exact Subring.mul_mem _ (coupling_grid (hK h).sum_eq_one choice.1 left.1 right.1 u u')
      (coupling_grid (hK _).sum_eq_one vertex (left.2 u).1 (right.2 u').1 v v')
  · rw [abs_mul, abs_of_nonneg (fst.nonneg _ _), abs_of_nonneg (snd.nonneg _ _)]
    exact (mul_le_of_le_one_right (fst.nonneg _ _)
      ((snd.le_left _ _).trans ((hK _).le_one _))).trans
      ((fst.le_left _ _).trans ((hK _).le_one _))

theorem initial_grid (hK : IsRowStochastic K) (choice : P ∈ extremeLaws K h h')
    (left : OnGrid K D (m + 3) h) (right : OnGrid K D (m + 3) h') :
    (initial K h h' P).GridData K D m := by
  have grid (i : (V × V) ⊕ (V × V)) : OnGrid K D (m + 1) (twoMore h h' i) := by
    rcases i with ⟨u,v⟩|⟨u,v⟩
    · exact (left.2 u).2 v
    · exact (right.2 u).2 v
  refine ⟨PairFlow.reduce_grid (PairFlow.reduce_grid (PairFlow.reduce_grid left)), ?_, ?_,
    fun j i => first_product hK choice left right _ _ _ _, ?_, ?_⟩
  · exact fun j i => (grid i.1).2 (j.2 i.1)
  · exact fun j i => (grid i.2).2 (j.2 i.2)
  · rintro (e|e|e) j <;>
      simp only [initial, thirdStepProgram, pairCostProgram] <;>
      split_ifs <;> norm_num [BoundedCost]
  · rintro (e|e|e)
    · exact (show BoundedCost D 1 1 by simp [BoundedCost])
    · exact PairFlow.kernel_cost hK (grid e.2.1) e.2.2
    · exact (show BoundedCost D 1 0 by simp [BoundedCost])

theorem explicit_scale {n : ℕ} {k : List (Fin n) → Fin n → ℚ}
    (hK : IsRowStochastic (fun h b => (k h b : ℝ))) (g : List (Fin n) → Bool)
    (j : ℕ) (h h' : List (Fin n)) :
    let K : TokenKernel (Fin n) := fun h b => (k h b : ℝ)
    ∃ D : ℕ, 0 < D ∧
      D.size ≤ HistoryTree.length (j + 3) (historyTree k g (j + 3) h) +
        HistoryTree.length (j + 3) (historyTree k g (j + 3) h') + 1 ∧
      ∀ P ∈ extremeLaws K h h',
        let F := (initial K h h' P).unroll K j
        CommonScale (F.program (rescues fun u => if g u then 1 else 0))
          (D ^ 2) ((1 + Fintype.card F.Labels) * D ^ 2) := by
  intro K
  obtain ⟨d, pos, le, left, right⟩ := RescueTime.input_grid k g (j + 3) h h'
  refine ⟨d, pos, le, fun P choice => ?_⟩
  exact ((initial_grid hK choice left right).full hK).scale pos
    fun u => by cases g u <;> simp

end WhichStep.Replay.FewTime
