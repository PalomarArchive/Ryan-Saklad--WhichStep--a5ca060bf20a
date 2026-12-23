module

public import WhichStep.Replay.RescueTimeDenominator
public import WhichStep.Replay.RescueTimeTransport

/-! # Binary sizes of the data of the third-step linear programs -/

@[expose] public section

namespace WhichStep.Replay

open Set
open Basic.Probability (IsCoupling IsRowStochastic)
open Basic.Sequence (TokenKernel)
open Basic.Compatibility (BagRow bagCost pairCostProgram)
open scoped Finset

namespace RescueTime

private theorem numerator {x : ℝ} {B : ℕ} (whole : x ∈ (⊥ : Subring ℝ)) (le : |x| ≤ B) :
    ∃ a : ℤ, (a : ℝ) = x ∧ a.natAbs ≤ B := by
  obtain ⟨a, ha⟩ := Subring.mem_bot.mp whole
  refine ⟨a, ha, Int.ofNat_le.mp ?_⟩
  rw [Int.natCast_natAbs]
  rw [← ha] at le
  exact_mod_cast le

private theorem bag_grid {I V : Type*} [DecidableEq I] {bags : ℕ → Finset I}
    {cost : I → I → V → V → ℝ} {D r B : ℕ} (k : ℕ) (x : BagRow V (bags k))
    (small : #(bags k) ≤ B) (bounded : ∀ i j a b, BoundedCost D r (cost i j a b)) :
    ∃ a : ℤ, (a : ℝ) = bagCost bags cost k x * (D : ℝ) ^ r ∧ a.natAbs ≤ B ^ 2 * D ^ r := by
  let f (i j : bags k) :=
    if ∃ l < k, i.1 ∈ bags l ∧ j.1 ∈ bags l then 0 else cost i.1 j.1 (x i) (x j)
  have hf (i j : bags k) : BoundedCost D r (f i j) := by
    dsimp only [f]
    split
    · simp [BoundedCost]
    · exact bounded _ _ _ _
  change ∃ a : ℤ, (a : ℝ) = (∑ i, ∑ j, f i j) * (D : ℝ) ^ r ∧ _
  apply numerator
  · rw [Finset.sum_mul]
    refine Subring.sum_mem _ fun i _ => ?_
    rw [Finset.sum_mul]
    exact Subring.sum_mem _ fun j _ => (hf i j).1
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (D : ℝ) ^ r), Nat.cast_mul, Nat.cast_pow D r]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc
      |∑ i, ∑ j, f i j| ≤ ∑ _i : bags k, ∑ _j : bags k, (1 : ℝ) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => (hf i j).2))
      _ ≤ ↑(B ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
        rw [sq, Nat.cast_mul]
        exact_mod_cast Nat.mul_le_mul small small

variable {V : Type*} [Fintype V] [DecidableEq V] {K : TokenKernel V}
  {h h' : List V} {P : TwoStepLaws V} {D j : ℕ}

omit [DecidableEq V] in
private theorem third_cost (hK : IsRowStochastic K) (choice : P ∈ extremeLaws K h h')
    (left : OnGrid K D (j + 3) h) (right : OnGrid K D (j + 3) h')
    {w : List V → List V → ℝ}
    (tail : ∀ {u v}, OnGrid K D j u → OnGrid K D j v → BoundedCost D j (w u v))
    (i i' : (V × V) ⊕ (V × V)) (a a' : V) :
    BoundedCost D (j + 2) (thirdStepCost w h h' P i i' a a') := by
  rcases i with ⟨b, d⟩ | ⟨b, d⟩ <;> rcases i' with ⟨b', d'⟩ | ⟨b', d'⟩ <;>
    try exact (show BoundedCost D (j + 2) 0 from by simp [BoundedCost])
  simp only [thirdStepCost]
  by_cases zero : P.1 b b' = 0
  · simp [zero, BoundedCost]
  have fst : IsCoupling (K h) (K h') P.1 := choice.1.1
  have vertex := (choice.2 b b').2 zero
  have snd : IsCoupling (K (h ++ [b])) (K (h' ++ [b'])) (P.2 b b') := vertex.1
  have t := tail (((left.2 b).2 d).2 a) (((right.2 b').2 d').2 a')
  constructor
  · rw [pow_succ, pow_succ, mul_assoc ((D : ℝ) ^ j), mul_comm ((D : ℝ) ^ j),
      mul_mul_mul_comm, mul_mul_mul_comm (P.1 b b')]
    exact Subring.mul_mem _ (Subring.mul_mem _
      (coupling_grid (hK h).sum_eq_one choice.1 left.1 right.1 b b')
      (coupling_grid (hK _).sum_eq_one vertex (left.2 b).1 (right.2 b').1 d d')) t.1
  · rw [abs_mul, abs_mul, abs_of_nonneg (fst.nonneg b b'), abs_of_nonneg (snd.nonneg d d')]
    exact (mul_le_of_le_one_right (mul_nonneg (fst.nonneg _ _) (snd.nonneg _ _)) t.2).trans
      ((mul_le_of_le_one_right (fst.nonneg _ _)
        ((snd.le_left _ _).trans ((hK _).le_one _))).trans
        ((fst.le_left _ _).trans ((hK _).le_one _)))

theorem third_program (hK : IsRowStochastic K) (choice : P ∈ extremeLaws K h h')
    (left : OnGrid K D (j + 3) h) (right : OnGrid K D (j + 3) h')
    {w : List V → List V → ℝ}
    (tail : ∀ {u v}, OnGrid K D j u → OnGrid K D j v → BoundedCost D j (w u v))
    {G : HistoryGroups V} {B : ℕ} (small : ∀ k < G.count, #(G.group k) ≤ B) :
    ProgramData D (j + 2) B (thirdStepProgram K w h h' P G) := by
  refine ⟨?_, ?_, fun z => bag_grid z.1 z.2 (small z.1 z.1.isLt)
    (third_cost hK choice left right tail)⟩
  · rintro (e | e | e) z <;> simp only [thirdStepProgram, pairCostProgram] <;>
      split_ifs <;> norm_num
  · rintro (e | e | e)
    · exact ⟨D, by simp [thirdStepProgram, pairCostProgram], by simp⟩
    · let a := twoMore h h' e.2.1
      let b := e.2.2
      change ∃ x : ℤ, (x : ℝ) = K a b * D ∧ _
      apply numerator
      · have grid (i : (V × V) ⊕ (V × V)) : OnGrid K D (j + 1) (twoMore h h' i) := by
          rcases i with ⟨u, v⟩ | ⟨u, v⟩
          · exact (left.2 u).2 v
          · exact (right.2 u).2 v
        exact (grid e.2.1).1 b
      · rw [abs_of_nonneg (mul_nonneg ((hK a).nonneg b) (Nat.cast_nonneg _))]
        exact mul_le_of_le_one_left (Nat.cast_nonneg _) ((hK a).le_one b)
    · exact ⟨0, by simp [thirdStepProgram, pairCostProgram], by simp⟩

/-- The two explicit trees bound all coefficient sizes in all the third-step programs. -/
theorem thirdStepProgramBits : ThirdStepProgramBits := by
  intro n k hK g j h h' K c Q
  obtain ⟨D, pos, le, left, right⟩ := input_grid k g (j + 3) h h'
  refine ⟨D, pos, le, ?_⟩
  intro P choice G B small
  have cost (a b : List (Fin n)) : BoundedCost D 0 (c a b) := by
    cases ha : g a <;> cases hb : g b <;> simp [BoundedCost, c, rescues, ha, hb]
  exact ⟨third_program hK choice left right (low_grid hK cost j) small,
    third_program hK choice left right (high_grid hK cost j) small⟩

end RescueTime

end WhichStep.Replay
