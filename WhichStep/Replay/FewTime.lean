module

public import WhichStep.Replay.FewTimeBounds
public import WhichStep.Replay.RescueFewTokensSearch

/-! # Both ends of the range from the same family of linear programs -/

@[expose] public section

namespace WhichStep.Replay.FewTime

open Set
open Basic.Probability (IsCoupling)
open Basic.Sequence (TokenKernel)
open Basic.Compatibility (bagCost pairCostProgram)
open scoped Finset

variable {V : Type} [Fintype V] [DecidableEq V] {K : TokenKernel V}
  {h h' : List V} {P : TwoStepLaws V}

theorem fits (choice : P ∈ extremeLaws K h h') :
    (together K h h').Fits P := by
  refine ⟨fun k hk pos => False.elim (by change k < 1 at hk; omega), ?_⟩
  intro b b' a a' one two
  have fst : IsCoupling (K h) (K h') P.1 := choice.1.1
  have snd : IsCoupling (K (h ++ [b])) (K (h' ++ [b'])) (P.2 b b') :=
    ((choice.2 b b').2 one).1
  have p := lt_of_le_of_ne (fst.nonneg b b') one.symm
  have q := lt_of_le_of_ne (snd.nonneg a a') two.symm
  have mem (u : List V) (x y : V) (hx : 0 < K u x) (hy : 0 < K (u ++ [x]) y) :
      (x, y) ∈ branches K u :=
    Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩,
      Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩⟩
  exact ⟨0, Nat.one_pos, Finset.inl_mem_disjSum.mpr (mem _ _ _ (p.trans_le (fst.le_left _ _))
    (q.trans_le (snd.le_left _ _))), Finset.inr_mem_disjSum.mpr
    (mem _ _ _ (p.trans_le (fst.le_right _ _)) (q.trans_le (snd.le_right _ _)))⟩

theorem initial_nonneg (choice : P ∈ extremeLaws K h h') :
    ∀ j i, 0 ≤ (initial K h h' P).weight j i := by
  intro j i
  have a (x y : (V × V) ⊕ (V × V)) (b b' : V) :
      0 ≤ thirdStepCost (fun _ _ => 1) h h' P x y b b' := by
    rcases x with ⟨u, v⟩|⟨u, v⟩ <;> rcases y with ⟨u', v'⟩|⟨u', v'⟩ <;>
      simp only [thirdStepCost, mul_one] <;> try exact le_rfl
    by_cases zero : P.1 u u' = 0
    · rw [zero, zero_mul]
    · exact mul_nonneg (choice.1.1.nonneg _ _) (((choice.2 u u').2 zero).1.nonneg _ _)
  exact a _ _ _ _

omit [Fintype V] [DecidableEq V] in
private theorem split_cost (c : List V → List V → ℝ)
    (x y : (V × V) ⊕ (V × V)) (a b : V) :
    thirdStepCost (fun _ _ => 1) h h' P x y a b *
      c (twoMore h h' x ++ [a]) (twoMore h h' y ++ [b]) =
      thirdStepCost c h h' P x y a b := by
  rcases x with ⟨u,v⟩|⟨u,v⟩ <;> rcases y with ⟨u',v'⟩|⟨u',v'⟩ <;>
    simp [thirdStepCost, twoMore]

theorem initial_eq (c : List V → List V → ℝ) :
    ((initial K h h' P).program c).values =
      (thirdStepProgram K c h h' P (together K h h')).values := by
  have cost : ((initial K h h' P).program c).cost =
      (thirdStepProgram K c h h' P (together K h h')).cost := by
    funext z
    simp only [PairFlow.program, initial, Fintype.sum_prod_type, split_cost, thirdStepProgram,
      pairCostProgram, bagCost, together]
    simp
    rfl
  ext r
  simp only [Basic.Feasibility.LinearProgram.mem_values_iff,
    Basic.Feasibility.LinearProgram.isFeasible_iff, cost]
  rfl

theorem exactFlow : ExactFlow := by
  intro V _ _ K hK g hg h h' len ne j order
  have bd (u : List V) : #{b | 0 < K u b} ≤ Fintype.card V := Finset.card_le_univ _
  obtain ⟨low, high, _, eq, ends⟩ := (rescueFewTokens hK hg len ne order
    (bd h) (bd h') (fun b _ => bd (h ++ [b])) (fun b _ => bd (h' ++ [b]))).2.2
  obtain ⟨lo, hi⟩ := ends (fun _ => together K h h') fun _ => fits
  simp only [← initial_eq] at lo hi
  have choice (P : TwoStepLaws V) :
      P ∈ twoStepSearch K h h' ↔ P ∈ extremeLaws K h h' :=
    Set.ext_iff.mp (twoStepSearch_eq hK h h') P
  refine ⟨low, high, eq, ⟨?_, ?_⟩, ?_, ?_⟩
  · have hh := lo.1
    simp only [mem_iUnion] at hh
    obtain ⟨P, hP, hlo⟩ := hh
    exact mem_iUnion.mpr ⟨P, mem_iUnion.mpr ⟨(choice P).mpr hP,
      ((initial K h h' P).lower hK (rescues g) (initial_nonneg hP) j).1 hlo⟩⟩
  · intro t ht
    simp only [costs, mem_iUnion, choice] at ht
    obtain ⟨P, hP, ht⟩ := ht
    obtain ⟨s, hs, le⟩ := ((initial K h h' P).lower hK (rescues g) (initial_nonneg hP) j).2 t ht
    exact (lo.2 (mem_iUnion.mpr ⟨P, mem_iUnion.mpr ⟨hP, hs⟩⟩)).trans le
  · have hh := hi.1
    simp only [mem_iUnion] at hh
    obtain ⟨P, hP, hhi⟩ := hh
    exact mem_iUnion.mpr ⟨P, mem_iUnion.mpr ⟨(choice P).mpr hP,
      ((initial K h h' P).upper hK (rescues g) (initial_nonneg hP) j).1 hhi⟩⟩
  · intro t ht
    simp only [costs, mem_iUnion, choice] at ht
    obtain ⟨P, hP, ht⟩ := ht
    obtain ⟨s, hs, le⟩ := ((initial K h h' P).upper hK (rescues g) (initial_nonneg hP) j).2 t ht
    exact le.trans (hi.2 (mem_iUnion.mpr ⟨P, mem_iUnion.mpr ⟨hP, hs⟩⟩))

end WhichStep.Replay.FewTime
