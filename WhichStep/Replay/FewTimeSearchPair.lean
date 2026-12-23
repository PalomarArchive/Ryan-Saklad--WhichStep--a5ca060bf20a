module

public import WhichStep.Replay.FewTimeSearchBounds
public import WhichStep.Replay.RescueFewTokensSearch

/-! # All vertex calls needed for the first two steps

Enumerate once at the initial histories, then once per positive cell of each
returned table. The charge is for producing these lists, before taking products
of the conditional lists or constructing the third-step programs.
-/

@[expose] public section

namespace WhichStep.Replay.CouplingSearch

open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel)
open scoped Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The total bit charge of all one-step searches. Only positive cells require
a conditional search. -/
noncomputable def pairBitWork (p : List V → V → ℕ) (h h' : List V) : ℕ :=
  let first := integerEnumeration (p h) (p h')
  bitWork first + ∑ J ∈ first.value,
    ∑ c ∈ (Finset.univ.filter fun c : V × V => J c.1 c.2 ≠ 0),
      bitWork (integerEnumeration (p (h ++ [c.1])) (p (h' ++ [c.2])))

/-- Upper bound for the vertex calls on the first two levels. -/
def pairBudget (v s t D : ℕ) : ℕ :=
  enumerationWork v s * enumerationBits v s D +
    s^(2*s) * (s*s * (enumerationWork v t * enumerationBits v t D))

/-- The lists used to obtain all extreme choices have a polynomial total bit
charge at fixed support bounds. The denominator can have arbitrary bit length. -/
theorem pairBitWork_le {p : List V → V → ℕ} {D s t : ℕ} {h h' : List V}
    (hD : 0 < D) (hp : ∀ h, ∑ i, p h i = D)
    (l : #{i | 0 < p h i} ≤ s) (r : #{j | 0 < p h' j} ≤ s)
    (l' : ∀ i, 0 < p h i → #{a | 0 < p (h ++ [i]) a} ≤ t)
    (r' : ∀ j, 0 < p h' j → #{a | 0 < p (h' ++ [j]) a} ≤ t) :
    let K : TokenKernel V := fun w i => (p w i : ℝ) / D
    (twoStepSearch K h h' : Set (TwoStepLaws V)) = extremeLaws K h h' ∧
      pairBitWork p h h' ≤ pairBudget (Fintype.card V) s t D := by
  let K : TokenKernel V := fun w i => (p w i : ℝ) / D
  have hK : IsRowStochastic K := fun w => law_of_total hD (hp w)
  refine ⟨twoStepSearch_eq hK h h', ?_⟩
  let first := (integerEnumeration (p h) (p h')).value
  let read (J : V → V → ℕ) (x y : V) : ℝ := (J x y : ℝ) / D
  have image : first.image read = couplingSearch (K h) (K h') :=
    integerEnumeration_image _ _ hD
  have inj : Function.Injective read := by
    intro J L eq
    funext x y
    have e := congrFun (congrFun eq x) y
    unfold read at e
    rw [div_left_inj₀ (by positivity : (D : ℝ) ≠ 0)] at e
    exact_mod_cast e
  have pos (w : List V) (i : V) : 0 < K w i ↔ 0 < p w i := by
    simp [K, lt_div_iff₀ (by positivity : (0 : ℝ) < D)]
  have card : #first ≤ s^(2*s) := by
    rw [← Finset.card_image_of_injective _ inj, image]
    exact ((couplingSearchCorrect (hK h) (hK h')).2 s
      (by simpa only [pos] using l) (by simpa only [pos] using r)).2
  refine Nat.add_le_add (integerEnumeration_bounds (hp h) (hp h') l r).2.2
    (le_trans ?_ (Nat.mul_le_mul_right _ card))
  rw [← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro J hj
  have membership : read J ∈ couplingSearch (K h) (K h') := by
    rw [← image]
    exact Finset.mem_image_of_mem read hj
  have vertex := (mem_couplingSearch (hK h) (hK h')).mp membership
  let used := Finset.univ.filter fun c : V × V => J c.1 c.2 ≠ 0
  have possible (c : V × V) (hc : c ∈ used) : 0 < p h c.1 ∧ 0 < p h' c.2 := by
    have hpos : 0 < J c.1 c.2 := Nat.pos_of_ne_zero (Finset.mem_filter.mp hc).2
    have hread : 0 < read J c.1 c.2 := by unfold read; positivity
    exact ⟨(pos h _).mp (hread.trans_le (vertex.1.le_left _ _)),
      (pos h' _).mp (hread.trans_le (vertex.1.le_right _ _))⟩
  have bound : #used ≤ s*s := by
    have sub : used ⊆ cells (p h) (p h') := by
      intro c hc
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (possible c hc).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (possible c hc).2⟩⟩
    apply (Finset.card_le_card sub).trans
    rw [cells, Finset.card_product]
    exact Nat.mul_le_mul l r
  apply le_trans _ (Nat.mul_le_mul_right _ bound)
  rw [← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun c hc =>
    (integerEnumeration_bounds (hp _) (hp _)
      (l' _ (possible c hc).1) (r' _ (possible c hc).2)).2.2

end WhichStep.Replay.CouplingSearch
