module

public import WhichStep.Basic.Coupling2
public import WhichStep.Replay.RescueFewTokensStatement

/-! # Few tokens in the first two later steps: the choices and their groups

`RescueFewTokensStatement` computes the range of the rescue probability by one linear program for
every extreme choice of the joint laws of the first two later steps (`extremeLaws`). This file
counts the choices and builds the groups of histories for the programs.

* `ncard_extremeLaws_le`: if at most `n₁` first tokens and then at most `n₂` second tokens are
  possible, there are at most `n₁ ^ (2 n₁) * n₂ ^ (4 n₁ n₂)` extreme choices.
* `exists_groups_fit`: for every extreme choice some groups fit, at most `(2 n₁ - 1) n₂` groups of
  at most `n₂ + 1` histories.

*Why.* The pairs of tokens that an extreme joint law uses have no cycles. So the used pairs of
first tokens form a forest with at most `2 n₁ - 1` edges. For each of them the used pairs of second
tokens form a forest too, and a chain of `n₂` groups leads from the histories after the first
token of the run to those after the first token of the replay.
-/

@[expose] public section

namespace WhichStep.Replay

open Set
open scoped Finset
open Basic.Combinatorics (CellForest)
open Basic.Probability (IsCoupling IsRowStochastic)
open Basic.Sequence (TokenKernel)
open Basic.Compatibility (BagRow bagSeparator exists_groupTree_of_forests pairCostProgramSize)
open Basic.Coupling (cellForest_of_extreme ncard_extreme_couplings_le)

universe u

variable {V : Type u} [Fintype V] {K : TokenKernel V} {h h' : List V} {n₁ n₂ : ℕ}

/-- The pairs of first tokens that a choice uses. -/
private noncomputable def usedPairs (J : V → V → ℝ) : Finset (V × V) :=
  Finset.univ.filter fun c => J c.1 c.2 ≠ 0

private theorem mem_usedPairs {J : V → V → ℝ} {c : V × V} : c ∈ usedPairs J ↔ J c.1 c.2 ≠ 0 := by
  simp [usedPairs]

/-- A pair with positive probability consists of possible tokens. -/
private theorem possible_of_ne_zero {p q : V → ℝ} {J : V → V → ℝ} (hJ : IsCoupling p q J) {b b' : V}
    (ne : J b b' ≠ 0) : 0 < p b ∧ 0 < q b' := by
  have pos : 0 < J b b' := lt_of_le_of_ne (hJ.nonneg b b') ne.symm
  exact ⟨pos.trans_le (hJ.le_left b b'), pos.trans_le (hJ.le_right b b')⟩

variable [DecidableEq V]

/-- **An extreme joint law uses few pairs.** With at most `n` possible tokens on each side it uses
at most `2 n - 1` pairs. -/
private theorem card_usedPairs_add_one_le {p q : V → ℝ} (hp : ∑ b, p b = 1) {n : ℕ}
    (left : #{b | 0 < p b} ≤ n) (right : #{b | 0 < q b} ≤ n) {J : V → V → ℝ}
    (extreme : J ∈ {J | IsCoupling p q J}.extremePoints ℝ) : #(usedPairs J) + 1 ≤ 2 * n := by
  have forest : CellForest (usedPairs J) := cellForest_of_extreme hp extreme
  have coupled : IsCoupling p q J := extreme.1
  have some : (usedPairs J).Nonempty := by
    by_contra! none
    have zero (b b' : V) : J b b' = 0 := by
      by_contra ne
      have mem : (b, b') ∈ usedPairs J := mem_usedPairs.mpr ne
      rw [none] at mem
      exact Finset.notMem_empty _ mem
    have total := (Finset.sum_congr rfl fun b _ => coupled.row b).trans hp
    simp [zero] at total
  have rows : #((usedPairs J).image Prod.fst) ≤ #{b | 0 < p b} :=
    Finset.card_le_card (Finset.image_subset_iff.mpr fun c hc => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (possible_of_ne_zero coupled (mem_usedPairs.mp hc)).1⟩)
  have columns : #((usedPairs J).image Prod.snd) ≤ #{b | 0 < q b} :=
    Finset.card_le_card (Finset.image_subset_iff.mpr fun c hc => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (possible_of_ne_zero coupled (mem_usedPairs.mp hc)).2⟩)
  have := forest _ Finset.Subset.rfl some
  omega

/-- **There are few extreme choices.** -/
theorem ncard_extremeLaws_le (hK : IsRowStochastic K) (left₁ : #{b | 0 < K h b} ≤ n₁)
    (right₁ : #{b | 0 < K h' b} ≤ n₁)
    (left₂ : ∀ b, 0 < K h b → #{a | 0 < K (h ++ [b]) a} ≤ n₂)
    (right₂ : ∀ b, 0 < K h' b → #{a | 0 < K (h' ++ [b]) a} ≤ n₂) :
    (extremeLaws K h h').Finite ∧
      (extremeLaws K h h').ncard ≤ n₁ ^ (2 * n₁) * n₂ ^ (4 * n₁ * n₂) := by
  classical
  obtain ⟨finite₁, few₁⟩ := ncard_extreme_couplings_le (hK h) (hK h') left₁ right₁
  have pos₂ : 0 < n₂ := by
    obtain ⟨b, hb⟩ := (hK h).exists_pos
    obtain ⟨a, ha⟩ := (hK (h ++ [b])).exists_pos
    exact (Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩).trans_le
      (left₂ b hb)
  -- the choices for the second step if the first one is drawn from `J`
  let next (J : V → V → ℝ) (c : V × V) : Set (V → V → ℝ) :=
    if J c.1 c.2 = 0 then {0}
    else {L | IsCoupling (K (h ++ [c.1])) (K (h' ++ [c.2])) L}.extremePoints ℝ
  have next_few {J : V → V → ℝ} (hJ : IsCoupling (K h) (K h') J) (c : V × V) :
      (next J c).Finite ∧
        (next J c).ncard ≤ if J c.1 c.2 ≠ 0 then n₂ ^ (2 * n₂) else 1 := by
    by_cases zero : J c.1 c.2 = 0
    · simp [next, zero]
    · obtain ⟨pos, pos'⟩ := possible_of_ne_zero hJ zero
      simpa [next, zero] using ncard_extreme_couplings_le (hK (h ++ [c.1])) (hK (h' ++ [c.2]))
        (left₂ _ pos) (right₂ _ pos')
  let table (J : V → V → ℝ) (c : V × V) : Finset (V → V → ℝ) :=
    if fin : (next J c).Finite then fin.toFinset else ∅
  let choices : Finset (TwoStepLaws V) := finite₁.toFinset.biUnion fun J =>
    (Fintype.piFinset (table J)).image fun L => (J, fun b b' => L (b, b'))
  have sub : extremeLaws K h h' ⊆ choices := by
    rintro ⟨J, L⟩ ⟨hJ, hL⟩
    refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨J, finite₁.mem_toFinset.mpr hJ,
      Finset.mem_image.mpr ⟨fun c => L c.1 c.2, Fintype.mem_piFinset.mpr fun c => ?_, rfl⟩⟩)
    have fin := (next_few hJ.1 c).1
    simp only [table, dite_eq_left fin, Finite.mem_toFinset, next]
    split
    · exact (hL c.1 c.2).1 ‹_›
    · exact (hL c.1 c.2).2 ‹_›
  refine ⟨choices.finite_toSet.subset sub, ?_⟩
  have few₂ : ∀ J ∈ finite₁.toFinset, #((Fintype.piFinset (table J)).image fun L =>
      ((J, fun b b' => L (b, b')) : TwoStepLaws V)) ≤ n₂ ^ (4 * n₁ * n₂) := by
    intro J hJ
    have extreme := finite₁.mem_toFinset.mp hJ
    have used := card_usedPairs_add_one_le (hK h).sum_eq_one left₁ right₁ extreme
    calc _ ≤ ∏ c, #(table J c) := Finset.card_image_le.trans_eq (Fintype.card_piFinset _)
      _ ≤ ∏ c : V × V, if J c.1 c.2 ≠ 0 then n₂ ^ (2 * n₂) else 1 :=
        Finset.prod_le_prod fun c _ => by
          obtain ⟨fin, le⟩ := next_few extreme.1 c
          simp only [table, dite_eq_left fin]
          rwa [← ncard_eq_toFinset_card _ fin]
      _ = (n₂ ^ (2 * n₂)) ^ #(usedPairs J) := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, usedPairs]
      _ = n₂ ^ (2 * n₂ * #(usedPairs J)) := (pow_mul _ _ _).symm
      _ ≤ n₂ ^ (4 * n₁ * n₂) := Nat.pow_le_pow_right pos₂ (by nlinarith)
  calc (extremeLaws K h h').ncard ≤ #choices := by
        rw [← ncard_coe_finset]
        exact ncard_le_ncard sub choices.finite_toSet
    _ ≤ #finite₁.toFinset * n₂ ^ (4 * n₁ * n₂) := Finset.card_biUnion_le_card_mul _ _ _ few₂
    _ ≤ n₁ ^ (2 * n₁) * n₂ ^ (4 * n₁ * n₂) := by
        rw [← ncard_eq_toFinset_card _ finite₁]
        exact Nat.mul_le_mul_right _ few₁

/-- **Small groups fit.** For every extreme choice there are at most `(2 n₁ - 1) n₂` groups of at
most `n₂ + 1` histories that fit it, and the size of their linear program is bounded. -/
theorem exists_groups_fit (hK : IsRowStochastic K) (left₁ : #{b | 0 < K h b} ≤ n₁)
    (right₁ : #{b | 0 < K h' b} ≤ n₁)
    (left₂ : ∀ b, 0 < K h b → #{a | 0 < K (h ++ [b]) a} ≤ n₂)
    (right₂ : ∀ b, 0 < K h' b → #{a | 0 < K (h' ++ [b]) a} ≤ n₂) {P : TwoStepLaws V}
    (hP : P ∈ extremeLaws K h h') :
    ∃ G : HistoryGroups V, G.Fits P ∧ G.count ≤ (2 * n₁ - 1) * n₂ ∧
      (∀ k < G.count, #(G.group k) ≤ n₂ + 1) ∧
      Fintype.card (Σ k : Fin G.count, BagRow V (G.group k)) ≤
        (2 * n₁ - 1) * n₂ * Fintype.card V ^ (n₂ + 1) ∧
      Fintype.card (Fin G.count ⊕ (Σ k : Fin G.count, G.group k × V) ⊕
          Σ k : Fin G.count, BagRow V (bagSeparator G.group k)) ≤
        (2 * n₁ - 1) * n₂ *
          (1 + (n₂ + 1) * Fintype.card V + Fintype.card V ^ (n₂ + 1)) := by
  classical
  obtain ⟨extreme, next⟩ := hP
  have coupled : IsCoupling (K h) (K h') P.1 := extreme.1
  obtain ⟨b₀, hb₀⟩ := (hK h).exists_pos
  have : Nonempty V := ⟨b₀⟩
  have pos₂ : 0 < n₂ := by
    obtain ⟨a, ha⟩ := (hK (h ++ [b₀])).exists_pos
    exact (Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩).trans_le
      (left₂ b₀ hb₀)
  obtain ⟨l, tree, len, small, used⟩ := exists_groupTree_of_forests (S := usedPairs P.1)
    (cellForest_of_extreme (hK h).sum_eq_one extreme) (L := fun c => usedPairs (P.2 c.1 c.2))
    (fun c hc => cellForest_of_extreme (hK (h ++ [c.1])).sum_eq_one
      ((next c.1 c.2).2 (mem_usedPairs.mp hc))) pos₂
    (A := fun b => {a | 0 < K (h ++ [b]) a}) (B := fun b => {a | 0 < K (h' ++ [b]) a})
    (fun c hc => left₂ _ (possible_of_ne_zero coupled (mem_usedPairs.mp hc)).1)
    (fun c hc => right₂ _ (possible_of_ne_zero coupled (mem_usedPairs.mp hc)).2)
  obtain ⟨bags, parent, running, mem, index⟩ := tree.exists_running
  have width : ∀ k < l.length, #(bags k) ≤ n₂ + 1 := fun k hk => small _ (mem k hk)
  have count : l.length ≤ (2 * n₁ - 1) * n₂ := by
    have := card_usedPairs_add_one_le (hK h).sum_eq_one left₁ right₁ extreme
    rw [len]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨unknowns, equations, -⟩ := pairCostProgramSize (V := V) bags l.length (n₂ + 1) width
  refine ⟨⟨l.length, bags, parent⟩, ⟨running, fun b b' a a' ne ne' => ?_⟩, count, width,
    unknowns.trans (Nat.mul_le_mul_right _ count), equations.trans (Nat.mul_le_mul_right _ count)⟩
  obtain ⟨pos, pos'⟩ := possible_of_ne_zero ((next b b').2 ne).1 ne'
  obtain ⟨G, hG, here, here'⟩ := used (b, b') (mem_usedPairs.mpr ne) a
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, pos⟩) a'
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, pos'⟩) (mem_usedPairs.mpr ne')
  obtain ⟨k, hk, rfl⟩ := index G hG
  exact ⟨k, hk, here, here'⟩

end WhichStep.Replay
