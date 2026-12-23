module

public import WhichStep.Basic.Compatibility
public import WhichStep.Replay.OrderedChancesStatement
public import WhichStep.Replay.UnlikelyTokensStatement

/-! # Statement: few tokens in the first two later steps

A run fails. How often would a changed run succeed on the same noise? For at most four later tokens
the recursion over pairs of histories gives the exact range of the answer. With five later tokens
its ends can be out of reach. This file states how to compute the two ends of the range if few
tokens are possible at the first two later steps. Every later step may have many tokens.

The two runs start from the histories `h` and `h'`, and the first two later steps are drawn by a
pair of choices (`TwoStepLaws`): a joint law of the two first tokens, and for every pair of first
tokens a joint law of the two second tokens. Only finitely many choices matter, those with extreme
joint laws (`extremeLaws`). For each of them the third step is a linear program
(`thirdStepProgram`). Its unknowns are joint laws of the answers to small groups of histories after
two more tokens. From the fourth later step on the recursion gives the value of a pair of histories.

* `HistoryGroups.Fits`: the groups are arranged like a tree and contain every pair of histories
  that the choice uses.
* `RescueFewTokens`: let `h` and `h'` have at most `n₁` possible next tokens, and at most `n₂` after
  each of those. Then there are at most `n₁ ^ (2 n₁) * n₂ ^ (4 n₁ n₂)` extreme choices, and for each
  of them at most `(2 n₁ - 1) n₂` groups of at most `n₂ + 1` histories fit. The least rescue
  probability is the least value of these linear programs, and the greatest is the greatest value of
  the programs for the upper end.

For fixed `n₁` and `n₂` all these numbers are bounded by a polynomial in the number of tokens. The
statement counts the programs, their unknowns and their equations. It has no model of computation,
and it does not say how long it takes to list the extreme choices and the groups. For an algorithm
that takes polynomial time one also needs that a linear program with rational data can be solved in
polynomial time. This is a known theorem of Khachiyan, and it is not used or proved here.
-/

@[expose] public section

namespace WhichStep.Replay

open Set
open scoped Finset
open Basic.Probability (IsCoupling IsRowStochastic)
open Basic.Sequence (TokenKernel)
open Basic.Feasibility (LinearProgram)
open Basic.Compatibility (BagRow BagRunningIntersection bagSeparator pairCostProgram)

universe u

section Definitions

variable {V : Type u}

/-- **A choice for the first two later steps.** The first part is a joint law of the first token of
the run and that of its replay. The second part gives for every pair of first tokens a joint law of
the two second tokens. -/
abbrev TwoStepLaws (V : Type u) : Type u := (V → V → ℝ) × (V → V → V → V → ℝ)

/-- **The extreme choices.** The joint law of the two first tokens is an extreme point of the set of
all joint laws with the given laws of the two tokens. The same holds for the two second tokens after
every pair of first tokens that has positive probability. After the other pairs nothing is drawn. -/
def extremeLaws [Fintype V] (K : TokenKernel V) (h h' : List V) : Set (TwoStepLaws V) :=
  {P | P.1 ∈ {J | IsCoupling (K h) (K h') J}.extremePoints ℝ ∧ ∀ b b',
    (P.1 b b' = 0 → P.2 b b' = 0) ∧ (P.1 b b' ≠ 0 →
      P.2 b b' ∈ {L | IsCoupling (K (h ++ [b])) (K (h' ++ [b'])) L}.extremePoints ℝ)}

/-- The histories after two more tokens: `.inl (b, a)` stands for `h` followed by `b` and `a`, and
`.inr (b, a)` for `h'` followed by `b` and `a`. -/
def twoMore (h h' : List V) : (V × V) ⊕ (V × V) → List V
  | .inl (b, a) => h ++ [b] ++ [a]
  | .inr (b, a) => h' ++ [b] ++ [a]

/-- The cost of a pair of answers at the third later step: the probability that the choice `P` gives
to the two histories, times the value `w` of the two histories after the answers. -/
def thirdStepCost (w : List V → List V → ℝ) (h h' : List V) (P : TwoStepLaws V) :
    (V × V) ⊕ (V × V) → (V × V) ⊕ (V × V) → V → V → ℝ
  | .inl (b, a), .inr (b', a') => fun d d' =>
      P.1 b b' * P.2 b b' a a' * w (h ++ [b] ++ [a] ++ [d]) (h' ++ [b'] ++ [a'] ++ [d'])
  | _, _ => 0

/-- Groups of histories after two more tokens: `group k` for `k < count`, and each group has a
parent. -/
structure HistoryGroups (V : Type u) where
  /-- The number of groups. -/
  count : ℕ
  /-- The members of each group. -/
  group : ℕ → Finset ((V × V) ⊕ (V × V))
  /-- The parent of each group. -/
  parent : ℕ → ℕ

/-- **The groups fit a choice.** Each group meets all earlier groups inside its parent, and every
pair of histories that the choice reaches with positive probability lies in some group. -/
structure HistoryGroups.Fits [DecidableEq V] (G : HistoryGroups V) (P : TwoStepLaws V) : Prop where
  /-- The groups are arranged like a tree. -/
  running : BagRunningIntersection G.group G.parent G.count
  /-- The two histories of every possible pair are together in a group. -/
  covered : ∀ b b' a a', P.1 b b' ≠ 0 → P.2 b b' a a' ≠ 0 →
    ∃ k < G.count, .inl (b, a) ∈ G.group k ∧ .inr (b', a') ∈ G.group k

/-- **The linear program of the third later step.** The unknowns are joint laws of the answers to
the histories of each group. Each answer has the law that `K` gives, and each group agrees with its
parent on the histories that it shares with earlier groups. The cost is the mean of `w` after the
third step when the first two steps are drawn by the choice `P`. -/
def thirdStepProgram [Fintype V] [DecidableEq V] (K : TokenKernel V) (w : List V → List V → ℝ)
    (h h' : List V) (P : TwoStepLaws V) (G : HistoryGroups V) :
    LinearProgram (Σ k : Fin G.count, BagRow V (G.group k))
      (Fin G.count ⊕ (Σ k : Fin G.count, G.group k × V) ⊕
        Σ k : Fin G.count, BagRow V (bagSeparator G.group k)) Empty ℝ :=
  pairCostProgram (fun i => K (twoMore h h' i)) G.group G.parent G.count (thirdStepCost w h h' P)

end Definitions

/-- **Few tokens in the first two later steps.** Two different histories of equal length are both
continued for `3 + j` tokens. Either `j` is at most `2`, or the histories that can be reached from
each of them are ordered from the fourth later token on. At most `n₁` first tokens are possible in
each world, and at most `n₂` second tokens after each of them. Then

* there are at most `n₁ ^ (2 n₁) * n₂ ^ (4 n₁ n₂)` extreme choices for the first two later steps,
* some groups fit each of them, at most `(2 n₁ - 1) n₂` groups of at most `n₂ + 1` histories, and
  their linear program has at most `(2 n₁ - 1) n₂ |V| ^ (n₂ + 1)` unknowns and at most
  `(2 n₁ - 1) n₂ (1 + (n₂ + 1) |V| + |V| ^ (n₂ + 1))` equations,
* the values of the rescue probability form a closed interval. For all groups that fit, its lower
  end is the least value of the linear programs for the lower end of the recursion, and its upper
  end is the greatest value of those for the upper end. -/
def RescueFewTokens : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ {g : List V → ℝ}, (∀ h, g h = 0 ∨ g h = 1) →
    ∀ {h h' : List V}, h.length = h'.length → h ≠ h' →
    ∀ {j : ℕ}, (j ≤ 2 ∨
      OrderedChances K g (h.length + (3 + j)) {w | Reaches K h w} (h.length + 4) ∧
        OrderedChances K g (h.length + (3 + j)) {w | Reaches K h' w} (h.length + 4)) →
    ∀ {n₁ n₂ : ℕ}, #{b | 0 < K h b} ≤ n₁ → #{b | 0 < K h' b} ≤ n₁ →
      (∀ b, 0 < K h b → #{a | 0 < K (h ++ [b]) a} ≤ n₂) →
      (∀ b, 0 < K h' b → #{a | 0 < K (h' ++ [b]) a} ≤ n₂) →
    ((extremeLaws K h h').Finite ∧
      (extremeLaws K h h').ncard ≤ n₁ ^ (2 * n₁) * n₂ ^ (4 * n₁ * n₂)) ∧
    (∀ P ∈ extremeLaws K h h', ∃ G : HistoryGroups V, G.Fits P ∧
      G.count ≤ (2 * n₁ - 1) * n₂ ∧ (∀ k < G.count, #(G.group k) ≤ n₂ + 1) ∧
      Fintype.card (Σ k : Fin G.count, BagRow V (G.group k)) ≤
        (2 * n₁ - 1) * n₂ * Fintype.card V ^ (n₂ + 1) ∧
      Fintype.card (Fin G.count ⊕ (Σ k : Fin G.count, G.group k × V) ⊕
          Σ k : Fin G.count, BagRow V (bagSeparator G.group k)) ≤
        (2 * n₁ - 1) * n₂ *
          (1 + (n₂ + 1) * Fintype.card V + Fintype.card V ^ (n₂ + 1))) ∧
    ∃ low high, low ≤ high ∧ pairValues K (rescues g) (3 + j) h h' = Icc low high ∧
      ∀ G : TwoStepLaws V → HistoryGroups V, (∀ P ∈ extremeLaws K h h', (G P).Fits P) →
        IsLeast (⋃ P ∈ extremeLaws K h h', (thirdStepProgram K
          (pairLow (fun g => {K g}) (fun g => {K g}) (rescues g) j) h h' P (G P)).values) low ∧
        IsGreatest (⋃ P ∈ extremeLaws K h h', (thirdStepProgram K
          (pairHigh (fun g => {K g}) (fun g => {K g}) (rescues g) j) h h' P (G P)).values) high

end WhichStep.Replay
