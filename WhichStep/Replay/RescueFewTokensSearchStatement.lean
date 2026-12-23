module

public import WhichStep.Replay.RescueCouplingSearchStatement
public import WhichStep.Replay.RescueFewTokensStatement

/-! # A finite search for the linear programs after two small supports -/

@[expose] public section

namespace WhichStep.Replay

open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel)
open Basic.Compatibility (bagSeparator)
open scoped Finset

universe u

namespace HistoryGroups

/-- At most R groups, each listing W histories or blanks and one parent index. -/
abbrev ThirdStepCode (V : Type u) (R W : ℕ) :=
  Fin (R + 1) × (Fin R → Fin (R + 1) × (Fin W → Option ((V × V) ⊕ (V × V))))

variable {V : Type u} [DecidableEq V] {R W : ℕ}

/-- Read the group count, the histories in every group and the parent indices. -/
def decode (c : ThirdStepCode V R W) : HistoryGroups V where
  count := c.1
  group k := if h : k < R then (Finset.univ.image (c.2 ⟨k,h⟩).2).eraseNone else ∅
  parent k := if h : k < R then (c.2 ⟨k,h⟩).1 else 0

variable [Fintype V]

/-- Check all parent links and all used pairs against the bounded list of groups. -/
noncomputable def checkFit (P : TwoStepLaws V) (G : HistoryGroups V) : Bool :=
  let link (k : ℕ) := decide (0 < k →
    G.parent k < k ∧ bagSeparator G.group k ⊆ G.group (G.parent k))
  let hit (b b' a a' : V) := decide (∃ k ∈ Finset.range G.count,
    Sum.inl (b,a) ∈ G.group k ∧ Sum.inr (b',a') ∈ G.group k)
  let pair (b b' a a' : V) := decide (P.1 b b' ≠ 0 → P.2 b b' a a' ≠ 0 →
    hit b b' a a' = true)
  decide (∀ k ∈ Finset.range G.count, link k = true) &&
    decide (∀ b b' a a', pair b b' a a' = true)

/-- Select the first valid grouping in a fixed enumeration. The empty grouping
is returned on failure. A valid grouping exists for every extreme choice with
the two given support bounds. -/
noncomputable def search (R W : ℕ) (P : TwoStepLaws V) : HistoryGroups V :=
  let codes := (Finset.univ : Finset (ThirdStepCode V R W)).filter fun c => checkFit P (decode c)
  decode (codes.toList.headD (0,fun _ => (0,fun _ => none)))

end HistoryGroups

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- For each first-step coupling, take the product of the second-step lists
on the pairs of positive probability. The other pairs have just the zero choice. -/
noncomputable def twoStepSearch (K : TokenKernel V) (h h' : List V) : Finset (TwoStepLaws V) :=
  (couplingSearch (K h) (K h')).biUnion fun J =>
    (Fintype.piFinset (fun c : V × V =>
      if J c.1 c.2 = 0 then {0} else couplingSearch (K (h ++ [c.1])) (K (h' ++ [c.2])))).image
        fun L => (J,fun b b' => L (b,b'))

/-- With two bounded initial supports, the two-step search lists exactly the
extreme choices, and the grouping search finds a valid grouping for each one.
Each resulting linear program is enough for both ends after changing its cost.
The counts concern candidate lists, independently of the cost of solving the LPs. -/
def RescueFewTokensSearch : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ {h h' : List V} {n₁ n₂ : ℕ}, #{b | 0 < K h b} ≤ n₁ → #{b | 0 < K h' b} ≤ n₁ →
      (∀ b, 0 < K h b → #{a | 0 < K (h ++ [b]) a} ≤ n₂) →
      (∀ b, 0 < K h' b → #{a | 0 < K (h' ++ [b]) a} ≤ n₂) →
    let R := (2 * n₁ - 1) * n₂
    let W := n₂ + 1
    let G := HistoryGroups.search R W (V := V)
    (twoStepSearch K h h' : Set (TwoStepLaws V)) = extremeLaws K h h' ∧
    #(twoStepSearch K h h') ≤ n₁ ^ (2 * n₁) * n₂ ^ (4 * n₁ * n₂) ∧
    Fintype.card (HistoryGroups.ThirdStepCode V R W) =
      (R + 1) * ((R + 1) * (2 * Fintype.card V ^ 2 + 1) ^ W) ^ R ∧
    ∀ P ∈ twoStepSearch K h h', (G P).Fits P ∧ (G P).count ≤ R ∧
      ∀ k < (G P).count, #((G P).group k) ≤ W

end WhichStep.Replay
