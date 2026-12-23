module

public import WhichStep.Replay.RescueFewTokensSearchStatement

/-! # Flow equations for both rescue endpoints after two steps of small support

An explicit third-step assignment is followed by pairs of histories. A new variable
records each possible next pair, with the corresponding parent mass. A marginal
equation for a child therefore has just one coefficient from the kernel. No value
of a backward recursion is needed as input to this program.
-/

@[expose] public section

namespace WhichStep.Replay.FewTime

open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel)
open Basic.Feasibility (LinearProgram)
open Basic.Compatibility (BagRow)
open scoped Finset

/-- A linear program in which each column is charged for a finite family of pairs of
histories. Its cost is specified by the terminal function in `PairFlow.program`. -/
structure PairFlow (V : Type) where
  Col : Type
  Eqn : Type
  Labels : Type
  [finiteCol : Fintype Col]
  [finiteEqn : Fintype Eqn]
  [finiteLabels : Fintype Labels]
  fallback : List V
  rules : LinearProgram Col Eqn Empty ℝ
  weight : Col → Labels → ℝ
  left : Col → Labels → List V
  right : Col → Labels → List V

attribute [instance] PairFlow.finiteCol PairFlow.finiteEqn PairFlow.finiteLabels

namespace PairFlow

variable {V : Type} (P : PairFlow V)

/-- The cost per unit mass of a column is the sum over its labels. -/
noncomputable def program (c : List V → List V → ℝ) : LinearProgram P.Col P.Eqn Empty ℝ :=
  { P.rules with cost := fun a => ∑ i, P.weight a i * c (P.left a i) (P.right a i) }

/-- The row, column and label counts controlling expansion. -/
def size := Fintype.card P.Eqn + Fintype.card P.Col +
  Fintype.card P.Col * Fintype.card P.Labels

/-- Extend a flow by one step. Each parent column has one table of child masses
per label. Its row and column sums equal the parent mass times the kernel laws. -/
noncomputable abbrev extend [Fintype V] (K : TokenKernel V) : PairFlow V := by
  classical
  exact {
    Col := P.Col ⊕ P.Col × P.Labels × V × V
    Eqn := P.Eqn ⊕ P.Col × P.Labels × (V ⊕ V)
    Labels := Unit
    fallback := P.fallback
    rules := {
      eqRow := fun e j => match e, j with
        | .inl e, .inl a => P.rules.eqRow e a
        | .inl _, .inr _ => 0
        | .inr (a, i, .inl b), .inl d => if d = a then -K (P.left a i) b else 0
        | .inr (a, i, .inr b), .inl d => if d = a then -K (P.right a i) b else 0
        | .inr (a, i, .inl b), .inr (d, k, x, _) =>
            if d = a then if k = i then if x = b then 1 else 0 else 0 else 0
        | .inr (a, i, .inr b), .inr (d, k, _, y) =>
            if d = a then if k = i then if y = b then 1 else 0 else 0 else 0
      eqRhs := Sum.elim P.rules.eqRhs (fun _ => 0)
      leRow := fun e => e.elim
      leRhs := fun e => e.elim
      cost := fun _ => 0 }
    weight := fun j _ => match j with
      | .inl _ => 0
      | .inr (a, i, _, _) => P.weight a i
    left := fun j _ => match j with
      | .inl _ => P.fallback
      | .inr (a, i, x, _) => P.left a i ++ [x]
    right := fun j _ => match j with
      | .inl _ => P.fallback
      | .inr (a, i, _, y) => P.right a i ++ [y] }

/-- Append all the remaining transitions. -/
noncomputable def unroll [Fintype V] (P : PairFlow V) (K : TokenKernel V) : ℕ → PairFlow V
  | 0 => P
  | j + 1 => unroll (P.extend K) K j

end PairFlow

variable {V : Type} [Fintype V] [DecidableEq V]

/-- All histories reachable in two steps, indexed by the two tokens. -/
noncomputable def branches (K : TokenKernel V) (h : List V) : Finset (V × V) :=
  (Finset.univ.filter fun b => 0 < K h b).biUnion fun b =>
    (Finset.univ.filter fun a => 0 < K (h ++ [b]) a).image (b, ·)

/-- A single group of histories suffices when both earlier supports are bounded. -/
noncomputable def group (K : TokenKernel V) (h h' : List V) : Finset ((V × V) ⊕ (V × V)) :=
  (branches K h).disjSum (branches K h')

noncomputable def together (K : TokenKernel V) (h h' : List V) : HistoryGroups V :=
  ⟨1, fun _ => group K h h', fun _ => 0⟩

/-- The third-step program, with a label for each pair in the one group. -/
noncomputable abbrev initial (K : TokenKernel V) (h h' : List V) (P : TwoStepLaws V) :
    PairFlow V where
  Col := Σ k : Fin (together K h h').count, BagRow V ((together K h h').group k)
  Eqn := _
  Labels := group K h h' × group K h h'
  fallback := h
  rules := thirdStepProgram K (fun _ _ => 0) h h' P (together K h h')
  weight := fun z ij => thirdStepCost (fun _ _ => 1) h h' P ij.1 ij.2
    (z.2 ij.1) (z.2 ij.2)
  left := fun z ij => twoMore h h' ij.1 ++ [z.2 ij.1]
  right := fun z ij => twoMore h h' ij.2 ++ [z.2 ij.2]

/-- All values of the explicit programs, which have no backward recursion in their data. -/
noncomputable def costs (K : TokenKernel V) (h h' : List V)
    (c : List V → List V → ℝ) (j : ℕ) : Set ℝ :=
  ⋃ P ∈ twoStepSearch K h h', (((initial K h h' P).unroll K j).program c).values

/-- For two distinct histories of equal length and a binary outcome, one family
of linear programs gives both endpoints of the rescue interval. The continuation
has three to five steps, or both reachable trees satisfy `OrderedChances` from
four steps beyond the starting histories. -/
def ExactFlow : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ {g : List V → ℝ}, (∀ h, g h = 0 ∨ g h = 1) →
    ∀ {h h' : List V}, h.length = h'.length → h ≠ h' →
    ∀ {j : ℕ}, (j ≤ 2 ∨
      OrderedChances K g (h.length + (3 + j)) {w | Reaches K h w} (h.length + 4) ∧
      OrderedChances K g (h.length + (3 + j)) {w | Reaches K h' w} (h.length + 4)) →
    ∃ low high, pairValues K (rescues g) (3 + j) h h' = Set.Icc low high ∧
      IsLeast (costs K h h' (rescues g) j) low ∧ IsGreatest (costs K h h' (rescues g) j) high

end WhichStep.Replay.FewTime
