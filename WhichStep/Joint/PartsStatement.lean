module

public import WhichStep.Joint.CertaintyStatement

/-! # Can one fixed part of a group be enough at every table?

Suppose that at every legal table some small part of a group passes. The part may vary with the
table. It can be chosen once for all if it has only one step, or if every recorded answer stays
possible after an edit. In general it cannot, even for three proposed steps.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability

/-- One paid edit. If at every legal table some member of the group passes alone, then one fixed
member passes alone at every legal table. The backward pass finds it. For a pair this member is
a fixed proper part. No condition on the support is needed. -/
def OneEdit : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V}, IsRowStochastic K →
  ∀ {s : Fin T → V}, Observed K s → ∀ {g : List V → Bool}, g (List.ofFn s) = false →
  ∀ C : Finset (Fin T),
    (Force K s g C T [] 1 ↔ ∃ i ∈ C, Force K s g {i} T [] 1) ∧
    ((∀ u, Legal K s u → Within g C 1 u) ↔ ∃ i ∈ C, ∀ u, Legal K s u → Pass g {i} u)

/-- Any budget, if the recorded answers stay possible after every history of the same length.
If at every legal table some part of at most `k` steps passes, then one fixed part of at most
`k` steps passes at every legal table. -/
def FixedPart : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V}, IsRowStochastic K →
  ∀ {s : Fin T → V}, Observed K s → ∀ {g : List V → Bool}, g (List.ofFn s) = false →
  RecordedPossible K s → ∀ (C : Finset (Fin T)) (k : ℕ),
    (∀ u, Legal K s u → Within g C k u) ↔
      ∃ D ⊆ C, D.card ≤ k ∧ ∀ u, Legal K s u → Pass g D u

namespace Parts

/-- The law of the next token. After a nonzero first token the second one is `1` or `2` with
equal probability. Every other answer is `0`. -/
noncomputable def kernel : TokenKernel (Fin 3) := fun h b =>
  if ∃ a, a ≠ 0 ∧ h = [a] then (if b = 0 then 0 else 1 / 2) else (if b = 0 then 1 else 0)

/-- Only the transcripts `1110` and `1201` succeed. -/
def success (h : List (Fin 3)) : Bool := decide (h = [1, 1, 1, 0] ∨ h = [1, 2, 0, 1])

/-- The recorded run. -/
def record : Fin 4 → Fin 3 := fun _ => 0

end Parts

/-- Four steps, three tokens and the record `0000`. The first, third and fourth step pass with
two edits at every legal table. The table decides which two: the first and the third if the
second step answers `1` after the token `1`, the first and the fourth if it answers `2`. In each
case the other pair fails. So no fixed proper part of the group passes at every table. -/
def PartVaries : Prop :=
  IsRowStochastic Parts.kernel ∧ Observed Parts.kernel Parts.record ∧
  Parts.success (List.ofFn Parts.record) = false ∧
  Force Parts.kernel Parts.record Parts.success {0, 2, 3} 4 [] 2 ∧
  (∀ u, Legal Parts.kernel Parts.record u →
    (u [1] = 1 ∧ Pass Parts.success ({0, 2} : Finset (Fin 4)) u ∧
      ¬ Pass Parts.success ({0, 3} : Finset (Fin 4)) u) ∨
    (u [1] = 2 ∧ Pass Parts.success ({0, 3} : Finset (Fin 4)) u ∧
      ¬ Pass Parts.success ({0, 2} : Finset (Fin 4)) u)) ∧
  ∀ D ⊂ ({0, 2, 3} : Finset (Fin 4)),
    ¬ ∀ u, Legal Parts.kernel Parts.record u → Pass Parts.success D u

end WhichStep.Joint
