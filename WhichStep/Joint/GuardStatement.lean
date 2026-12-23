module

public import WhichStep.Joint.FamilyStatement

/-! # A pair of backward tests for antichains -/

@[expose] public section

namespace WhichStep.Joint

open Structural Basic.Sequence Basic.Probability

variable {V : Type} {T : ℕ} {g : List V → Bool} {K : TokenKernel V}
    {s : Fin T → V} {v : Version} {F : Family T} {u : List V → V}

open Classical in
/-- Record an edit only when the child is neither a hold nor natural. -/
noncomputable def charge (s : Fin T → V) (i : Fin T) (J : Finset (Fin T)) (a b : V) :
    Finset (Fin T) :=
  if a = s i ∨ a = b then J else insert i J

/-- At each row choose a natural response, then inspect every child. At a
successful leaf the set of edits must contain a suitable family member. -/
def guardTree (Q : List V → (V → Prop) → Prop) (s : Fin T → V)
    (g : List V → Bool) (v : Version) (F : Family T) :
    ℕ → List V → Finset (Fin T) → Prop
  | 0, h, J => g h = true → Covers v F J
  | n + 1, h, J =>
    ∃ i : Fin T, h.length = i.val ∧ Q h (fun b => ∀ a,
      guardTree Q s g v F n (h ++ [a]) (charge s i J a b))

abbrev someGuard (K : TokenKernel V) (s : Fin T → V) :=
  guardTree (fun h P => ∃ b, Allowed K s h b ∧ P b) s

abbrev allGuard (K : TokenKernel V) (s : Fin T → V) :=
  guardTree (fun h P => ∀ b, Allowed K s h b → P b) s

abbrev tableGuard (u : List V → V) (s : Fin T → V) :=
  guardTree (fun h P => P (u h)) s

/-- Both quantifier orders by a backward computation that needs no
enumeration of response tables or refinements. -/
def FamilyBackward : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] [Nontrivial V] {T : ℕ}
    {K : TokenKernel V}, IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
    ∀ {g : List V → Bool}, g (List.ofFn s) = false →
    ∀ (v : Version) (F : Family T), ProperFamily F →
      (RealizesFamily v g F (PossibleOnRun K s) ↔ Eligible v F ∧ someGuard K s g v F T [] ∅) ∧
      (RealizesFamily v g F (Sure K s) ↔ Eligible v F ∧ allGuard K s g v F T [] ∅)

end WhichStep.Joint
