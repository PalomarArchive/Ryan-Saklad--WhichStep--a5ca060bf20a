module

public import WhichStep.Joint.EarlySlotsStatement
public import WhichStep.Joint.PassEnvelopeStatement
public import WhichStep.Joint.PassGridStatement

/-! # Grids for disjoint groups selected by a random earlier row -/

@[expose] public section

namespace WhichStep.Joint.EarlyGrid

open Basic.Sequence Basic.Probability PassGrid EarlySlots

noncomputable section

open Classical

variable {X Z V H : Type} {T m : ℕ}

/-- Histories outside a selected group contribute the zero profile. -/
def mask (A : Finset H) (f : H → V → ℝ → ℝ) (h : H) (b : V) (t : ℝ) : ℝ :=
  if h ∈ A then f h b t else 0

/-- Take the largest height of the selected grids in each column.
An empty selection gives height zero. -/
def join (A : Finset X) (y : X → Grid m) : Grid m :=
  ⟨fun j => A.sup fun x => (y x).val j, fun _ j le =>
    Finset.sup_le fun x hx => ((y x).property le).trans
      (Finset.le_sup (f := fun i => (y i).val j) hx)⟩

/-- The area depends only on the grids selected by the previous answers. -/
def cost (m : ℕ) (S : Z → Finset X) (z : Z) (y : X → Grid m) : ℝ :=
  area (join (S z) y)

/-- Possible grid marginals for group `x`. The LP imposes coverage only on histories in
the group. Rows outside that group have no extra constraints beyond the posterior caps. -/
def feasible [Fintype V] (K : TokenKernel V) (s : Fin T → V) (r : Fin T) (m : ℕ)
    (B : X → Finset (Fin r → V)) (f : (Fin r → V) → V → ℝ → ℝ) (x : X) :
    Set (Grid m → ℝ) :=
  {w | ∃ a, EnvelopeLP K s r (fits (mask (B x) f)) w a}

/-- Expected cost of one row law chosen independently of the earlier answers. -/
def rowCost [Fintype H] [DecidableEq H] [Nonempty H] [Fintype Z] [Fintype V]
    (B : X → Finset H) (S : Z → Finset X) (p : Z → ℝ) (f : H → V → ℝ → ℝ)
    (q : (H → V) → ℝ) : ℝ :=
  ∑ z, p z * ∑ w, q w * value (mask ((S z).biUnion B) f) w

/-- A law of all group grids costs at most twice the mesh more than the posterior row
from which it is built. Conversely each admissible grid law can be implemented by a single
posterior row law of no greater cost. The draw of that row is independent of the earlier
answers, whose joint law may include any prescribed dependence. -/
def Transfers : Prop :=
  ∀ {X Z V : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Z]
    [Fintype V] [Inhabited V] {T m : ℕ} {K : TokenKernel V} {s : Fin T → V} {r : Fin T}
    {B : X → Finset (Fin r → V)} {f : (Fin r → V) → V → ℝ → ℝ},
    0 < m → (∀ h b, IsProfile (f h b)) → Pairwise (fun x y => Disjoint (B x) (B y)) →
    ∀ S : Z → Finset X,
    (∀ q, PosteriorRow K s r q → ∃ w, Admits (feasible K s r m B f) w ∧
      ∀ p, IsProbVec p → vectorCost p (cost m S) w ≤ rowCost B S p f q + 2 / m) ∧
    (∀ w, Admits (feasible K s r m B f) w → ∀ p, IsProbVec p →
      ∃ q, PosteriorRow K s r q ∧ rowCost B S p f q ≤ vectorCost p (cost m S) w)

end

end WhichStep.Joint.EarlyGrid
