module

public import WhichStep.Joint.EarlyGridStatement

/-! # The cost of labels and the schedules they realize -/

@[expose] public section

namespace WhichStep.Joint.EarlyLabels

open Basic.Probability PassGrid EarlySlots
open Classical

noncomputable section

variable {I H X Y R : Type} {m M : ℕ}

/-- Always select the root, and one group at the realized answer of each active site.
The embedding includes sites in the history tree. -/
def selected (idx : I ↪ H) (active : (I → X) → Finset I) (a : I → X) :
    Finset (Option (H × X)) :=
  insert none ((active a).image fun i => some (idx i, a i))

/-- The average area depends just on active sites and the lists in their labels. -/
def labelArea (root : Fin M → Grid m) (list : Y → Fin M → Grid m)
    (A : Finset I) (l : I → Y) : ℝ :=
  (∑ j, PassGrid.area (EarlyGrid.join (insert none (A.image some))
    (fun i => i.elim (root j) (fun u => list (l u) j)))) / M

/-- First decode the active choices, then average area and add the active penalties.
The root is always charged. -/
def tupleScore (live : (I → R) → Finset I) (tag : Y → R)
    (root : Fin M → Grid m) (list : Y → Fin M → Grid m)
    (fixed : ℝ) (fee : Y → ℝ) (l : I → Y) : ℝ :=
  let A := live (fun i => tag (l i))
  labelArea root list A l + (fixed + ∑ i ∈ A, fee (l i))

/-- **Realization from the table of tuple probabilities.** Each label contains a list,
a penalty and a tag determining which choices are active. Inputs are independent between
depths. A fractional answer assignment with small split masses gives one list per group.
The expected slot cost is at most the score on the rounded-down tuple masses plus the
two rounding errors. The conditional draws use the tuple at the answer's own depth only,
and preserve its marginal. -/
def RealizeLabels : Prop :=
  ∀ {D I H X Y R : Type} {T : D → Type} [Fintype D] [DecidableEq D]
    [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [DecidableEq Y] [∀ j, Fintype (T j)] [∀ j, DecidableEq (T j)]
    {m M N n : ℕ} {τ s δ : ℝ},
    0 < m → 0 < M → 0 ≤ τ → 0 ≤ s → (∀ j, Fintype.card (T j) ≤ N) →
    Fintype.card D ≤ n → Fintype.card I + 1 ≤ n → Fintype.card Y ≤ N →
    2 * (n : ℝ) * N * τ ≤ δ → ((n : ℝ) + 1) * n * N * s ≤ δ →
    ∀ (idx : I ↪ H) (depth : I → D) (read : ∀ i, T (depth i) → Y)
      (active : (I → X) → Finset I) (live : (I → R) → Finset I) (key : I → X → R)
      (tag : Y → R) (root : Fin M → Grid m) (list : Y → Fin M → Grid m)
      (d : Option (H × X) → (Fin M → Grid m) → ℝ) (fee : Y → ℝ)
      (p : I → X → ℝ) (u t : ∀ j, T j → ℝ) (J : I → X → Y → ℝ),
      (∀ a, active a = live (fun i => key i (a i))) →
      (∀ x l, d x l ∈ Set.Icc (0 : ℝ) 1) → (∀ y, fee y ∈ Set.Icc (0 : ℝ) 1) →
      (∀ j, IsProbVec (u j)) →
      (∀ j a, 0 ≤ t j a ∧ t j a ≤ u j a ∧ u j a ≤ t j a + s) →
      (∀ i, IsCoupling (p i) (pushMass (read i) (u (depth i))) (J i)) →
      (∀ i x y, J i x y ≠ 0 → key i x = tag y ∧ d (some (idx i, x)) (list y) = fee y) →
      (∀ i x y y', J i x y ≠ 0 → J i x y' ≠ 0 → y ≠ y' → p i x ≤ τ) →
      let labels := fun (z : ∀ j, T j) i => read i (z (depth i))
      let cost := fun z => tupleScore live tag root list (d none root) fee (labels z)
      (∑ z, tensor t z * cost z) ≤ (∑ z, tensor u z * cost z) ∧
      ∃ (K : I → Y → X → ℝ) (σ : Fin M → Option (H × X) → Grid m),
        let W := mixRows (tensor u) (fun z => tensor (fun i => K i (labels z i)))
        (∀ i, IsRowStochastic (K i)) ∧ (∀ j, σ j none = root j) ∧
        (∀ i x, p i x ≠ 0 → ∃ y, J i x y ≠ 0 ∧ ∀ j, σ j (some (idx i, x)) = list y j) ∧
        IsProbVec W ∧ (∀ i, pushMass (fun a => a i) W = p i) ∧
        slotCost W (selected idx active) (EarlyGrid.cost m (selected idx active)) d σ ≤
          (∑ z, tensor t z * cost z) + 2 * δ

end

end WhichStep.Joint.EarlyLabels
