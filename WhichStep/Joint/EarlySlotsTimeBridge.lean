module

public import WhichStep.Joint.EarlySlotsCodes

/-! # Uniqueness of the computed schedule labels -/

@[expose] public section

namespace WhichStep.Joint.EarlySlots.Penalty

open Basic.Sequence PassGrid
open scoped Classical

/-- Integer charges computed from the grid polytope must coincide with the charge
values and the finite label codes of any witness of the bounded pass theorem.
Clipping the returned numerator to form a finite index preserves that code. -/
theorem matchesLabels {V X I H S : Type} [Fintype V] {T m M N : ℕ}
    {K : TokenKernel V} {s : Fin T → V} {r : Fin T}
    {B : Option (H × X) → Finset (Fin r → V)} {f : (Fin r → V) → V → ℝ → ℝ}
    {k : Option (H × X) → (Fin M → Grid m) → ℕ}
    {charge : Option (H × X) → (Fin M → Grid m) → ℝ}
    {pen : I → X → (Fin M → Grid m) → Fin (N + 1)} {idx : I ↪ H} {tag : I → X → Option S}
    (hN : 0 < N) (output : RoundedCharge (EarlyGrid.feasible K s r m B f) N
      (fun x l => (k x l : ℝ) / N))
    (values : ∀ x l, ∃ v, IsLeast (chargeValues K s r B f x l) v ∧
      ⌈(N : ℝ) * v⌉₊ ≤ N ∧ charge x l = (⌈(N : ℝ) * v⌉₊ : ℝ) / N)
    (labels : ∀ i x l, charge (some (idx i, x)) l = fee (encode tag pen i x l)) :
    (∀ x l, charge x l = (k x l : ℝ) / N) ∧
      (∀ i x, pen i x = (fun l =>
        ⟨min (k (some (idx i, x)) l) N, Nat.lt_succ_of_le (min_le_right _ _)⟩)) := by
  have eq (x l) : charge x l = (k x l : ℝ) / N := by
    obtain ⟨a, ha, _, va⟩ := values x l
    obtain ⟨b, hb, _, vb⟩ := chargeProgram hN output x l
    rw [va, ha.unique hb]
    exact vb.symm
  refine ⟨eq, fun i x => funext fun l => Fin.ext ?_⟩
  have same := (labels i x l).symm.trans (eq _ _)
  change ((pen i x l).val : ℝ) / N = (k (some (idx i, x)) l : ℝ) / N at same
  have int : (pen i x l).val = k (some (idx i, x)) l := by
    exact_mod_cast (div_left_inj₀ (by positivity : (N : ℝ) ≠ 0)).mp same
  exact (min_eq_left (Nat.le_of_lt_succ (pen i x l).isLt)).symm.trans
    (congrArg (min · N) int)

end WhichStep.Joint.EarlySlots.Penalty
