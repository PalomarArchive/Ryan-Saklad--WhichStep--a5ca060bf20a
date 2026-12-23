module

public import WhichStep.Joint.EarlyLabelsProgramStatement
public import WhichStep.Joint.PassHall

/-! # Projecting the guessed schedules to their tuple probabilities -/

@[expose] public section

namespace WhichStep.Joint.EarlyLabels

open Basic.Sequence Basic.Probability
open EarlySlots EarlyComponents Matrix Finset
open scoped Classical

set_option synthInstance.maxSize 512

variable {I X Y L A : Type}

/-- One site's allocation constraints are exactly the weighted subset inequalities.
Splitting a small answer cannot make its mass available twice. -/
theorem allocation_iff [Fintype X] [Fintype Y] (b : X → ℝ)
    (code : X → L → Y) (list : Y → L) (forced : X → Option L)
    {τ : ℝ} (w : Y → ℝ) (hb : ∀ x, 0 ≤ b x) (ht : 0 ≤ τ) (hw : ∀ y, 0 ≤ w y) :
    (∃ (p : X → ℝ) (J : X → Y → ℝ),
      IsCoupling p w J ∧ (∀ x, p x ≤ b x) ∧
      (∀ x y, J x y ≠ 0 → y = code x (list y)) ∧
      ∀ x, match forced x with
        | none => p x ≤ τ
        | some l => ∀ y, J x y ≠ 0 → list y = l) ↔
    ∀ S : Finset Y, (∑ y ∈ S, w y) ≤ supply b code list forced τ S := by
  have nonneg (x) : 0 ≤ limit b forced τ x := by
    unfold limit
    split
    · exact le_min (hb x) ht
    exact hb x
  rw [show (∀ S : Finset Y, (∑ y ∈ S, w y) ≤ supply b code list forced τ S) ↔ _ from
    (transport_caps_iff (accepts code list forced) w (limit b forced τ) hw nonneg).symm]
  constructor
  · rintro ⟨p, J, joint, cap, labels, assign⟩
    refine ⟨fun y x => J x y, fun y x => joint.nonneg x y, joint.col, ?_, ?_⟩
    · intro x
      rw [joint.row]
      unfold limit
      split
      next h =>
        have a := assign x
        rw [h] at a
        exact le_min (cap x) a
      exact cap x
    · intro y x bad
      by_contra nz
      refine bad ⟨labels x y nz, fun l h => ?_⟩
      have a := assign x
      rw [h] at a
      exact a y nz
  · rintro ⟨J, nn, row, caps, supp⟩
    have legal (x y) (hy : J y x ≠ 0) : accepts code list forced y x :=
      by_contra fun h => hy (supp y x h)
    refine ⟨fun x => ∑ y, J y x, fun x y => J y x,
      ⟨fun x y => nn y x, fun _ => rfl, row⟩, ?_, fun x y hy => (legal x y hy).1, ?_⟩
    · intro x
      refine (caps x).trans ?_
      unfold limit
      split
      · exact min_le_left _ _
      exact le_rfl
    intro x
    cases e : forced x with
    | none =>
      have h := caps x
      rw [limit, ite_eq_left e] at h
      exact h.trans (min_le_right _ _)
    | some l => exact fun y hy => (legal x y hy).2 l e

/-- Feasible tuple vectors satisfy precisely normalization, the probability boxes
and the per-site subset inequalities. -/
theorem depthProgram_iff [Fintype A] [Fintype Y] [DecidableEq Y]
    (t : A → ℝ) (s : ℝ) (use : I → Prop) (read : I → A → Y) (b : I → Finset Y → ℝ)
    (w : A → ℝ) :
    (depthProgram t s use read b).IsFeasible w ↔
      IsProbVec w ∧ (∀ x, t x ≤ w x ∧ w x ≤ t x + s) ∧
      ∀ i, use i → ∀ S : Finset Y, (∑ y ∈ S, pushMass (read i) w y) ≤ b i S := by
  let P := depthProgram t s use read b
  have total (r : Unit) : (P.eqRow *ᵥ w) r = ∑ x, w x := by
    simp [P, depthProgram, mulVec, dotProduct]
  have lo (x : A) : (P.leRow *ᵥ w) (.inl x) = -w x := by
    simp [P, depthProgram, mulVec, dotProduct, ite_mul]
  have hi (x : A) : (P.leRow *ᵥ w) (.inr (.inl x)) = w x := by
    simp [P, depthProgram, mulVec, dotProduct, ite_mul]
  have subset (i) (S : Finset Y) (h : use i) :
      (P.leRow *ᵥ w) (.inr (.inr (i, S))) = ∑ y ∈ S, pushMass (read i) w y := by
    have he := pushMass_integral (read i) w (fun y => if y ∈ S then (1 : ℝ) else 0)
    simpa [P, depthProgram, mulVec, dotProduct, ite_mul, mul_ite, h] using he.symm
  constructor
  · intro h
    refine ⟨⟨h.nonneg, (total ()).symm.trans (congrFun h.eq ())⟩, fun x =>
      ⟨neg_le_neg_iff.mp ((lo x).symm.trans_le (h.le (.inl x))),
        (hi x).symm.trans_le (h.le (.inr (.inl x)))⟩, ?_⟩
    intro i hu S
    exact ((subset i S hu).symm.trans_le (h.le (.inr (.inr (i, S))))).trans_eq (ite_eq_left hu)
  · rintro ⟨law, box, hall⟩
    refine ⟨law.nonneg, funext fun i => (total i).trans law.sum_eq_one, ?_⟩
    rintro (x | x | ⟨i, S⟩)
    · exact (lo x).trans_le (neg_le_neg (box x).1)
    · exact (hi x).trans_le (box x).2
    by_cases h : use i
    · exact ((subset i S h).trans_le (hall i h S)).trans_eq (ite_eq_left h).symm
    simp [depthProgram, mulVec, dotProduct, h]

private theorem cap_nonneg {V : Type} [Fintype V] {T : ℕ} {K : TokenKernel V}
    (hK : IsRowStochastic K) (P : CutTree V T) (hs : Observed K P.s)
    (i : ↥P.sites) (x : V) : 0 ≤ cap K P i x := by
  unfold cap answerCap
  refine le_min zero_le_one ?_
  split
  · split <;> norm_num
  exact div_nonneg ((hK _).nonneg _) (hs _).le

theorem guessPrograms : GuessPrograms := by
  intro V _ T m M N Q τ K hK P hs ht pen g
  let R := Label m M N ↥P.special
  let U := ↥P.sites → R
  let read (i : ↥P.sites) (a : U) := a i
  let t (j : ↥P.depths) (a : U) := ((g.2.2 j a).val : ℝ) / Q
  let code := encode P.tag pen
  let forced := fun i => prefixSchedule (P.tag i) (pen i) (cap K P i) (g.2.1 i)
  let available := fun i => supply (cap K P i) (code i) Prod.fst (forced i) τ
  have plan (j : ↥P.depths) (w : U → ℝ) :
      (guessProgram K P pen g j).IsFeasible w ↔
        IsProbVec w ∧ (∀ a, t j a ≤ w a ∧ w a ≤ t j a + 1 / Q) ∧
        ∀ i, P.depth i = j → ∀ S : Finset R,
          (∑ y ∈ S, pushMass (read i) w y) ≤ available i S :=
    depthProgram_iff (t j) (1 / Q) (fun i => P.depth i = j) read available w
  have allocation (i : ↥P.sites) (w : U → ℝ) (hw : IsProbVec w) :=
    allocation_iff (cap K P i) (code i) Prod.fst (forced i) (pushMass (read i) w)
      (cap_nonneg hK P hs i) ht (pushMass_nonneg _ hw.nonneg)
  constructor
  · rintro ⟨u, p, J, hu, box, joint, caps, labels, assign⟩ j
    refine ⟨u j, (plan j _).mpr ⟨hu j, fun a => (box j a).2, ?_⟩⟩
    intro i eq
    subst j
    refine (allocation i _ (hu _)).mp ⟨p i, J i, joint i, caps i, labels i, ?_⟩
    intro x
    have a := assign i x
    dsimp only [forced]
    split <;> rename_i h <;> rw [h] at a <;> exact a
  intro sol
  choose u good using sol
  have h (j) := (plan j _).mp (good j)
  choose p J joint caps labels assign using fun i =>
    (allocation i _ (h (P.depth i)).1).mpr ((h (P.depth i)).2.2 i rfl)
  refine ⟨u, p, J, fun j => (h j).1, fun j a => ⟨by positivity, (h j).2.1 a⟩,
    joint, caps, labels, ?_⟩
  intro i x
  have a := assign i x
  dsimp only [forced] at a
  split <;> rename_i eq <;> rw [eq] at a <;> exact a

end WhichStep.Joint.EarlyLabels
