module

public import WhichStep.Joint.EarlyComponents

/-! # Independent label tuples at the depths of the choices

Only steps carrying choices need tuple variables. Within such a step the
labels may be fully dependent. Their joint law is the image of the entire row.
-/

@[expose] public section

namespace WhichStep.Joint.EarlyComponents

open Basic.Probability
open scoped Classical

variable {V : Type} [Fintype V] {T : ℕ} {q : (i : Fin T) → StepRow V i → ℝ}

section Tuples

variable {D : Type} [Fintype D] [DecidableEq D]
  {E : D → Type} [∀ d, DecidableEq (E d)]

/-- Reading any tuple of labels at each of several distinct depths preserves independence
across depths. The row law within each depth is arbitrary. -/
theorem push_tuple (e : D ↪ Fin T) (tuple : (d : D) → StepRow V (e d) → E d)
    (hq : ∀ i, IsProbVec (q i)) :
    pushMass (fun z : (i : Fin T) → StepRow V i => fun d => tuple d (z (e d))) (tensor q) =
      tensor (fun d => pushMass (tuple d) (q (e d))) := by
  funext a
  let f (d : D) (z : (i : Fin T) → StepRow V i) : ℝ :=
    if tuple d (z (e d)) = a d then 1 else 0
  have factor (d : D) : (∑ z, tensor q z * f d z) = pushMass (tuple d) (q (e d)) (a d) := by
    have marg := pushMass_eval_tensor_of_normalized q (e d) fun j _ => (hq j).sum_eq_one
    rw [← marg, pushMass_comp]
    simp [f, pushMass, mul_ite]
  have product (S : Finset D) :
      (∑ z, tensor q z * ∏ d ∈ S, f d z) = ∏ d ∈ S, pushMass (tuple d) (q (e d)) (a d) := by
    induction S using Finset.induction_on with
    | empty => simp [(isProbVec_tensor hq).sum_eq_one]
    | @insert d S notmem ih =>
      have disj : Disjoint ({e d} : Finset (Fin T)) (S.image e) := by simp [notmem]
      have one : DependsOn (f d) ({e d} : Finset (Fin T)) := by
        intro x y same
        simp only [f, same (e d) (by simp)]
      have rest : DependsOn (fun z => ∏ j ∈ S, f j z) (S.image e) := by
        intro x y same
        refine Finset.prod_congr rfl fun j hj => ?_
        simp only [f, same (e j) (Finset.mem_image_of_mem e hj)]
      simp only [Finset.prod_insert notmem]
      rw [sum_tensor_mul_mul (p := q) (fun i => (hq i).sum_eq_one) disj one rest, factor, ih]
  refine Eq.trans ?_ (product Finset.univ)
  unfold pushMass
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases eq : (fun d => tuple d (z (e d))) = a
  · simp [f, fun d => congrFun eq d]
  · obtain ⟨d, ne⟩ := Function.ne_iff.mp eq
    have zero : f d z = 0 := ite_eq_right ne
    rw [ite_eq_right eq, Finset.prod_eq_zero (Finset.mem_univ d) zero, mul_zero]

end Tuples

namespace CutTree

variable (P : CutTree V T)

/-- Only the depths carrying a site have to be enumerated. -/
noncomputable def depths : Finset (Fin T) := P.sites.image Sigma.fst

theorem depth_bound : P.depths.card ≤ P.sites.card := Finset.card_image_le

/-- The depth index of one site, among the depths carrying sites. -/
noncomputable def depth (p : ↥P.sites) : ↥P.depths :=
  ⟨p.val.1, Finset.mem_image_of_mem Sigma.fst p.property⟩

/-- Different answers cannot share the same nonblank tag in the same row. -/
theorem tag_unique (q : ↥P.sites) (x y : V) (s : ↥P.special)
    (hx : P.tag q x = some s) (hy : P.tag q y = some s) : x = y := by
  have eq := hx.trans hy.symm
  unfold tag at hx hy eq
  split at hx <;> [skip; contradiction]
  split at hy <;> [skip; contradiction]
  split_ifs at eq
  exact (Prod.mk.inj (Option.some.inj (congrArg Subtype.val (Option.some.inj eq)))).2

variable {Y : Type}

/-- Encode the labels of the sites at one depth. Pad the other entries with the
labels of the recorded tokens so all depths use the same finite alphabet. -/
noncomputable def tuple (key : ↥P.sites → V → Y) (d : ↥P.depths) (u : StepRow V d.val)
    (p : ↥P.sites) : Y :=
  key p (if h : p.val.1 = d.val then u (h ▸ p.val.2) else P.s p.val.1)

theorem tuple_at (key : ↥P.sites → V → Y) (p : ↥P.sites) (u : StepRow V p.val.1) :
    P.tuple key (P.depth p) u p = key p (u p.val.2) := by
  simp [tuple, depth]

variable [Fintype Y] [DecidableEq Y]

/-- The distribution on tuples induced by a genuine collection of full row laws. -/
noncomputable def law (key : ↥P.sites → V → Y) (v : (i : Fin T) → StepRow V i → ℝ)
    (d : ↥P.depths) : (↥P.sites → Y) → ℝ :=
  pushMass (P.tuple key d) (v d.val)

theorem law_prob (key : ↥P.sites → V → Y) (hq : ∀ i, IsProbVec (q i)) (d : ↥P.depths) :
    IsProbVec (P.law key q d) := isProbVec_pushMass _ (hq _)

end CutTree

end WhichStep.Joint.EarlyComponents
