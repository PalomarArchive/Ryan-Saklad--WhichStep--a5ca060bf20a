module

public import Mathlib.Data.Fin.Tuple.Sort
public import WhichStep.Basic.InverseCDF

/-! # Samplers that read the tokens in a given order -/

@[expose] public section

section

/-! ## Order-keyed inverse CDF transports -/

namespace WhichStep.Basic.Relabeling.IDOrder

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

variable {n : ℕ}
local notation "Tok" => Fin (n + 1)

/-- The shared inverse-CDF sampler `inverseCDF` run along the ordering `e` of the tokens:
token `e k` gets the `k`-th cell of `[0, 1)`. The weight vector read in that order is
`p ∘ e = reindex e.symm p`. -/
def orderedDraw (e : Equiv.Perm Tok) (p : Tok → ℝ) (u : ℝ) : Tok :=
  e (Sampling.inverseCDF (p ∘ e) u)

/-- Reading tokens in the order specified by `e` is ordered inverse-CDF sampling
for the linear order pulled back along `e.symm`. -/
theorem orderedDraw_eq_orderInverseCDF (e : Equiv.Perm Tok) (p : Tok → ℝ) (u : ℝ) :
    orderedDraw e p u =
      @Sampling.orderInverseCDF Tok _ (LinearOrder.lift' e.symm e.symm.injective) _ p u := by
  let rank : LinearOrder Tok := inferInstance
  let order := @LinearOrder.lift' Tok Tok rank e.symm e.symm.injective
  let eo : @OrderIso Tok Tok rank.toLE order.toLE :=
    ⟨e, by
      intro i j
      change @LE.le Tok rank.toLE (e.symm (e i)) (e.symm (e j)) ↔ @LE.le Tok rank.toLE i j
      simp⟩
  exact (@Sampling.orderInverseCDF_eq_of_orderIso Tok _ order _ n eo p u).symm

end

end WhichStep.Basic.Relabeling.IDOrder

end

section

/-! ## Joint cell masses of two inverse-CDF draws in a fixed order -/

namespace WhichStep.Basic.Relabeling.IDOrder

open MeasureTheory ProbabilityTheory Set Function
open Probability (IsCoupling IsProbVec)

noncomputable section

variable {n : ℕ}
local notation "Tok" => Fin (n+1)

/-- The pair table for two laws fed to inverse CDF in a specified order. -/
def cells (e : Equiv.Perm Tok) (p q : Tok → ℝ) (i j : Tok) : ℝ :=
  Sampling.uniformRank.real {u | orderedDraw e p u = i ∧ orderedDraw e q u = j}

theorem ordered_measurable (e : Equiv.Perm Tok) (p : Tok → ℝ) (hp : ∀ a, 0 ≤ p a) :
    Measurable (orderedDraw e p) :=
  (measurable_of_finite e).comp (Sampling.measurable_inverseCDF _ fun a => hp (e a))

private theorem ordered_atom (e : Equiv.Perm Tok) (p : Tok → ℝ) (hp : IsProbVec p)
    (i : Tok) : Sampling.uniformRank.real {u | orderedDraw e p u = i} = p i := by
  obtain ⟨hp, pm⟩ := hp
  obtain ⟨a,rfl⟩ := e.surjective i
  have h := Sampling.inverseCDF_atom (p ∘ e) ⟨(fun b => hp (e b)), ((Equiv.sum_comp e p).trans pm)⟩ a
  rw [map_measureReal_apply (Sampling.measurable_inverseCDF (p ∘ e) fun b => hp (e b)) (measurableSet_singleton a)] at h
  simpa only [orderedDraw, Equiv.apply_eq_iff_eq, Function.comp_apply, Set.preimage, mem_singleton_iff] using h

private theorem cells_row (e : Equiv.Perm Tok) (p q : Tok → ℝ)
    (hp : IsProbVec p) (hq : ∀ a, 0 ≤ q a) (i : Tok) :
    ∑ j, cells e p q i j = p i := by
  obtain ⟨hp, pm⟩ := hp
  let event (j : Tok) := {u | orderedDraw e p u = i ∧ orderedDraw e q u = j}
  have eSet : (⋃ j, event j) = {u | orderedDraw e p u = i} := by
    ext u
    simp [event]
  have disj : Pairwise (Disjoint on event) := by
    intro a b ne
    exact Set.disjoint_left.mpr (fun u ha hb => ne (ha.2.symm.trans hb.2))
  have meas (j : Tok) : MeasurableSet (event j) :=
    ((ordered_measurable e p hp) (measurableSet_singleton i)).inter
      ((ordered_measurable e q hq) (measurableSet_singleton j))
  unfold cells
  rw [← measureReal_iUnion_fintype (μ := Sampling.uniformRank) disj meas, eSet, ordered_atom e p ⟨hp, pm⟩]

private theorem cells_comm (e : Equiv.Perm Tok) (p q : Tok → ℝ) (i j : Tok) :
    cells e p q i j = cells e q p j i := by
  unfold cells
  congr 1
  ext u
  exact and_comm

theorem cells_coupling (e : Equiv.Perm Tok) (p q : Tok → ℝ)
    (hp : IsProbVec p) (hq : IsProbVec q) :
    IsCoupling p q (cells e p q) := by
  obtain ⟨hp, pm⟩ := hp
  obtain ⟨hq, qm⟩ := hq
  refine ⟨fun _ _ => measureReal_nonneg, cells_row e p q ⟨hp, pm⟩ hq, ?_⟩
  intro j
  simp_rw [cells_comm e p q]
  exact cells_row e q p ⟨hq, qm⟩ hp j

end

end WhichStep.Basic.Relabeling.IDOrder

end

section

/-! ## Order-sensitive bounds for the uniform-rank sampler -/

namespace WhichStep.Basic.Relabeling.IDOrder

open MeasureTheory
open Probability (disagreement disagreement_eq totalVariation IsProbVec)
open Finset

noncomputable section

variable {n : ℕ}
local notation "Tok" => Fin (n+1)

def rankDamage (e : Equiv.Perm Tok) (p q : Tok → ℝ) : ℝ :=
  Sampling.uniformRank.real {u | orderedDraw e p u ≠ orderedDraw e q u}

/-- Convert a normalized row to its real cuts, including zero-width cells. -/
def rankCuts (p : Tok → ℝ) (hp : IsProbVec p) : Processes.Cuts (n+1) where
  F := Sampling.cumulative p
  start := Sampling.cumulative_start p
  finish := Sampling.cumulative_end p hp.sum_eq_one
  mono := by
    obtain ⟨hp, pm⟩ := hp
    intro k l h
    unfold Sampling.cumulative
    apply sum_le_sum
    intro i _
    by_cases hk : i.val < k
    · simp [hk,hk.trans_le h]
    · by_cases hl : i.val < l <;> simp [hk,hl,hp i]

theorem rankCuts_mass (p : Tok → ℝ) (hp : IsProbVec p) :
    (rankCuts p hp).mass = p := by
  obtain ⟨hp, pm⟩ := hp
  exact funext (Sampling.cumulative_step p)

theorem rankDamage_eq_table (e : Equiv.Perm Tok) (p q : Tok → ℝ)
    (hp : IsProbVec p) (hq : IsProbVec q) :
    rankDamage e p q = disagreement (cells e p q) := by
  obtain ⟨hp, pm⟩ := hp
  obtain ⟨hq, qm⟩ := hq
  unfold rankDamage
  rw [PairedEvaluation.Examples.mismatch_probability Sampling.uniformRank _ _ (ordered_measurable e p hp) (ordered_measurable e q hq),
    disagreement_eq (cells_coupling e p q ⟨hp, pm⟩ ⟨hq, qm⟩), pm]
  rfl

private theorem inverseCell_iff (p : Tok → ℝ) (hp : IsProbVec p)
    {u : ℝ} (hu : u ∈ Set.Ico 0 1) (a : Tok) :
    Sampling.inverseCDF p u = a ↔ Sampling.inverseCell p u a := by
  obtain ⟨hp, pm⟩ := hp
  obtain ⟨i,hi⟩ := Sampling.exists_inverseCell p pm hu
  constructor
  · intro h
    exact ((Sampling.inverseCDF_of_cell hp hi).symm.trans h) ▸ hi
  · exact Sampling.inverseCDF_of_cell hp

/-- The overlap of the half-open real intervals computes the joint law
of the inverse-CDF implementation. -/
theorem cells_refl_eq_cuts (p q : Tok → ℝ)
    (hp : IsProbVec p) (hq : IsProbVec q) :
    cells (Equiv.refl Tok) p q = Processes.uniformCell (rankCuts p hp) (rankCuts q hq) := by
  obtain ⟨hp, pm⟩ := hp
  obtain ⟨hq, qm⟩ := hq
  funext i j
  let P := rankCuts p ⟨hp, pm⟩
  let Q := rankCuts q ⟨hq, qm⟩
  have insideP : Set.Ico (P.F i.val) (P.F (i.val+1)) ⊆ Set.Ico 0 1 := by
    intro u hu
    exact ⟨(P.start ▸ P.mono (Nat.zero_le i.val)).trans hu.1,
      hu.2.trans_le (P.finish ▸ P.mono i.isLt)⟩
  have event : {u | orderedDraw (Equiv.refl Tok) p u=i ∧ orderedDraw (Equiv.refl Tok) q u=j}
        ∩ Set.Ico 0 1 =
      Set.Ico (P.F i.val) (P.F (i.val+1)) ∩ Set.Ico (Q.F j.val) (Q.F (j.val+1)) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, orderedDraw, Equiv.refl_apply, Equiv.coe_refl, Function.comp_id]
    constructor
    · rintro ⟨⟨a,b⟩,hu⟩
      exact ⟨(inverseCell_iff p ⟨hp, pm⟩ hu i).mp a,(inverseCell_iff q ⟨hq, qm⟩ hu j).mp b⟩
    · rintro ⟨a,b⟩
      exact ⟨⟨Sampling.inverseCDF_of_cell hp a,Sampling.inverseCDF_of_cell hq b⟩,insideP a⟩
  have hM : MeasurableSet {u | orderedDraw (Equiv.refl Tok) p u=i ∧ orderedDraw (Equiv.refl Tok) q u=j} :=
    ((ordered_measurable _ p hp) (measurableSet_singleton i)).inter
      ((ordered_measurable _ q hq) (measurableSet_singleton j))
  unfold cells Processes.uniformCell Sampling.uniformRank
  rw [measureReal_restrict_apply hM, event]

theorem rankDamage_reindex (e : Equiv.Perm Tok) (p q : Tok → ℝ) :
    rankDamage e p q = rankDamage (Equiv.refl Tok) (p ∘ e) (q ∘ e) := by
  simp [rankDamage,orderedDraw]

theorem tv_reindex (e : Equiv.Perm Tok) (p q : Tok → ℝ) :
    totalVariation (p ∘ e) (q ∘ e) = totalVariation p q :=
  Symmetry.totalVariation_reindex e.symm p q

/-- The order-sensitive loss lies between full-law TV and the
interior-cut sum, which is at most n times TV for n+1 tokens. -/
theorem rankDamage_bounds (e : Equiv.Perm Tok) (p q : Tok → ℝ)
    (hp : IsProbVec p) (hq : IsProbVec q) :
    let gaps := ∑ k ∈ range n, |Sampling.cumulative (p ∘ e) (k+1)-Sampling.cumulative (q ∘ e) (k+1)|
    totalVariation p q ≤ rankDamage e p q ∧
      rankDamage e p q ≤ min 1 gaps ∧ gaps ≤ (n:ℝ)*totalVariation p q := by
  obtain ⟨hp, pm⟩ := hp
  obtain ⟨hq, qm⟩ := hq
  intro gaps
  have hpe : ∀ i, 0 ≤ (p ∘ e) i := fun i => hp (e i)
  have hqe : ∀ i, 0 ≤ (q ∘ e) i := fun i => hq (e i)
  have pme : ∑ i, (p ∘ e) i=1 := (Equiv.sum_comp e p).trans pm
  have qme : ∑ i, (q ∘ e) i=1 := (Equiv.sum_comp e q).trans qm
  let P := rankCuts (p ∘ e) ⟨hpe, pme⟩
  let Q := rankCuts (q ∘ e) ⟨hqe, qme⟩
  have table : rankDamage e p q = disagreement (Processes.uniformCell P Q) := by
    rw [rankDamage_reindex, rankDamage_eq_table _ _ _ ⟨hpe, pme⟩ ⟨hqe, qme⟩,
      cells_refl_eq_cuts _ _ ⟨hpe, pme⟩ ⟨hqe, qme⟩]
  have bound := Processes.uniform_hazard_bound P Q
  rw [sum_range_succ',P.start,Q.start,sub_self,abs_zero,add_zero] at bound
  refine ⟨?_, le_min measureReal_le_one (table.trans_le bound), ?_⟩
  · rw [rankDamage_eq_table _ _ _ ⟨hp, pm⟩ ⟨hq, qm⟩]
    exact Probability.disagreement_ge_tv (cells_coupling _ _ _ ⟨hp, pm⟩ ⟨hq, qm⟩)
  · unfold gaps
    calc
      _ ≤ ∑ _k ∈ range n, totalVariation P.mass Q.mass := by
        apply sum_le_sum
        intro k hk
        exact InverseCDF.cut_le_tv P Q (by have := mem_range.mp hk; omega)
      _ = _ := by
        simp only [sum_const,card_range,nsmul_eq_mul]
        rw [show P.mass = p ∘ e from rankCuts_mass _ _, show Q.mass = q ∘ e from rankCuts_mass _ _,
          tv_reindex]

end

end WhichStep.Basic.Relabeling.IDOrder

end

section

/-! ## Sharp ID-order effects on real-valued inverse-CDF experiments -/

namespace WhichStep.Basic.Relabeling.IDOrder

open MeasureTheory
open Probability (disagreement totalVariation)
open Finset

noncomputable section

private theorem cuts_nonneg {n : ℕ} (C : Processes.Cuts n) (i : Fin n) : 0 ≤ C.mass i :=
  sub_nonneg.mpr (C.mono (Nat.le_succ i.val))

private theorem cuts_mass {n : ℕ} (C : Processes.Cuts n) : ∑ i, C.mass i = 1 := by
  change ∑ i : Fin n, (C.F (i.val+1)-C.F i.val) = 1
  rw [Fin.sum_univ_eq_sum_range (fun k => C.F (k+1)-C.F k) n, sum_range_sub, C.start, C.finish, sub_zero]

private theorem cumulative_of_cuts {n : ℕ} (C : Processes.Cuts n) (k : ℕ) (hk : k ≤ n) :
    Sampling.cumulative C.mass k = C.F k := by
  induction k with
  | zero => rw [Sampling.cumulative_start, C.start]
  | succ k ih =>
    let i : Fin n := ⟨k,by omega⟩
    have s := Sampling.cumulative_step C.mass i
    change Sampling.cumulative C.mass (k+1)-Sampling.cumulative C.mass k = C.F (k+1)-C.F k at s
    rw [ih (by omega)] at s
    linarith

private theorem actual_rank_of_cuts {n : ℕ} (C D : Processes.Cuts (n+1)) :
    rankDamage (Equiv.refl (Fin (n+1))) C.mass D.mass = disagreement (Processes.uniformCell C D) := by
  rw [rankDamage_eq_table _ _ _ ⟨(cuts_nonneg C), (cuts_mass C)⟩ ⟨(cuts_nonneg D), (cuts_mass D)⟩,
    cells_refl_eq_cuts _ _ ⟨(cuts_nonneg C), (cuts_mass C)⟩ ⟨(cuts_nonneg D), (cuts_mass D)⟩]
  congr 1
  funext i j
  unfold Processes.uniformCell
  change volume.real (Set.Ico (Sampling.cumulative C.mass i.val) (Sampling.cumulative C.mass (i.val+1)) ∩
    Set.Ico (Sampling.cumulative D.mass j.val) (Sampling.cumulative D.mass (j.val+1))) = _
  rw [cumulative_of_cuts C i.val i.isLt.le, cumulative_of_cuts C (i.val+1) i.isLt,
    cumulative_of_cuts D j.val j.isLt.le, cumulative_of_cuts D (j.val+1) j.isLt]

private theorem sharp_massdiff (m : ℕ) (δ : ℝ) (lo : 0 ≤ δ) (hi : (m+1:ℝ)*δ ≤ 1)
    (i : Fin (m+2)) :
    (InverseCDF.sharpCuts m δ lo hi false).mass i - (InverseCDF.sharpCuts m δ lo hi true).mass i =
      if i=0 then -δ else if i=Fin.last (m+1) then δ else 0 := by
  let P := InverseCDF.sharpCuts m δ lo hi false
  let Q := InverseCDF.sharpCuts m δ lo hi true
  have diff (k : ℕ) (hk : 0<k) (ht : k≤m+1) : P.F k - Q.F k = -δ := by
    dsimp [P,Q,InverseCDF.sharpCuts]
    simp only [hk.ne', ite_false,
      Nat.cast_sub (by omega : k≤m+2), Nat.cast_sub (by omega : k+1≤m+2)]
    push_cast
    ring
  change ((P.F (i.val+1)-P.F i.val)-(Q.F (i.val+1)-Q.F i.val)) = _
  by_cases iz : i=0
  · subst i
    rw [ite_eq_left rfl, Fin.val_zero, P.start, Q.start, sub_zero, sub_zero]
    exact diff 1 (by omega) (by omega)
  · rw [ite_eq_right iz]
    have ip : 0 < i.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne iz)
    by_cases il : i = Fin.last (m+1)
    · subst i
      rw [ite_eq_left rfl, Fin.val_last, P.finish, Q.finish]
      linarith [diff (m+1) (by omega) (by omega)]
    · rw [ite_eq_right il]
      have iv : i.val < m+1 := by
        have ne := Fin.val_ne_of_ne il
        have bd := i.isLt
        simp only [Fin.val_last] at ne
        omega
      linarith [diff i.val ip (by omega),diff (i.val+1) (by omega) (by omega)]

private theorem sharp_rotated_diff (m : ℕ) (δ : ℝ) (lo : 0 ≤ δ) (hi : (m+1:ℝ)*δ ≤ 1)
    (k : ℕ) :
    let e := (finRotate (m+2)).symm
    let P := (InverseCDF.sharpCuts m δ lo hi false).mass ∘ e
    let Q := (InverseCDF.sharpCuts m δ lo hi true).mass ∘ e
    Sampling.cumulative P k - Sampling.cumulative Q k = (if 0<k then δ else 0) - (if 1<k then δ else 0) := by
  intro e P Q
  let one : Fin (m+2) := ⟨1,by omega⟩
  have ne : (0 : Fin (m+2)) ≠ one := by
    intro eq
    have bad := congrArg Fin.val eq
    simp [one] at bad
  have he0 : e 0 = Fin.last (m+1) := by
    apply (finRotate (m+2)).injective
    change finRotate (m+2) ((finRotate (m+2)).symm 0) = _
    rw [Equiv.apply_symm_apply, finRotate_last]
  have he1 : e one = 0 := by
    apply (finRotate (m+2)).injective
    change finRotate (m+2) ((finRotate (m+2)).symm one) = _
    rw [Equiv.apply_symm_apply, finRotate_apply_zero]
    apply Fin.ext
    simp only [one, Fin.val_one]
  have each (i : Fin (m+2)) : P i - Q i = (if i=0 then δ else 0)-(if i=one then δ else 0) := by
    dsimp only [P,Q,Function.comp_apply]
    rw [sharp_massdiff]
    have a : e i = 0 ↔ i = one := he1 ▸ e.apply_eq_iff_eq
    have b : e i = Fin.last (m+1) ↔ i = 0 := he0 ▸ e.apply_eq_iff_eq
    simp only [a,b]
    by_cases iz : i=0
    · subst i
      simp [ne]
    · by_cases io : i=one
      · subst i
        simp [Ne.symm ne]
      · simp [iz,io]
  unfold Sampling.cumulative
  rw [← sum_sub_distrib]
  have terms (i : Fin (m+2)) :
      ((if i.val < k then P i else 0) - (if i.val < k then Q i else 0)) =
        (if i=0 then if 0<k then δ else 0 else 0) - (if i=one then if 1<k then δ else 0 else 0) := by
    by_cases iz : i=0
    · subst i
      change ((if 0<k then P 0 else 0) - (if 0<k then Q 0 else 0)) = _
      by_cases hk : 0<k
      · rw [ite_eq_left hk,ite_eq_left hk,each]
        simp [ne,hk]
      · simp [ne,hk]
    · by_cases io : i=one
      · subst i
        change ((if 1<k then P one else 0) - (if 1<k then Q one else 0)) = _
        by_cases hk : 1<k
        · rw [ite_eq_left hk,ite_eq_left hk,each]
          simp [Ne.symm ne,hk]
        · simp [Ne.symm ne,hk]
      · by_cases hk : i.val < k
        · rw [ite_eq_left hk,ite_eq_left hk,each]
          simp [iz,io]
        · simp [iz,io,hk]
  simp only [terms,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]

/-- Moving δ from the last token to the first attains the full vocabulary
factor in ID order. Moving the last token to the front attains the TV floor. -/
theorem sharp_rankDamage_range (m : ℕ) (δ : ℝ) (lo : 0 ≤ δ) (hi : (m+1:ℝ)*δ ≤ 1) :
    let p := (InverseCDF.sharpCuts m δ lo hi false).mass
    let q := (InverseCDF.sharpCuts m δ lo hi true).mass
    totalVariation p q = δ ∧
      rankDamage (Equiv.refl (Fin (m+2))) p q = (m+1:ℝ)*δ ∧
      rankDamage (finRotate (m+2)).symm p q = δ ∧
      ∀ e : Equiv.Perm (Fin (m+2)), δ ≤ rankDamage e p q ∧ rankDamage e p q ≤ (m+1:ℝ)*δ := by
  intro p q
  let P := InverseCDF.sharpCuts m δ lo hi false
  let Q := InverseCDF.sharpCuts m δ lo hi true
  obtain ⟨tv, id⟩ := InverseCDF.sharp_vocabulary m δ lo hi
  have lo' (e : Equiv.Perm (Fin (m+2))) : δ ≤ rankDamage e p q := by
    rw [← tv]
    exact (rankDamage_bounds e p q ⟨(cuts_nonneg P), (cuts_mass P)⟩ ⟨(cuts_nonneg Q), (cuts_mass Q)⟩).1
  refine ⟨tv, (actual_rank_of_cuts P Q).trans id, ?_, ?_⟩
  · apply le_antisymm _ (lo' _)
    let e := (finRotate (m+2)).symm
    have interior (k : ℕ) :
        |Sampling.cumulative (p ∘ e) (k+1)-Sampling.cumulative (q ∘ e) (k+1)| = if k=0 then δ else 0 := by
      rw [sharp_rotated_diff m δ lo hi (k+1)]
      by_cases hk : k=0
      · subst k
        norm_num [abs_of_nonneg lo]
      · have h : 1 < k+1 := by omega
        have h0 : 0 < k+1 := by omega
        simp [h,h0,hk]
    have up := (rankDamage_bounds e p q ⟨(cuts_nonneg P), (cuts_mass P)⟩ ⟨(cuts_nonneg Q), (cuts_mass Q)⟩).2.1
    refine up.trans ((min_le_right _ _).trans ?_)
    simp only [interior,sum_ite_eq', mem_range, Nat.zero_lt_succ,ite_true,le_rfl]
  · intro e
    have bounds := rankDamage_bounds e p q ⟨(cuts_nonneg P), (cuts_mass P)⟩ ⟨(cuts_nonneg Q), (cuts_mass Q)⟩
    refine ⟨lo' e,bounds.2.1.trans ((min_le_right _ _).trans ?_)⟩
    have tv' : totalVariation p q = δ := tv
    have b := bounds.2.2
    rw [tv'] at b
    simpa only [Nat.cast_add,Nat.cast_one] using b

end

end WhichStep.Basic.Relabeling.IDOrder

end
