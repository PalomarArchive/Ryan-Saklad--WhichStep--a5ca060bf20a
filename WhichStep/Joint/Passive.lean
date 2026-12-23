module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Tactic
public import WhichStep.Structural.Older

/-! # Passive logging leaves all old verdicts unchanged

A refinement only has to preserve what interventions on old variables do. Here the added fields are
invisible to the old variables under every intervention, also under one that sets old variables and
added fields at once (`Passive`). This stronger condition holds whenever no old variable reads an
added field, directly or through other variables. Then every verdict on old variables is the same
with and without the added fields, in all three versions (`Passive.cause`).
-/

@[expose] public section

namespace WhichStep.Joint

open Structural

variable {U ι ν : Type} {V : ι → Type} {W : ν → Type}

/-- Every assignment to the new fields is invisible to the old variables,
even in the presence of arbitrary simultaneous old interventions. -/
def Passive (N : Model U (ι ⊕ ν) (Sum.elim V W)) (M : Model U ι V) : Prop :=
  ∀ u d i, N.solve u d (.inl i) = M.solve u (fun j => d (.inl j)) i

namespace Passive

variable {N : Model U (ι ⊕ ν) (Sum.elim V W)} {M : Model U ι V}

theorem refines (h : Passive N M) : Refines (Sum.inl (α := ι)) N M := by
  intro u d D lift i
  rw [h u D i, show (fun j => D (.inl j)) = d from funext lift.1]
  rfl

private theorem mem (C : ι → Prop) (i : ι) : old (ν := ν) C (.inl i) ↔ C i :=
  ⟨fun ⟨_, c, e⟩ => Sum.inl.inj e ▸ c, fun c => ⟨i, c, rfl⟩⟩

private theorem project (C : ι → Prop) :
    (fun i => old (ν := ν) C (.inl i)) = C :=
  funext fun i => propext (mem C i)

private theorem solve_reset (h : Passive N M) (u : U) (C : ι → Prop)
    (w : Act (Sum.elim V W)) (P Z : ι ⊕ ν → Prop) (y : ι) :
    N.solve u (reset N u (old C) w P Z) (.inl y) = M.solve u (reset M u C
      (fun i => w (.inl i)) (fun i => P (.inl i)) (fun i => Z (.inl i))) y := by
  rw [h]
  congr 1
  funext j
  by_cases c : C j
  · erw [reset_group ((mem C j).mpr c), reset_group c, h.refines.actual]
    rfl
  · have n : ¬ old (ν := ν) C (.inl j) := mt (mem C j).mp c
    unfold reset
    erw [ite_eq_right n, ite_eq_right c, h.refines.actual]
    rfl

private theorem solve_set (h : Passive N M) (u : U) (C : ι → Prop)
    (c : (k : ι ⊕ ν) → Sum.elim V W k) (w : Act (Sum.elim V W)) (y : ι) :
    N.solve u (setGroup (old C) c w) (.inl y) = M.solve u
      (setGroup C (fun i => c (.inl i)) (fun i => w (.inl i))) y := by
  rw [h]
  congr 1
  funext j
  unfold setGroup
  by_cases c : C j
  · erw [ite_eq_left ((mem C j).mpr c), ite_eq_left c]
    rfl
  · erw [ite_eq_right (mt (mem C j).mp c), ite_eq_right c]

/-- Project and lift contingencies, including every reset of a new field. -/
theorem contingency (h : Passive N M) (u : U) (C : ι → Prop) (y : ι)
    (w : Act (Sum.elim V W)) :
    Contingency N u (old C) (.inl y) w ↔ Contingency M u C y (fun i => w (.inl i)) := by
  have act := h.refines.actual u y
  constructor
  · intro p
    refine ⟨fun i hi => p.others _ (hi.imp (mem C i).mpr (congrArg Sum.inl)), ?_, fun Z => ?_⟩
    · obtain ⟨c, ne⟩ := p.changes
      rw [h.solve_set, act] at ne
      exact ⟨_, ne⟩
    · have kept := p.safe (old Z)
      rw [h.solve_reset, act, project] at kept
      exact kept
  · intro p
    refine ⟨?_, ?_, fun Z => ?_⟩
    · rintro _ (⟨i, hi, rfl⟩ | rfl)
      · exact p.others i (.inl hi)
      · exact p.others y (.inr rfl)
    · obtain ⟨c, ne⟩ := p.changes
      let c' : (k : ι ⊕ ν) → Sum.elim V W k
        | .inl i => c i
        | .inr j => N.actual u (.inr j)
      refine ⟨c', ?_⟩
      rw [h.solve_set, act]
      exact ne
    · rw [h.solve_reset, act]
      exact p.safe _

theorem passes (h : Passive N M) (v : Version) (u : U) (C : ι → Prop) (y : ι) :
    v.Passes N u (old C) (.inl y) ↔ v.Passes M u C y := by
  let lift := fun (w : Act V) => (show Act (Sum.elim V W) from
    fun k => match k with
    | .inl i => w i
    | .inr _ => none)
  have act := h.refines.actual u
  cases v with
  | original =>
    exact ⟨fun ⟨w, p⟩ => ⟨_, (h.contingency u C y w).mp p⟩,
      fun ⟨w, p⟩ => ⟨_, (h.contingency u C y (lift w)).mpr p⟩⟩
  | updated =>
    constructor
    · rintro ⟨w, p, part⟩
      refine ⟨_, (h.contingency u C y w).mp p, fun P Z => ?_⟩
      have kept := part (old P) (old Z)
      rw [h.solve_reset, act, project, project] at kept
      exact kept
    · rintro ⟨w, p, part⟩
      refine ⟨_, (h.contingency u C y (lift w)).mpr p, fun P Z => ?_⟩
      rw [h.solve_reset, act]
      exact part _ _
  | modified =>
    constructor
    · rintro ⟨d, b, ne⟩
      refine ⟨fun i => d (.inl i), fun i => ?_, fun eq => ne ?_⟩
      · have valid := b (.inl i)
        rw [mem, act] at valid
        exact valid
      · exact (h u d y).trans (eq.trans (act y).symm)
    · exact passes_persists (W := Sum.elim V W) (e := Sum.inl (α := ι)) inl_inj N M
        h.refines u y C

/-- The negative control. Passive logs preserve every old-only cause, for
all three versions and without any restriction on the number of new fields. -/
theorem cause (h : Passive N M) (v : Version) (u : U) (C : ι → Prop) (y : ι) :
    v.Cause N u (old C) (.inl y) ↔ v.Cause M u C y := by
  refine and_congr (not_congr (mem C y)) <| and_congr (h.passes v u C y) ?_
  constructor
  · intro least D sub p i hi
    have inside : ∀ k, old (ν := ν) D k → old C k := by
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨j, sub j hj, rfl⟩
    exact (mem D i).mp (least _ inside ((h.passes v u D y).mpr p) _ ((mem C i).mpr hi))
  · intro least D sub p k hk
    have eq : D = old (fun i => D (.inl i)) := by
      funext j
      apply propext
      constructor
      · intro dj
        obtain ⟨i, _, rfl⟩ := sub j dj
        exact ⟨i, dj, rfl⟩
      · rintro ⟨_, dj, rfl⟩
        exact dj
    have small := (h.passes v u (fun i => D (.inl i)) y).mp (eq ▸ p)
    obtain ⟨i, hi, rfl⟩ := hk
    exact least _ (fun j dj => (mem C j).mp (sub _ dj)) small i hi

end Passive

end WhichStep.Joint
