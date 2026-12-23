module

public import WhichStep.Basic.Sequence

/-! # Parent-local programs and single-pass experiments

A *parent-local program* is a `Program` whose variable `i` reads
only the values of its parent set and its own noise coordinate. The noise coordinates are drawn
independently. The parent sets are a relation `ParentSets n` on `Fin n` whose edges point forward,
so the variable index is a topological rank. This is the semi-Markovian structural causal model of
Pearl: a latent common cause is one more variable with no parents.

An *experiment* on such a program is a response-table rule program
`WhichStep.Basic.Execution.Model V (P.Key V)`: from the values computed so far in the same run,
each variable either takes a value chosen by the experimenter (`Rule.fixed`) or runs its
own mechanism, with its own noise coordinate, on parent values chosen by the
experimenter (`Rule.sample key`). `LocalProgram.perform p e` is the program that carries it
out. Observation (`ParentSets.observe`), every hard intervention
(`ParentSets.intervene`, equal to `clamp`), prefix-dependent policies, and the
counterfactual randomization `ctf-rand(X → C)` of Raghavan and Bareinboim (2025), in
which the children in `C` read an experimenter-set value of `X` while the other
children read its natural value, are all experiments. Each runs every mechanism at most
once on one draw of the noise.

* `LocalProgram.run_law`: the law of every experiment is the product of the kernels `p.kernels ν`
  at the sampled sites and point masses at the fixed sites, the truncated factorization. So it
  depends on the program only through its kernels (`run_law_eq_of_kernels_eq`).

The factorization uses finite value and noise types, exact `ENNReal` masses
and independent noise coordinates.
-/

@[expose] public section

namespace WhichStep.Parents

open Basic.Execution Basic.Sequence
open scoped ENNReal

universe v w

/-- Parent sets on `Fin n` with every edge `j → i` pointing forward, `j < i`: a directed
acyclic graph whose topological order is the variable index. -/
structure ParentSets (n : ℕ) where
  /-- The edge relation, `edge j i` for `j → i`. -/
  edge : Fin n → Fin n → Prop
  /-- Edges are decidable. -/
  decEdge : DecidableRel edge
  /-- Edges point forward. -/
  lt_of_edge : ∀ j i, edge j i → j < i

attribute [instance] ParentSets.decEdge

namespace ParentSets

variable {n : ℕ} (P : ParentSets n)

/-- The parent set of variable `i`. -/
def parents (i : Fin n) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter (fun j => P.edge j i)

theorem mem_parents {i j : Fin n} : j ∈ P.parents i ↔ P.edge j i := by
  simp [parents]

/-- The complete order: every earlier variable is a parent. -/
def complete (n : ℕ) : ParentSets n where
  edge j i := j < i
  decEdge := inferInstance
  lt_of_edge _ _ h := h

/-- Values of the parents of `i`: the key at which the mechanism of `i` is read. -/
abbrev Key (V : Fin n → Type v) (i : Fin n) := (j : {j // j ∈ P.parents i}) → V j.1

variable {P}

/-- The parent values read from a prefix. -/
def key {V : Fin n → Type v} {i : Fin n} (pre : Prefix V i) : P.Key V i :=
  fun j => pre j.1 (P.lt_of_edge _ _ (P.mem_parents.mp j.2))

variable (P)

/-- Passive observation: every variable runs its mechanism on its natural parent values. -/
def observe (V : Fin n → Type v) : Model V (P.Key V) :=
  fun _ pre => .sample (key pre)

/-- The hard intervention `d`: overridden variables take their override, the others run
their mechanism on their natural parent values. -/
def intervene (V : Fin n → Type v) (d : Intervention V) : Model V (P.Key V) :=
  fun i pre => match d i with
    | some a => .fixed a
    | none => .sample (key pre)

@[simp] theorem intervene_observe (V : Fin n → Type v) :
    P.intervene V (Intervention.observe V) = P.observe V := rfl

end ParentSets

/-- A parent-local program: variable `i` applies its mechanism to its parent values and
its own noise coordinate. -/
structure LocalProgram {n : ℕ} (P : ParentSets n) (V : Fin n → Type v) (W : Fin n → Type w)
    where
  /-- The mechanism of variable `i`. -/
  mech : (i : Fin n) → P.Key V i → W i → V i

namespace LocalProgram

variable {n : ℕ} {P : ParentSets n} {V : Fin n → Type v} {W : Fin n → Type w}

/-- The program that carries out the experiment `e`: a fixed rule sets the value, a
sampled rule runs the mechanism at the given parent values on the variable's own noise
coordinate. -/
def runRule (p : LocalProgram P V W) (i : Fin n) : Rule (P.Key V i) (V i) → W i → V i
  | .fixed a, _ => a
  | .sample k, w => p.mech i k w

@[simp] theorem runRule_fixed (p : LocalProgram P V W) (i : Fin n) (a : V i) (w : W i) :
    p.runRule i (.fixed a) w = a := rfl

/-- The program that carries out the experiment `e`. -/
def perform (p : LocalProgram P V W) (e : Model V (P.Key V)) : Program (∀ i, W i) V where
  step i pre u := p.runRule i (e i pre) (u i)

theorem run_step (p : LocalProgram P V W) (e : Model V (P.Key V)) (i : Fin n) (pre : Prefix V i)
    (u : ∀ i, W i) : (p.perform e).step i pre u = p.runRule i (e i pre) (u i) := rfl

/-- The program itself: the passive run. -/
def toProgram (p : LocalProgram P V W) : Program (∀ i, W i) V := p.perform (P.observe V)

/-- The kernel of variable `i` at parent values `k`: the law of its mechanism under its
noise law. -/
noncomputable def kernels (p : LocalProgram P V W) (ν : ∀ i, PMF (W i)) : Kernels V (P.Key V) :=
  fun i k => (ν i).map (p.mech i k)

variable [∀ i, Fintype (W i)]

/-- The law of the experiment `e` on independent noise coordinates. -/
noncomputable def runLaw (p : LocalProgram P V W) (ν : ∀ i, PMF (W i))
    (e : Model V (P.Key V)) : PMF (Assignment V) :=
  (FiniteProduct.law ν).map (p.perform e).eval

/-- **Truncated factorization.** The law of every experiment is the product, over the
variables, of the kernel at the sampled sites and the point mass at the fixed sites. -/
theorem run_law (p : LocalProgram P V W) (ν : ∀ i, PMF (W i)) (e : Model V (P.Key V))
    (a : Assignment V) :
    p.runLaw ν e a = ∏ i, ruleMass (p.kernels ν) i (e i (restrict a i)) (a i) := by
  classical
  let value (i : Fin n) (w : W i) : V i := p.runRule i (e i (restrict a i)) w
  let events (i : Fin n) : Set (W i) := {w | value i w = a i}
  have hf : (p.perform e).eval ⁻¹' {a} = {u | ∀ i, u i ∈ events i} := by
    ext u
    constructor
    · intro h
      change (p.perform e).eval u = a at h
      subst a
      exact fun i => ((p.perform e).eval_eq u i).symm
    · intro h
      exact ((p.perform e).unique u a fun i => (h i).symm).symm
  unfold runLaw
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, hf,
    FiniteProduct.rectangle]
  apply Finset.prod_congr rfl
  intro i _
  change (ν i).toOuterMeasure {w | value i w = a i} = _
  simp only [value]
  cases e i (restrict a i) with
  | fixed b =>
    by_cases hb : b = a i
    · subst hb
      simp only [runRule_fixed, Set.ofPred_true, ruleMass, PMF.pure_apply, ite_true]
      rw [PMF.toOuterMeasure_apply_eq_one_iff]
      exact Set.subset_univ _
    · simp [ruleMass, hb, Ne.symm hb]
  | sample k =>
    change (ν i).toOuterMeasure (p.mech i k ⁻¹' {a i}) = ((ν i).map (p.mech i k)) (a i)
    rw [← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton]

end LocalProgram

namespace LocalProgram

variable {n : ℕ} {P : ParentSets n} {V : Fin n → Type v}
  {W : Fin n → Type w} {W' : Fin n → Type w} [∀ i, Fintype (W i)] [∀ i, Fintype (W' i)]

/-- Two parent-local programs with the same kernels have the same law for every
experiment: observation, every hard intervention and every counterfactual randomization.
The mechanisms and noise types may differ. -/
theorem run_law_eq_of_kernels_eq (p : LocalProgram P V W) (q : LocalProgram P V W')
    (ν : ∀ i, PMF (W i)) (ν' : ∀ i, PMF (W' i)) (h : p.kernels ν = q.kernels ν')
    (e : Model V (P.Key V)) : p.runLaw ν e = q.runLaw ν' e := by
  ext a
  rw [run_law, run_law, h]

end LocalProgram

end WhichStep.Parents
