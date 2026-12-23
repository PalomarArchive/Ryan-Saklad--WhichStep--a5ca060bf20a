module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Programs, tables of answers and adaptive experiments -/

@[expose] public section

section

/-! ## A relation that implements a function

An `Implementation` says which answers can occur for a given input of noise. If on every input some
answer can occur, and every possible answer is the one of a given function, then the possible answers
are exactly the values of this function (`IsAgent.possible_iff`).
-/

namespace WhichStep.Basic.Execution

universe u

/-- Context includes batch composition and any numerical execution path. -/
abbrev Implementation (Context : Type _) (U : Type _) (A : Type _) :=
  Context → U → A → Prop

namespace Implementation

variable {K U A : Type _}

def Possible (I : Implementation K U A) (u : U) (a : A) : Prop :=
  ∃ k, I k u a

def Total (I : Implementation K U A) : Prop := ∀ u, ∃ a, I.Possible u a

def Deterministic (I : Implementation K U A) (exec : U → A) : Prop :=
  ∀ k u a, I k u a → a = exec u

structure IsAgent (I : Implementation K U A) (exec : U → A) : Prop where
  total : I.Total
  deterministic : I.Deterministic exec

theorem IsAgent.possible_iff {I : Implementation K U A} {exec : U → A}
    (agent : I.IsAgent exec) (u : U) (a : A) :
    I.Possible u a ↔ a = exec u := by
  constructor
  · rintro ⟨k, h⟩
    exact agent.deterministic k u a h
  · rintro rfl
    obtain ⟨b, k, h⟩ := agent.total u
    exact ⟨k, agent.deterministic k u b h ▸ h⟩

end Implementation

end WhichStep.Basic.Execution

end

section

/-! ## Programs and their execution

A *program* has finitely many variables `V : Fin n → Type`, with heterogeneous
value types. The structural equation of variable `i` reads every earlier variable
(a `Prefix V i`) and one shared unit of exogenous noise `U`. Lean's well-founded
recursion on the variable index gives the unique solution `Program.eval`.

* `Assignment V` is a value for every variable; `Prefix V i` a value for every
  variable before `i`; `restrict a i` reads the prefix of an assignment.
* `Program.eval p u` solves the equations at the noise unit `u`; `Program.eval_eq`
  is the fixed-point equation and `Program.unique` says it is the only solution.
-/

namespace WhichStep.Basic.Execution

universe u v

/-- A value for every variable. -/
abbrev Assignment {n : Nat} (V : Fin n → Type v) := (i : Fin n) → V i

/-- A value for every variable before `i`. -/
abbrev Prefix {n : Nat} (V : Fin n → Type v) (i : Fin n) :=
  (j : Fin n) → j < i → V j

/-- The prefix of an assignment before variable `i`. -/
def restrict {n : Nat} {V : Fin n → Type v} (a : Assignment V) (i : Fin n) :
    Prefix V i := fun j _ => a j

/-- Structural equations: each variable is a function of the earlier variables and
one shared noise unit. -/
structure Program (U : Type u) {n : Nat} (V : Fin n → Type v) where
  step (i : Fin n) : Prefix V i → U → V i

namespace Program

variable {n : Nat} {V : Fin n → Type v} {U : Type u}

/-- The solution of the structural equations at a noise unit. -/
def eval (p : Program U V) (unit : U) (i : Fin n) : V i :=
  p.step i (fun j _ => eval p unit j) unit
termination_by i.val
decreasing_by assumption

theorem eval_eq (p : Program U V) (unit : U) (i : Fin n) :
    p.eval unit i = p.step i (restrict (p.eval unit) i) unit := by
  rw [eval]
  rfl

theorem unique_at (p : Program U V) (unit : U) (a : Assignment V)
    (solves : ∀ i, a i = p.step i (restrict a i) unit) (i : Fin n) :
    a i = p.eval unit i := by
  rw [solves i, p.eval_eq]
  apply congrArg (fun pre => p.step i pre unit)
  funext j hj
  exact unique_at p unit a solves j
termination_by i.val
decreasing_by exact hj

/-- Any assignment solving the structural equations is the program's solution. -/
theorem unique (p : Program U V) (unit : U) (a : Assignment V)
    (solves : ∀ i, a i = p.step i (restrict a i) unit) : a = p.eval unit :=
  funext (p.unique_at unit a solves)

end Program

end WhichStep.Basic.Execution

end

section

/-! ## Transcripts of adaptive fresh executions

A query chooses an agent with its own variables, numerical contexts, and recorded
observations. Its implementation is total and agrees with its recursive program.
At each step the experimenter can inspect both the common evidence and its full
transcript to choose a new query or stop. The fresh tape can have any finite length.
-/

namespace WhichStep.Basic.Execution

universe u v w x y z

/-- An adaptive query family; heterogeneous assignments and execution contexts can
vary across queries. Only the projected observation enters the transcript. -/
structure AdaptiveProtocol (Evidence : Type u) (Noise : Type v)
    (Query : Type w) (Observation : Type x) where
  size : Query → Nat
  values : (q : Query) → Fin (size q) → Type y
  context : Query → Type z
  program : (q : Query) → Program Noise (values q)
  impl : (q : Query) → Implementation (context q) Noise (Assignment (values q))
  agent : ∀ q, (impl q).IsAgent (program q).eval
  choose : Evidence → List Observation → Option Query
  record : (q : Query) → Assignment (values q) → Observation

namespace AdaptiveProtocol

variable {E : Type u} {U : Type v} {Q : Type w} {O : Type x}
variable (protocol : AdaptiveProtocol E U Q O)

/-- Deterministic simulation of the protocol on its fresh noise. -/
def replay (e : E) (history : List O) : List U → List O
  | [] => history
  | noise :: rest =>
    match protocol.choose e history with
    | none => history
    | some q =>
      let output := protocol.record q ((protocol.program q).eval noise)
      replay e (history ++ [output]) rest

/-- Operational relation for a transcript in an actual run. No context schedule
is prescribed: each recorded assignment must arise in some execution context. -/
def CanRecord (e : E) (history : List O) : List U → List O → Prop
  | [], result => result = history
  | noise :: rest, result =>
    match protocol.choose e history with
    | none => result = history
    | some q =>
      ∃ a, (protocol.impl q).Possible noise a ∧
        CanRecord e (history ++ [protocol.record q a]) rest result

/-- Across all legal execution contexts, the attainable transcript is a singleton. -/
theorem canRecord_iff_replay (e : E) (history : List O) (tape : List U) (result : List O) :
    protocol.CanRecord e history tape result ↔ result = protocol.replay e history tape := by
  induction tape generalizing history with
  | nil => rfl
  | cons noise rest ih =>
    cases choice : protocol.choose e history with
    | none => simp only [CanRecord, replay, choice]
    | some q =>
      simp only [CanRecord, replay, choice]
      constructor
      · rintro ⟨a, possible, continues⟩
        have ha := ((protocol.agent q).possible_iff noise a).mp possible
        subst a
        exact (ih _).mp continues
      · intro h
        exact ⟨(protocol.program q).eval noise,
          ((protocol.agent q).possible_iff noise _).mpr rfl, (ih _).mpr h⟩

end AdaptiveProtocol

end WhichStep.Basic.Execution

end

section

/-! ## Support-respecting response tables

A sampled site reads one entry of a table indexed by the step and the sampler input.
Both executions share the table. A deterministic site performs no lookup.
-/

namespace WhichStep.Basic.Execution

universe v k

inductive Rule (K : Type k) (A : Type v) where
  | fixed (value : A)
  | sample (key : K)

namespace Rule

variable {K : Type k} {A : Type v}

def read (table : K → A) : Rule K A → A
  | fixed a => a
  | sample k => table k

end Rule

variable {n : Nat} {V : Fin n → Type v} {K : Fin n → Type k}

abbrev Model (V : Fin n → Type v) (K : Fin n → Type k) :=
  (i : Fin n) → Prefix V i → Rule (K i) (V i)

abbrev ResponseTape (V : Fin n → Type v) (K : Fin n → Type k) := (i : Fin n) → K i → V i

def responseTableProgram (p : Model V K) : Program (ResponseTape V K) V where
  step i pre t := (p i pre).read (t i)

end WhichStep.Basic.Execution

end

section

/-! ## Finite product laws and one-step transition probabilities

Each coordinate of a finite product has its prescribed marginal law.
The mass of a rectangle is the product of its coordinate masses.
-/

namespace WhichStep.Basic.Execution

open scoped BigOperators ENNReal

noncomputable section

namespace FiniteProduct

variable {I : Type*} {A : I → Type*} [Fintype I] [∀ i, Fintype (A i)]

/-- The finite independent product of a family of discrete probability laws. -/
def law (p : ∀ i, PMF (A i)) : PMF (∀ i, A i) := by
  classical
  refine PMF.ofFintype (fun t => ∏ i, p i (t i)) ?_
  rw [← Fintype.prod_sum (fun i a => p i a)]
  have h (i : I) : ∑ a, p i a = 1 := (tsum_fintype _).symm.trans (p i).tsum_coe
  simp [h]

theorem law_apply (p : ∀ i, PMF (A i)) (t : ∀ i, A i) :
    law p t = ∏ i, p i (t i) := rfl

/-- Rectangles factor under the product PMF, including empty events. -/
theorem rectangle (p : ∀ i, PMF (A i)) (event : ∀ i, Set (A i)) :
    (law p).toOuterMeasure {t | ∀ i, t i ∈ event i} =
      ∏ i, (p i).toOuterMeasure (event i) := by
  classical
  simp only [PMF.toOuterMeasure_apply, tsum_fintype, Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : ∀ i, t i ∈ event i
  · rw [Set.indicator_of_mem (show t ∈ {t | ∀ i, t i ∈ event i} from h), law_apply]
    exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (h i) _).symm
  · rw [Set.indicator_of_notMem (show t ∉ {t | ∀ i, t i ∈ event i} from h)]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm

/-- Evaluating the coordinate has exactly its advertised law. -/
theorem marginal (p : ∀ i, PMF (A i)) (index : I) :
    (law p).map (fun t => t index) = p index := by
  classical
  ext a
  let event (i : I) : Set (A i) := if h : i = index then {h.symm ▸ a} else Set.univ
  have rect : {t : ∀ i, A i | ∀ i, t i ∈ event i} = {t | t index = a} := by
    ext t
    constructor
    · intro h
      simpa [event] using h index
    · intro h i
      by_cases hi : i = index
      · subst i
        simpa [event] using h
      · simp [event, hi]
  calc
    _ = ((law p).map (fun t => t index)).toOuterMeasure {a} :=
      ((PMF.toOuterMeasure_apply_singleton _ _)).symm
    _ = (law p).toOuterMeasure {t | t index = a} := PMF.toOuterMeasure_map_apply _ _ _
    _ = ∏ i, (p i).toOuterMeasure (event i) := rect ▸ rectangle p event
    _ = (p index).toOuterMeasure (event index) := by
      apply Finset.prod_eq_single index
      · intro i _ hi
        simp [event, hi]
        exact (tsum_fintype _).symm.trans (p i).tsum_coe
      · simp
    _ = _ := by simp [event]

end FiniteProduct

variable {n : Nat} {V : Fin n → Type*} {K : Fin n → Type*}
variable [∀ i, Fintype (V i)] [∀ i, Fintype (K i)]

abbrev Kernels (V : Fin n → Type*) (K : Fin n → Type*) := (i : Fin n) → K i → PMF (V i)

/-- One-world input probabilities at sampled sites and point masses at fixed sites. -/
def ruleMass (κ : Kernels V K) (i : Fin n) : Rule (K i) (V i) → PMF (V i)
  | .fixed a => PMF.pure a
  | .sample key => κ i key

end

end WhichStep.Basic.Execution

end
