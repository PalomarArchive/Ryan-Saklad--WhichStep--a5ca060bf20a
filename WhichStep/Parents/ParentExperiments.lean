module

public import WhichStep.Parents.ParentDiscoveryStatement
public import WhichStep.Parents.ParentLocalPrograms

/-! # Reading the direct mechanism on a fixed unit

Clamp all variables except the target. A variable in the declared graph is a candidate
input. Whether it is a functional parent depends on the response tables on positive-mass
units. The policy reads those tables through the program's actual clamped executions.
-/

@[expose] public section

namespace WhichStep.Parents

open Basic.Execution Basic.Sequence

variable {n : ℕ} {P : ParentSets n} {V W : Fin n → Type*}

/-- Fix every observed variable other than `j` to its assigned value. -/
def fixOthers (j : Fin n) (x : Assignment V) : Intervention V :=
  fun i => if i = j then none else some (x i)

/-- Reading the target after the hard intervention, with the exogenous unit kept fixed. -/
def answer (p : LocalProgram P V W) (j : Fin n) (u : ∀ i, W i) (x : Assignment V) : V j :=
  (clamp p.toProgram (fixOthers j x)).eval u j

/-- The whole table of each local equation on this particular unit. -/
def unitTable (p : LocalProgram P V W) (u : ∀ i, W i) : ResponseTape V (P.Key V) :=
  fun i k => p.mech i k (u i)

/-- Every experiment on this unit reads one and the same collection of tables. -/
theorem perform_eq_table (p : LocalProgram P V W) (u : ∀ i, W i) (e : Model V (P.Key V)) :
    (p.perform e).eval u = (responseTableProgram e).eval (unitTable p u) := by
  funext k
  refine Program.unique_at _ _ _ ?_ k
  intro i
  rw [Program.eval_eq (p.perform e)]
  simp only [LocalProgram.run_step, responseTableProgram]
  cases e i _ <;> rfl

/-- The clamped read is exactly the response to the assigned parent values, including
settings of observational probability zero. -/
theorem answer_eq_mech (p : LocalProgram P V W) (j : Fin n) (u : ∀ i, W i)
    (x : Assignment V) :
    answer p j u x = p.mech j (fun i => x i.val) (u j) := by
  unfold answer
  rw [eval_clamp_of_none _ _ _ (by simp [fixOthers])]
  change p.mech j (P.key _) (u j) = _
  congr 1
  funext i
  have ij := P.lt_of_edge i.val j (P.mem_parents.mp i.property)
  exact eval_clamp_of_some _ _ _ (by simp [fixOthers, ne_of_lt ij])

/-- Any change requires a change at a declared input. -/
theorem answer_dependsOn (p : LocalProgram P V W) (j : Fin n) (u : ∀ i, W i) :
    DependsOn (answer p j u) (P.parents j : Set (Fin n)) := by
  intro x y agree
  rw [answer_eq_mech, answer_eq_mech]
  congr 1
  funext i
  exact agree i i.property

section Trials

variable (p : LocalProgram P (fun _ => Bool) W) (j : Fin n)
  (policy : Policy (Fin n) Bool)

/-- One adaptive request supplies the current certificates and the two random settings. -/
abbrev Request (n : ℕ) := Finset (Fin n) × (Fin n → Bool) × (Fin n → Bool)

/-- One unit is used for all reads in a trial, including the queries within a bisection. -/
def trialProgram (q : Request n) :
    Program (∀ i, W i) (fun _ : Fin 1 => Finset (Fin n)) where
  step _ _ u := QueryTree.run (answer p j u) (policy q.1 q.2.1 q.2.2)

/-- Wrap each same-unit query tree as one fresh execution of an adaptive protocol.
The implementation here evaluates the exact structural program. -/
def trialProtocol (choose : List (Finset (Fin n)) → Option (Request n)) :
    AdaptiveProtocol Unit (∀ i, W i) (Request n) (Finset (Fin n)) where
  size _ := 1
  values _ _ := Finset (Fin n)
  context _ := Unit
  program := trialProgram p j policy
  impl q _ u a := a = (trialProgram p j policy q).eval u
  agent _ := ⟨fun _ => ⟨_, (), rfl⟩, fun _ _ _ h => h⟩
  choose _ := choose
  record _ a := a 0

/-- The operational record of one fresh execution agrees exactly with the update
in the statistical guarantee. -/
theorem trial_record_iff {choose : List (Finset (Fin n)) → Option (Request n)}
    {history : List (Finset (Fin n))} {R : Finset (Fin n)} {x y : Fin n → Bool}
    (next : choose history = some (R, x, y)) (u : ∀ i, W i) (result : List (Finset (Fin n))) :
    (trialProtocol p j policy choose).CanRecord () history [u] result ↔
      result = history ++ [advance policy (answer p j) R (u, x, y)] := by
  rw [AdaptiveProtocol.canRecord_iff_replay, AdaptiveProtocol.replay]
  simp only [trialProtocol, next]
  rw [AdaptiveProtocol.replay, Program.eval_eq]
  rfl

end Trials

end WhichStep.Parents
