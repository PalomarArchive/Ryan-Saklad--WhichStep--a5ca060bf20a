module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-! # Which step broke the agent? The three statements about final verdicts

This file states Theorem 1, Theorem 2 and Corollary 3 of the paper *Which Step Broke the Agent?*
It uses Mathlib and nothing else. `Solution.lean` proves the three statements.

A run of an agent has `T` steps. Each step gives an answer from a finite alphabet `A` with at
least two members. The run `s` was recorded, and the grader `g` rejected it. After every history
the probabilities `K` of the next answer are known. Two things are not known: how the agent turns
random inputs into answers, and which further variables a finer description of the agent has. The
theorems say which verdicts of the form "these steps caused the failure" hold in every case, and
how to read this off from `K`, `s` and `g`.

Steps are counted from zero, so that the history of step `t` has `t` answers.
-/

@[expose] public section

namespace WhichStep.Main

open MeasureTheory Classical

/-! ## Structural models and their refinements -/

section Causes

variable {U ι : Type} {V : ι → Type}

/-- A structural model without cycles. `U` is the type of the contexts and `ι` the type of the
variables. The variable `i` has values in `V i`. Its equation reads the context and the variables
of smaller rank, and nothing else. -/
structure Model (U ι : Type) (V : ι → Type) where
  rank : ι → ℕ
  eqn : U → (i : ι) → ((j : ι) → rank j < rank i → V j) → V i

/-- The value of the variable `i` in the context `u` under the intervention `d`. The intervention
sets the variable `j` to `v` if `d j = some v`. If `d j = none`, then `j` follows its equation. -/
def Model.solve (M : Model U ι V) (u : U) (d : (j : ι) → Option (V j)) (i : ι) : V i :=
  (d i).getD (M.eqn u i fun j _ => M.solve u d j)
termination_by M.rank i

/-- The actual value of the variable `i` in the context `u`. Nobody intervenes. -/
def Model.actual (M : Model U ι V) (u : U) (i : ι) : V i :=
  M.solve u (fun _ => none) i

/-- A **refinement** of the model `M`. It adds the variables `New`, and all its equations may
differ from those of `M`. One condition must hold: in every context, every intervention on the old
variables gives every old variable the same value as in `M`. -/
structure Refinement (M : Model U ι V) where
  New : Type
  Values : New → Type
  model : Model U (ι ⊕ New) (Sum.elim V Values)
  same : ∀ (u : U) (d : (i : ι) → Option (V i)) (i : ι),
    model.solve u (fun | .inl j => d j | .inr _ => none) (.inl i) = M.solve u d i

/-! ## The three tests of actual cause -/

/-- The three definitions by Halpern and Pearl, of 2001, 2005 and 2015. -/
inductive Version
  | original
  | updated
  | modified

/-- The intervention of the restoration test. It sets the group `C` to its actual values. A
variable that the contingency `c` sets keeps this value if it is in `P`. Any further variable is
held at its actual value if it is in `Z`. The rest follow their equations. -/
noncomputable def Model.restore (M : Model U ι V) (u : U) (C : Set ι) (c : (i : ι) → Option (V i))
    (P Z : Set ι) : (i : ι) → Option (V i) :=
  fun i =>
    if i ∈ C then some (M.actual u i)
    else if c i = none then (if i ∈ Z then some (M.actual u i) else none)
    else (if i ∈ P then c i else none)

/-- The group `C` **passes** the test for the outcome `y` in the context `u`.

* `modified`: some intervention changes the outcome. It treats the members of `C` in any way. Each
  other variable follows its equation or is held at its actual value.
* `original`: there is a contingency `c` that sets variables outside `C`, but not the outcome, to
  any values. Under `c`, suitable values `v` of the group change the outcome. If the group is then
  put back to its actual values, the outcome is back at its actual value, and it stays there if any
  further variables `Z` are held at their actual values.
* `updated`: the same, but the outcome must also be back if any part `P` of the contingency is in
  force and the rest of it is not. -/
def Model.Passes (M : Model U ι V) (version : Version) (u : U) (C : Set ι) (y : ι) : Prop :=
  match version with
  | .modified => ∃ d : (i : ι) → Option (V i),
      (∀ i ∉ C, d i = none ∨ d i = some (M.actual u i)) ∧ M.solve u d y ≠ M.actual u y
  | .original => ∃ c : (i : ι) → Option (V i),
      (∀ i, i ∈ C ∨ i = y → c i = none) ∧
      (∃ v : (i : ι) → V i,
        M.solve u (fun i => if i ∈ C then some (v i) else c i) y ≠ M.actual u y) ∧
      ∀ Z, M.solve u (M.restore u C c Set.univ Z) y = M.actual u y
  | .updated => ∃ c : (i : ι) → Option (V i),
      (∀ i, i ∈ C ∨ i = y → c i = none) ∧
      (∃ v : (i : ι) → V i,
        M.solve u (fun i => if i ∈ C then some (v i) else c i) y ≠ M.actual u y) ∧
      ∀ P Z, M.solve u (M.restore u C c P Z) y = M.actual u y

/-- The group `C` is a **cause** of the outcome `y`. It does not contain the outcome, it passes the
test, and no proper subset of it passes. -/
def Model.IsCause (M : Model U ι V) (version : Version) (u : U) (C : Set ι) (y : ι) : Prop :=
  y ∉ C ∧ M.Passes version u C y ∧ ∀ D ⊂ C, ¬ M.Passes version u D y

end Causes

/-! ## Runs of an agent -/

variable {A : Type} {T : ℕ} {K : List A → PMF A}

/-- The recorded history before step `t`: the first `t` answers of `s`. -/
def before (s : Fin T → A) (t : Fin T) : List A :=
  (List.ofFn s).take t

/-- A **compatible sampler** computes the next answer from the complete history and one random
input. After every history that a run of `T` steps can still extend, each answer `b` has the known
probability `K h b`. -/
structure Sampler (K : List A → PMF A) (T : ℕ) where
  /-- The type of the random input of one step. -/
  Input : Type
  [space : MeasurableSpace Input]
  /-- The law of the random input of one step. -/
  law : Measure Input
  [prob : IsProbabilityMeasure law]
  /-- The next answer. -/
  answer : List A → Input → A
  compatible : ∀ h : List A, h.length < T → ∀ b,
    MeasurableSet {z | answer h z = b} ∧ law {z | answer h z = b} = K h b

attribute [instance] Sampler.space Sampler.prob

/-- The law of the random inputs given that the run was `s`. Before this is known, the inputs of
the `T` steps are independent. The run is `s` exactly when each step returns the recorded answer at
the recorded history. -/
noncomputable def Sampler.given (S : Sampler K T) (s : Fin T → A) : Measure (Fin T → S.Input) :=
  ProbabilityTheory.cond (Measure.pi fun _ => S.law) {w | ∀ t, S.answer (before s t) (w t) = s t}

/-- The variables of a run are `none`, the outcome, and `some t`, the answer of step `t`. The
outcome is `true` for success and `false` for failure. -/
def Value (A : Type) {T : ℕ} : Option (Fin T) → Type
  | none => Bool
  | some _ => A

/-- The structural model of a run. A context `w` holds the random inputs of all steps. The sampler
computes the answer of step `t` from the earlier answers and the input `w t`. The grader computes
the outcome from all answers. -/
def Sampler.model (S : Sampler K T) (g : List A → Bool) :
    Model (Fin T → S.Input) (Option (Fin T)) (Value A) where
  rank
    | none => T
    | some t => t
  eqn w
    | none => fun x => g (List.ofFn fun t : Fin T => x (some t) t.isLt)
    | some t => fun x =>
        S.answer (List.ofFn fun r : Fin t => x (some ⟨r, r.isLt.trans t.isLt⟩) r.isLt) (w t)

/-- The steps in `D` as variables of a refinement. -/
def steps {New : Type} (D : Finset (Fin T)) : Set (Option (Fin T) ⊕ New) :=
  {i | ∃ t ∈ D, i = .inl (some t)}

/-! ## Final verdicts and the backward tests -/

section Verdicts

variable (K) (s : Fin T → A) (g : List A → Bool)

/-- A **final yes** for the group `D`: for every compatible sampler and in every refinement, `D` is
a cause of the failure almost surely given the recorded run. -/
def FinalYes (version : Version) (D : Finset (Fin T)) : Prop :=
  ∀ (S : Sampler K T) (R : Refinement (S.model g)),
    ∀ᵐ w ∂S.given s, R.model.IsCause version w (steps D) (.inl none)

/-- A **final no** for the group `D`: for every compatible sampler and in every refinement, `D` is
not a cause of the failure almost surely given the recorded run. -/
def FinalNo (version : Version) (D : Finset (Fin T)) : Prop :=
  ∀ (S : Sampler K T) (R : Refinement (S.model g)),
    ∀ᵐ w ∂S.given s, ¬ R.model.IsCause version w (steps D) (.inl none)

/-- The answer `b` is a possible natural answer after the history `h`. It has positive probability,
and it is the recorded answer if `h` is a recorded history. -/
def Natural (h : List A) (b : A) : Prop :=
  0 < K h b ∧ ∀ t, h = before s t → b = s t

/-- The mark `Force`. A complete history has it if the grader accepts. An earlier history has it if
the recorded answer leads to a marked child, or if every possible natural answer does. -/
def Force (h : List A) : Prop :=
  if more : h.length < T then
    Force (h ++ [s ⟨h.length, more⟩]) ∨ ∀ b, Natural K s h b → Force (h ++ [b])
  else g h = true
termination_by T - h.length
decreasing_by all_goals simp only [List.length_append, List.length_singleton]; omega

/-- The mark `Can`. It is defined like `Force`, with *some* in place of *every*. -/
def Can (h : List A) : Prop :=
  if more : h.length < T then
    Can (h ++ [s ⟨h.length, more⟩]) ∨ ∃ b, Natural K s h b ∧ Can (h ++ [b])
  else g h = true
termination_by T - h.length
decreasing_by all_goals simp only [List.length_append, List.length_singleton]; omega

/-- The mark `F_D(h, k)` of the paper, with a budget of `k` edits in the group `D`. A complete
history has it if the grader accepts. An earlier history has it in three cases: the recorded answer
leads to a marked child; the next step is in `D` and one paid edit leads to a marked child; every
possible natural answer leads to a marked child. -/
def Budget (D : Finset (Fin T)) (h : List A) (k : ℕ) : Prop :=
  if more : h.length < T then
    Budget D (h ++ [s ⟨h.length, more⟩]) k ∨
    (⟨h.length, more⟩ ∈ D ∧ 0 < k ∧ ∃ b, Budget D (h ++ [b]) (k - 1)) ∨
    ∀ b, Natural K s h b → Budget D (h ++ [b]) k
  else g h = true
termination_by T - h.length
decreasing_by all_goals simp only [List.length_append, List.length_singleton]; omega

end Verdicts

/-! ## The statements -/

variable [Finite A] [Nontrivial A] {s : Fin T → A} {g : List A → Bool}

/-- **Theorem 1 (one step).** The recorded run `s` has positive probability and failed.

1. For all three definitions, step `t` is a final yes exactly when `Force` holds after some change
   of its answer.
2. No step is a final no.
3. In the original model alone, the modified test gives a certain no exactly when no answer
   different from the recorded one leads to a child with the mark `Can`.
4. If neither mark decides the verdict in the original model, then under one compatible sampler
   both answers have positive probability given the recorded run. -/
theorem one_step (recorded : ∀ t, 0 < K (before s t) (s t)) (failed : g (List.ofFn s) = false)
    (t : Fin T) :
    (∀ version, FinalYes K s g version {t} ↔ ∃ a ≠ s t, Force K s g (before s t ++ [a])) ∧
    (∀ version, ¬ FinalNo K s g version {t}) ∧
    ((∀ S : Sampler K T, ∀ᵐ w ∂S.given s, ¬ (S.model g).IsCause .modified w {some t} none) ↔
      ¬ ∃ a ≠ s t, Can K s g (before s t ++ [a])) ∧
    ((¬ ∃ a ≠ s t, Force K s g (before s t ++ [a])) → (∃ a ≠ s t, Can K s g (before s t ++ [a])) →
      ∃ S : Sampler K T,
        0 < S.given s {w | (S.model g).IsCause .modified w {some t} none} ∧
        0 < S.given s {w | ¬ (S.model g).IsCause .modified w {some t} none}) := by
  sorry

/-- **Theorem 2 (every group).** The recorded run `s` has positive probability and failed. Let `D`
be a group of steps.

1. If `D` has one member, then for all three definitions it is a final yes exactly when `F_D(1)`
   holds.
2. If `D` has `m ≥ 2` members, then it is never a final yes. It is a final no under the modified
   test exactly when `F_D(m - 1)` holds, under the updated test exactly when `F_D(m)` holds, and
   under the original test always.
3. The mark `F_D(k)` holds exactly when, for every compatible sampler and almost surely given the
   recorded run, some part `C` of `D` with at most `k` members passes the modified test in the
   original model. The part `C` may depend on the random inputs.
4. If neither verdict is final, then under one compatible sampler each answer has positive
   probability given the recorded run, each in a suitable refinement. -/
theorem every_group (recorded : ∀ t, 0 < K (before s t) (s t)) (failed : g (List.ofFn s) = false)
    (D : Finset (Fin T)) :
    (D.card = 1 → ∀ version, FinalYes K s g version D ↔ Budget K s g D [] 1) ∧
    (2 ≤ D.card →
      (∀ version, ¬ FinalYes K s g version D) ∧
      (FinalNo K s g .modified D ↔ Budget K s g D [] (D.card - 1)) ∧
      (FinalNo K s g .updated D ↔ Budget K s g D [] D.card) ∧
      FinalNo K s g .original D) ∧
    (∀ k, Budget K s g D [] k ↔ ∀ S : Sampler K T, ∀ᵐ w ∂S.given s,
      ∃ C ⊆ D, C.card ≤ k ∧ (S.model g).Passes .modified w {i | ∃ t ∈ C, i = some t} none) ∧
    (∀ version, ¬ FinalYes K s g version D → ¬ FinalNo K s g version D →
      ∃ S : Sampler K T,
        (∃ R : Refinement (S.model g),
          0 < S.given s {w | R.model.IsCause version w (steps D) (.inl none)}) ∧
        ∃ R : Refinement (S.model g),
          0 < S.given s {w | ¬ R.model.IsCause version w (steps D) (.inl none)}) := by
  sorry

/-- **Corollary 3 (at least one of these).** The recorded run `s` has positive probability and
failed. A step is blamed if it belongs to some cause, which may also contain new variables. For
each definition the following are equivalent. For every compatible sampler and in every
refinement, some member of `D` is blamed almost surely given the recorded run. The group `D` is
certain, which means that `F_D(m)` holds for its number `m` of members. -/
theorem at_least_one (recorded : ∀ t, 0 < K (before s t) (s t)) (failed : g (List.ofFn s) = false)
    (D : Finset (Fin T)) (version : Version) :
    (∀ (S : Sampler K T) (R : Refinement (S.model g)), ∀ᵐ w ∂S.given s,
      ∃ t ∈ D, ∃ C, R.model.IsCause version w C (.inl none) ∧ .inl (some t) ∈ C) ↔
    Budget K s g D [] D.card := by
  sorry

end WhichStep.Main
