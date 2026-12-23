module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import WhichStep.Joint.Certainty
public import WhichStep.Joint.Joint
public import WhichStep.Joint.Open

/-! # The proofs of the three statements about final verdicts

The definitions and the statements are those of `Challenge.lean`, word for word. The section
between them connects these definitions with those of the project. The main difference is the
context of a model. In this file it holds the random inputs of all steps. In the project it is the
table of the answers that the sampler would give after every history.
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

/-! ## Models, tests and refinements in the form of the project -/

section Translation

open Structural (Refines Keeps old)

variable {U ι : Type} {V : ι → Type}

/-- The model in the form of the project. -/
def Model.own (M : Model U ι V) : Structural.Model U ι V := ⟨M.rank, M.eqn⟩

theorem Model.own_solve (M : Model U ι V) (u : U) (d : (i : ι) → Option (V i)) :
    M.own.solve u d = M.solve u d :=
  (M.own.solve_unique u d (M.solve u d) fun i => by rw [Model.solve]; rfl).symm

theorem Model.own_actual (M : Model U ι V) (u : U) : M.own.actual u = M.actual u :=
  M.own_solve u _

/-- The definition in the form of the project. -/
def Version.own : Version → Structural.Version
  | .original => .original
  | .updated => .updated
  | .modified => .modified

theorem Model.restore_eq (M : Model U ι V) (u : U) (C : Set ι) (c : (i : ι) → Option (V i))
    (P Z : ι → Prop) : Structural.reset M.own u (· ∈ C) c P Z =
      M.restore u C c {i | P i} {i | Z i} := by
  unfold Structural.reset
  rw [M.own_actual]
  rfl

theorem Model.contingency_iff (M : Model U ι V) (u : U) (C : Set ι) (y : ι)
    (c : (i : ι) → Option (V i)) : Structural.Contingency M.own u (· ∈ C) y c ↔
      (∀ i, i ∈ C ∨ i = y → c i = none) ∧
      (∃ v : (i : ι) → V i,
        M.solve u (fun i => if i ∈ C then some (v i) else c i) y ≠ M.actual u y) ∧
      ∀ Z, M.solve u (M.restore u C c Set.univ Z) y = M.actual u y := by
  have all : ({i | True} : Set ι) = Set.univ := Set.eq_univ_of_forall fun _ => trivial
  constructor
  · intro h
    refine ⟨h.others, h.changes.imp fun v hv => ?_, fun Z => ?_⟩
    · rwa [M.own_solve, M.own_actual] at hv
    · have := h.safe (· ∈ Z)
      rwa [M.restore_eq, M.own_solve, M.own_actual, all] at this
  · intro h
    refine ⟨h.1, h.2.1.imp fun v hv => ?_, fun Z => ?_⟩
    · rw [M.own_solve, M.own_actual]
      exact hv
    · rw [M.restore_eq, M.own_solve, M.own_actual, all]
      exact h.2.2 _

theorem Model.passes_iff (M : Model U ι V) (v : Version) (u : U) (C : Set ι) (y : ι) :
    M.Passes v u C y ↔ v.own.Passes M.own u (· ∈ C) y := by
  cases v with
  | modified =>
    refine exists_congr fun d => and_congr (forall_congr' fun i => ?_) ?_
    · rw [M.own_actual]
      exact or_iff_not_imp_left.symm
    · change _ ↔ ¬ M.own.solve u d y = M.own.actual u y
      rw [M.own_solve, M.own_actual]
  | original => exact exists_congr fun c => (M.contingency_iff u C y c).symm
  | updated =>
    refine exists_congr fun c => ?_
    rw [M.contingency_iff]
    simp only [M.restore_eq, M.own_solve, M.own_actual]
    exact ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2 _⟩, fun P Z => h.2.2 _ _⟩,
      fun h => ⟨h.1.1, h.1.2.1, fun P Z => h.2 (· ∈ P) (· ∈ Z)⟩⟩

theorem Model.isCause_iff (M : Model U ι V) (v : Version) (u : U) (C : Set ι) (y : ι) :
    M.IsCause v u C y ↔ v.own.Cause M.own u (· ∈ C) y := by
  unfold Model.IsCause Structural.Version.Cause
  rw [M.passes_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h D sub p i hi => ?_, fun h D sub p => ?_⟩)
  · by_contra no
    exact h {i | D i} ⟨sub, fun rev => no (rev hi)⟩ ((M.passes_iff ..).mpr p)
  · exact sub.2 (h (· ∈ D) (fun i hi => sub.1 hi) ((M.passes_iff ..).mp p))

theorem Refinement.solve {M : Model U ι V} (R : Refinement M) (u : U)
    (d : (i : ι) → Option (V i)) (D : (k : ι ⊕ R.New) → Option (Sum.elim V R.Values k))
    (kept : ∀ i, D (.inl i) = d i) (new : ∀ n, D (.inr n) = none) (i : ι) :
    R.model.solve u D (.inl i) = M.solve u d i := by
  refine Eq.trans ?_ (R.same u d i)
  congr 1
  funext k
  cases k with
  | inl j => exact kept j
  | inr n => exact new n

theorem Refinement.refines {M : Model U ι V} (R : Refinement M) :
    Refines (Sum.inl (α := ι)) R.model.own M.own := fun u d D lifts i =>
  (congrFun (R.model.own_solve u D) (.inl i)).trans
    ((R.solve u d D lifts.1 (fun _ => lifts.2 _ fun _ => Sum.inl_ne_inr) i).trans
      (congrFun (M.own_solve u d) i).symm)

/-- A refinement in the form of the project is one of this file. -/
def refinement {M : Model U ι V} {ν : Type} {W : ν → Type}
    (N : Structural.Model U (ι ⊕ ν) (Sum.elim V W)) (ref : Refines (Sum.inl (α := ι)) N M.own) :
    Refinement M where
  New := ν
  Values := W
  model := ⟨N.rank, N.eqn⟩
  same u d i := by
    rw [← Model.own_solve, ← Model.own_solve]
    exact ref u d _ ⟨fun _ => rfl, fun k h => by
      cases k with
      | inl j => exact absurd rfl (h j)
      | inr _ => rfl⟩ i

/-! Verdicts in two contexts with the same solutions agree. -/

section Same

variable {U' : Type} {M : Structural.Model U ι V} {M' : Structural.Model U' ι V} {u : U} {u' : U'}

theorem passes_congr (h : M.solve u = M'.solve u') (v : Structural.Version) (C : ι → Prop)
    (y : ι) : v.Passes M u C y ↔ v.Passes M' u' C y := by
  have a : M.actual u = M'.actual u' := congrFun h _
  have r : Structural.reset M u C = Structural.reset M' u' C := by
    unfold Structural.reset
    rw [a]
  have c : ∀ w, Structural.Contingency M u C y w ↔ Structural.Contingency M' u' C y w := by
    refine fun w => ⟨fun k => ⟨k.others, ?_, ?_⟩, fun k => ⟨k.others, ?_, ?_⟩⟩
    · exact h ▸ a ▸ k.changes
    · exact h ▸ a ▸ r ▸ k.safe
    · exact h ▸ a ▸ k.changes
    · exact h ▸ a ▸ r ▸ k.safe
  cases v with
  | modified =>
    simp only [Structural.Version.Passes, Structural.Passes, Structural.Budget, Keeps, h, a]
  | original => exact exists_congr c
  | updated => simp only [Structural.Version.Passes, c, h, a, r]

theorem cause_congr (h : M.solve u = M'.solve u') (v : Structural.Version) (C : ι → Prop)
    (y : ι) : v.Cause M u C y ↔ v.Cause M' u' C y := by
  simp only [Structural.Version.Cause, passes_congr h]

end Same

end Translation

/-! ## Samplers in the form of the project -/

section Samplers

open Basic.Sequence (TokenKernel tapeLaw rollout rollout_eq_iff)
open Basic.Probability (IsRowStochastic)
open Structural (Refines Keeps old)
open Joint (response Sure Fixed group Observed Allowed Pass Within Alternative backward)

variable {A : Type} {T : ℕ} {K : List A → PMF A} {s : Fin T → A} {g : List A → Bool}

/-- The probabilities as real numbers. -/
noncomputable def real (K : List A → PMF A) : TokenKernel A := fun h a => (K h a).toReal

theorem real_pos {h : List A} {a : A} : 0 < real K h a ↔ 0 < K h a := by
  rw [real, ENNReal.toReal_pos_iff]
  exact and_iff_left ((K h).apply_lt_top a)

theorem real_stochastic [Fintype A] (K : List A → PMF A) : IsRowStochastic (real K) := by
  refine fun h => ⟨fun a => ENNReal.toReal_nonneg, ?_⟩
  unfold real
  rw [← ENNReal.toReal_sum fun a _ => (K h).apply_ne_top a, ← tsum_fintype (L := .unconditional A),
    (K h).tsum_coe]
  rfl

theorem length_before (s : Fin T → A) (t : Fin T) : (before s t).length = t := by
  simp [before]

theorem observed (recorded : ∀ t, 0 < K (before s t) (s t)) : Observed (real K) s :=
  fun t => real_pos.mpr (recorded t)

theorem natural_iff {h : List A} {b : A} : Natural K s h b ↔ Allowed (real K) s h b :=
  and_congr real_pos.symm Iff.rfl

/-- A sampler in the form of the project is one of this file. -/
def sampler {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : List A → Ω → A} (hf : Replay.IsSampler (real K) T μ f) : Sampler K T where
  Input := Ω
  law := μ
  answer := f
  compatible h lt b := ⟨hf.fibres h b,
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ((K h).apply_ne_top b)).mp (hf.law h lt b)⟩

/-- Only the answers after histories with fewer than `T` answers matter to the given run. -/
theorem Sampler.given_eq (S : Sampler K T) (s : Fin T → A) {f : List A → S.Input → A}
    (same : ∀ h : List A, h.length < T → f h = S.answer h) :
    S.given s = ProbabilityTheory.cond (tapeLaw S.law T) {w | rollout f [] T w = s} := by
  unfold Sampler.given
  congr 1
  ext w
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, rollout_eq_iff]
  refine forall_congr' fun t => ?_
  change _ ↔ f (before s t) (w t) = s t
  rw [same _ (by rw [length_before]; exact t.isLt)]

variable [Inhabited A]

/-- The answers that the sampler gives after every history on the random inputs `w`. -/
def Sampler.table (S : Sampler K T) (w : Fin T → S.Input) : List A → A := response S.answer w

/-- The sampler with a fixed answer after complete histories. -/
def Sampler.cut (S : Sampler K T) (h : List A) (z : S.Input) : A :=
  if h.length < T then S.answer h z else default

theorem Sampler.cut_isSampler (S : Sampler K T) : Replay.IsSampler (real K) T S.law S.cut where
  fibres h a := by
    by_cases lt : h.length < T
    · simpa only [Sampler.cut, ite_eq_left lt] using (S.compatible h lt a).1
    · simp only [Sampler.cut, ite_eq_right lt, MeasurableSet.const]
  law h lt a := by
    simp only [Sampler.cut, ite_eq_left lt, measureReal_def, (S.compatible h lt a).2, real]

theorem Sampler.table_cut (S : Sampler K T) (w : Fin T → S.Input) :
    response S.cut w = S.table w := by
  funext h
  unfold Sampler.table response
  by_cases lt : h.length < T
  · simp only [dite_eq_left lt, Sampler.cut, ite_eq_left lt]
  · simp only [dite_eq_right lt]

/-- Certainty in the form of the project. -/
theorem sure_iff (P : (List A → A) → Prop) :
    Sure (real K) s P ↔ ∀ S : Sampler K T, ∀ᵐ w ∂S.given s, P (S.table w) := by
  constructor
  · intro h S
    rw [S.given_eq s (f := S.cut) fun h lt => funext fun z => ite_eq_left lt]
    simpa only [S.table_cut] using h S.cut_isSampler
  · intro h Ω _ μ _ f hf
    have := h (sampler hf)
    rwa [(sampler hf).given_eq s (f := f) fun _ _ => rfl] at this

/-- On the random inputs `w` the run has the same solutions as the model of the project has on the
table of `w`. -/
theorem Sampler.solve_eq (S : Sampler K T) (g : List A → Bool) (w : Fin T → S.Input) :
    (S.model g).own.solve w = (Joint.model T g).solve (S.table w) := by
  funext d
  refine (Joint.model T g).solve_unique (S.table w) d _ fun i => ?_
  rw [Structural.Model.solve]
  congr 1
  cases i with
  | none => rfl
  | some t =>
    change S.answer (List.ofFn _) (w t) = response S.answer w (List.ofFn _)
    have len : (List.ofFn fun r : Fin t => (S.model g).own.solve w d
        (some ⟨r, r.isLt.trans t.isLt⟩)).length = t := List.length_ofFn
    unfold response
    rw [dite_eq_left (len.trans_lt t.isLt)]
    congr 2
    exact Fin.ext len.symm

theorem Sampler.pass_iff (S : Sampler K T) (g : List A → Bool) (w : Fin T → S.Input)
    (C : Finset (Fin T)) : Pass g C (S.table w) ↔
      Structural.Passes (S.model g).own w (Keeps (S.model g).own w none) (group C) :=
  (passes_congr (S.solve_eq g w) .modified _ _).symm

/-- A model on tables, read on the random inputs. -/
def Sampler.pull (S : Sampler K T) {κ : Type} {W : κ → Type}
    (N : Structural.Model (List A → A) κ W) : Structural.Model (Fin T → S.Input) κ W :=
  ⟨N.rank, fun w => N.eqn (S.table w)⟩

theorem Sampler.pull_solve (S : Sampler K T) {κ : Type} {W : κ → Type}
    (N : Structural.Model (List A → A) κ W) (w : Fin T → S.Input) :
    (S.pull N).solve w = N.solve (S.table w) := by
  funext d
  refine N.solve_unique _ d _ fun i => ?_
  rw [Structural.Model.solve]
  rfl

variable {ν : Type} {W : ν → Type}
  {N : Structural.Model (List A → A) (Option (Fin T) ⊕ ν) (Sum.elim (Joint.Value A) W)}

/-- A refinement on tables gives one on the random inputs. -/
def Sampler.refinement (S : Sampler K T)
    (ref : Refines (Sum.inl (α := Option (Fin T))) N (Joint.model T g)) :
    Refinement (S.model g) :=
  Main.refinement (S.pull N) fun w d D l i =>
    (congrFun (congrFun (S.pull_solve N w) D) (.inl i)).trans
      ((ref (S.table w) d D l i).trans (congrFun (congrFun (S.solve_eq g w) d) i).symm)

theorem Sampler.refinement_isCause (S : Sampler K T)
    (ref : Refines (Sum.inl (α := Option (Fin T))) N (Joint.model T g)) (v : Version)
    (w : Fin T → S.Input) (C : Set (Option (Fin T) ⊕ (S.refinement ref).New))
    (y : Option (Fin T) ⊕ (S.refinement ref).New) :
    (S.refinement ref).model.IsCause v w C y ↔ v.own.Cause N (S.table w) (· ∈ C) y :=
  (Model.isCause_iff _ _ _ _ _).trans (cause_congr (S.pull_solve N w) _ _ _)

omit [Inhabited A] in
theorem steps_eq {New : Type} (D : Finset (Fin T)) :
    (· ∈ (steps D : Set (Option (Fin T) ⊕ New))) = old (group D) := by
  funext k
  refine propext ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨some t, ht, rfl⟩
  · rintro ⟨_ | t, ht, rfl⟩
    · exact ht.elim
    · exact ⟨t, ht, rfl⟩

theorem Sampler.refinement_steps (S : Sampler K T)
    (ref : Refines (Sum.inl (α := Option (Fin T))) N (Joint.model T g)) (v : Version)
    (w : Fin T → S.Input) (D : Finset (Fin T)) :
    (S.refinement ref).model.IsCause v w (steps D) (.inl none) ↔
      v.own.Cause N (S.table w) (old (group D)) (.inl none) := by
  rw [← steps_eq]
  exact S.refinement_isCause ref v w (steps D) (.inl none)

/-- A final verdict of this file is certain and fixed in the form of the project. -/
theorem sure_fixed [Fintype A] {D : Finset (Fin T)} {v : Version} (b : Bool)
    (h : ∀ (S : Sampler K T) (R : Refinement (S.model g)), ∀ᵐ w ∂S.given s,
      (R.model.IsCause v w (steps D) (.inl none) ↔ b = true)) :
    Sure (real K) s (Fixed v.own g D b) := by
  rw [Joint.sure_fixed_iff (real_stochastic K)]
  intro ν W N ref
  rw [sure_iff]
  intro S
  exact (h S (S.refinement ref)).mono fun w hw => (S.refinement_steps ref v w D).symm.trans hw

/-! ## The marks in the form of the project -/

omit [Inhabited A] in
theorem budget_iff (D : Finset (Fin T)) : ∀ (n : ℕ) (h : List A) (k : ℕ), h.length + n = T →
    (Budget K s g D h k ↔ Joint.Force (real K) s g D n h k) := by
  intro n
  induction n with
  | zero =>
    intro h k len
    rw [Budget, dite_eq_right (by omega)]
    rfl
  | succ n ih =>
    intro h k len
    have next (b : A) (k : ℕ) := ih (h ++ [b]) k (by simp; omega)
    have more : h.length < T := by omega
    rw [Budget, dite_eq_left more]
    simp only [next, natural_iff]
    refine ⟨fun m => ⟨⟨h.length, more⟩, rfl, m⟩, ?_⟩
    rintro ⟨i, eq, m⟩
    obtain rfl : ⟨h.length, more⟩ = i := Fin.ext eq
    exact m

omit [Inhabited A] in
theorem force_iff (D : Finset (Fin T)) : ∀ (n : ℕ) (h : List A), h.length + n = T →
    (Force K s g h ↔ Joint.Force (real K) s g D n h 0) := by
  intro n
  induction n with
  | zero =>
    intro h len
    rw [Force, dite_eq_right (by omega)]
    rfl
  | succ n ih =>
    intro h len
    have next (b : A) := ih (h ++ [b]) (by simp; omega)
    have more : h.length < T := by omega
    rw [Force, dite_eq_left more]
    simp only [next, natural_iff]
    refine ⟨fun m => ⟨⟨h.length, more⟩, rfl, m.imp_right .inr⟩, ?_⟩
    rintro ⟨i, eq, m⟩
    obtain rfl : ⟨h.length, more⟩ = i := Fin.ext eq
    exact m.imp_right fun m => m.resolve_left fun e => lt_irrefl _ e.2.1

omit [Inhabited A] in
theorem can_iff (D : Finset (Fin T)) : ∀ (n : ℕ) (h : List A), h.length + n = T →
    (Can K s g h ↔ Joint.Can (real K) s g D n h 0) := by
  intro n
  induction n with
  | zero =>
    intro h len
    rw [Can, dite_eq_right (by omega)]
    rfl
  | succ n ih =>
    intro h len
    have next (b : A) := ih (h ++ [b]) (by simp; omega)
    have more : h.length < T := by omega
    rw [Can, dite_eq_left more]
    simp only [next, natural_iff]
    refine ⟨fun m => ⟨⟨h.length, more⟩, rfl, m.imp_right .inr⟩, ?_⟩
    rintro ⟨i, eq, m⟩
    obtain rfl : ⟨h.length, more⟩ = i := Fin.ext eq
    exact m.imp_right fun m => m.resolve_left fun e => lt_irrefl _ e.2.1

omit [Inhabited A] in
theorem force_alternative (t : Fin T) : (∃ a ≠ s t, Force K s g (before s t ++ [a])) ↔
    Alternative (fun h P => ∀ a, Allowed (real K) s h a → P a) s g t :=
  exists_congr fun a => and_congr Iff.rfl (force_iff {t} _ _ (by
    rw [List.length_append, length_before, List.length_singleton]; omega))

omit [Inhabited A] in
theorem can_alternative (t : Fin T) : (∃ a ≠ s t, Can K s g (before s t ++ [a])) ↔
    Alternative (fun h P => ∃ a, Allowed (real K) s h a ∧ P a) s g t :=
  exists_congr fun a => and_congr Iff.rfl (can_iff {t} _ _ (by
    rw [List.length_append, length_before, List.length_singleton]; omega))

/-! ## Verdicts in every refinement from a passing group -/

variable {S : Sampler K T} {D : Finset (Fin T)} {w : Fin T → S.Input}

omit [Inhabited A] in
theorem model_total (S : Sampler K T) (g : List A → Bool) :
    ∀ i j, (S.model g).own.rank i = (S.model g).own.rank j → i = j := by
  rintro (_ | i) (_ | j) h
  · rfl
  · exact absurd h j.isLt.ne'
  · exact absurd h i.isLt.ne
  · exact congrArg some (Fin.ext h)

omit [Inhabited A] in
theorem two_members (many : 2 ≤ D.card) {x : Option (Fin T)}
    (eq : ∀ t ∈ D, some t = x) : False := by
  obtain ⟨i, j, hi, hj, ne⟩ := Finset.one_lt_card_iff.mp many
  exact ne (Option.some.inj ((eq i hi).trans (eq j hj).symm))

theorem yes_of_pass (R : Refinement (S.model g)) (v : Version) {t : Fin T}
    (p : Pass g {t} (S.table w)) : R.model.IsCause v w (steps {t}) (.inl none) := by
  rw [S.pass_iff, Joint.group_singleton] at p
  rw [Model.isCause_iff, steps_eq, Joint.group_singleton]
  have := Structural.passing_variable_persists (W := Sum.elim (Value A) R.Values)
    (e := Sum.inl (α := Option (Fin T))) Structural.inl_inj R.model.own (S.model g).own R.refines w
    (Option.some_ne_none t) p v.own
  rwa [show old (ν := R.New) (fun k => k = some t) = _ from Structural.image_single Sum.inl _]

omit [Inhabited A] in
theorem original_no (R : Refinement (S.model g)) (many : 2 ≤ D.card) :
    ¬ R.model.IsCause .original w (steps D) (.inl none) := by
  rw [Model.isCause_iff]
  intro h
  obtain ⟨x, eq⟩ := Structural.original_cause_single h
  have at_ (t) (ht : t ∈ D) : (.inl (some t) : Option (Fin T) ⊕ R.New) = x :=
    (iff_of_eq (congrFun eq _)).mp ⟨t, ht, rfl⟩
  obtain ⟨i, j, hi, hj, ne⟩ := Finset.one_lt_card_iff.mp many
  exact ne (Option.some.inj (Sum.inl.inj ((at_ i hi).trans (at_ j hj).symm)))

theorem updated_no (R : Refinement (S.model g)) (many : 2 ≤ D.card)
    (p : Pass g D (S.table w)) : ¬ R.model.IsCause .updated w (steps D) (.inl none) := by
  rw [S.pass_iff] at p
  rw [Model.isCause_iff, steps_eq]
  intro h
  obtain ⟨x, eq⟩ := Structural.updated_cause_of_passing (W := Sum.elim (Value A) R.Values)
    (e := Sum.inl (α := Option (Fin T))) Structural.inl_inj R.model.own (S.model g).own R.refines
    (model_total S g) w p h
  exact two_members many fun t ht => (iff_of_eq (congrFun eq (some t))).mp ht

theorem modified_no (R : Refinement (S.model g)) (some_ : 1 ≤ D.card)
    (p : Within g D (D.card - 1) (S.table w)) :
    ¬ R.model.IsCause .modified w (steps D) (.inl none) := by
  obtain ⟨E, sub, size, pass⟩ := p
  rw [S.pass_iff] at pass
  intro h
  refine h.2.2 (steps E) ⟨fun k ⟨t, ht, eq⟩ => ⟨t, sub ht, eq⟩, fun rev => ?_⟩ ?_
  · have : D ⊆ E := by
      intro t ht
      obtain ⟨r, hr, eq⟩ := rev ⟨t, ht, rfl⟩
      rwa [Option.some.inj (Sum.inl.inj eq)]
    have := Finset.card_le_card this
    omega
  · rw [Model.passes_iff, steps_eq]
    exact Structural.passes_persists (W := Sum.elim (Value A) R.Values)
      (e := Sum.inl (α := Option (Fin T))) Structural.inl_inj R.model.own (S.model g).own R.refines
      w none (group E) pass

theorem blamed_of_pass (R : Refinement (S.model g)) (v : Version) (p : Pass g D (S.table w)) :
    ∃ t ∈ D, ∃ C, R.model.IsCause v w C (.inl none) ∧ .inl (some t) ∈ C := by
  rw [S.pass_iff] at p
  obtain ⟨_ | t, ht, C, cause, mem⟩ := Structural.someone_blamed
    (W := Sum.elim (Value A) R.Values) (e := Sum.inl (α := Option (Fin T))) Structural.inl_inj
    R.model.own (S.model g).own R.refines (model_total S g) v.own w (fun k => k) p
  · exact ht.elim
  · exact ⟨t, ht, {k | C k}, (R.model.isCause_iff v w _ _).mpr cause, mem⟩

end Samplers

/-! ## The final verdicts and the marks -/

section Final

open Joint (Sure Fixed Pass Within)

variable {A : Type} {T : ℕ} {K : List A → PMF A} {s : Fin T → A} {g : List A → Bool}
  [Fintype A] [Inhabited A] [Nontrivial A] {D : Finset (Fin T)}

theorem finalYes_iff (recorded : ∀ t, 0 < K (before s t) (s t)) (failed : g (List.ofFn s) = false)
    (nonempty : D.Nonempty) (v : Version) :
    FinalYes K s g v D ↔ Sure (real K) s (Fixed v.own g D true) := by
  have hK := real_stochastic K
  have hs := observed recorded
  refine ⟨fun h => sure_fixed true fun S R => (h S R).mono fun w c => iff_of_true c rfl, ?_⟩
  intro h S R
  obtain ⟨one, mark⟩ := (Joint.joint_verdicts hK hs failed nonempty v.own).1.mp h
  obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp one
  exact ((sure_iff _).mp ((Joint.sure_pass hK hs failed {t}).mpr mark) S).mono
    fun w p => yes_of_pass R v p

theorem finalNo_iff (recorded : ∀ t, 0 < K (before s t) (s t)) (failed : g (List.ofFn s) = false)
    (nonempty : D.Nonempty) (v : Version) :
    FinalNo K s g v D ↔ Sure (real K) s (Fixed v.own g D false) := by
  have hK := real_stochastic K
  have hs := observed recorded
  refine ⟨fun h => sure_fixed false fun S R => (h S R).mono fun w c =>
    iff_of_false c Bool.false_ne_true, ?_⟩
  intro h S R
  obtain ⟨many, mark⟩ := (Joint.joint_verdicts hK hs failed nonempty v.own).2.mp h
  cases v with
  | original => exact Filter.Eventually.of_forall fun w => original_no R many
  | updated =>
    exact ((sure_iff _).mp ((Joint.sure_pass hK hs failed D).mpr mark) S).mono
      fun w p => updated_no R many p
  | modified =>
    exact ((sure_iff _).mp ((Joint.group_test hK hs failed D (D.card - 1)).1.mpr mark) S).mono
      fun w p => modified_no R (by omega) p

omit [Fintype A] [Inhabited A] [Nontrivial A] in
/-- The empty group is never a cause. -/
theorem finalNo_empty (v : Version) : FinalNo K s g v ∅ := by
  refine fun S R => Filter.Eventually.of_forall fun w h => ?_
  rw [Model.isCause_iff] at h
  obtain ⟨x, ⟨t, ht, _⟩, _⟩ := Structural.Version.member h.2.1 h.1
  exact absurd ht (Finset.notMem_empty t)

end Final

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
  cases nonempty_fintype A
  obtain ⟨a₀, _⟩ := exists_pair_ne A
  have : Inhabited A := ⟨a₀⟩
  have hK := real_stochastic K
  have hs := observed recorded
  have test := Joint.single_step hK hs failed t
  have same (S : Sampler K T) (w : Fin T → S.Input) :
      (S.model g).IsCause .modified w {some t} none ↔ Joint.SingleCause g t (S.table w) := by
    rw [Model.isCause_iff, Joint.SingleCause, Joint.group_singleton]
    exact cause_congr (S.solve_eq g w) _ _ _
  refine ⟨fun v => ?_, fun v h => ?_, ?_, fun unforced possible => ?_⟩
  · rw [finalYes_iff recorded failed (Finset.singleton_nonempty t), force_alternative]
    exact (Joint.joint_single hK hs failed t v.own).1
  · exact (Joint.joint_single hK hs failed t v.own).2
      ((finalNo_iff recorded failed (Finset.singleton_nonempty t) v).mp h)
  · rw [can_alternative, ← test.2, sure_iff]
    simp only [same]
  · rw [force_alternative] at unforced
    rw [can_alternative] at possible
    obtain ⟨Ω, _, μ, f, _, hf, yes, no⟩ := Joint.single_open hK hs failed t possible unforced
    refine ⟨sampler hf, ?_⟩
    simp only [same, (sampler hf).given_eq s (f := f) fun _ _ => rfl]
    exact ⟨yes, no⟩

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
  cases nonempty_fintype A
  obtain ⟨a₀, _⟩ := exists_pair_ne A
  have : Inhabited A := ⟨a₀⟩
  have hK := real_stochastic K
  have hs := observed recorded
  have mark (k : ℕ) := budget_iff (K := K) (s := s) (g := g) D T [] k (Nat.zero_add T)
  refine ⟨fun one v => ?_, fun many => ?_, fun k => ?_, fun v yes no => ?_⟩
  · have nonempty : D.Nonempty := Finset.card_pos.mp (by omega)
    rw [finalYes_iff recorded failed nonempty, mark,
      (Joint.joint_verdicts hK hs failed nonempty v.own).1]
    exact and_iff_right one
  · have nonempty : D.Nonempty := Finset.card_pos.mp (by omega)
    have test (v : Version) := Joint.joint_verdicts hK hs failed nonempty v.own
    simp only [finalYes_iff recorded failed nonempty, finalNo_iff recorded failed nonempty, mark]
    refine ⟨fun v h => ?_, ?_, ?_, ?_⟩
    · have := ((test v).1.mp h).1
      omega
    · exact (test .modified).2.trans (and_iff_right many)
    · exact (test .updated).2.trans (and_iff_right many)
    · exact (test .original).2.mpr ⟨many, trivial⟩
  · rw [mark, ← (Joint.group_test hK hs failed D k).1, sure_iff]
    refine forall_congr' fun S => Filter.eventually_congr (Filter.Eventually.of_forall fun w => ?_)
    refine exists_congr fun C => and_congr Iff.rfl (and_congr Iff.rfl ?_)
    rw [S.pass_iff, Model.passes_iff]
    have eq : (· ∈ ({i | ∃ t ∈ C, i = some t} : Set (Option (Fin T)))) = Joint.group C := by
      funext i
      cases i <;> simp [Joint.group]
    rw [eq]
    rfl
  · obtain rfl | nonempty := D.eq_empty_or_nonempty
    · exact absurd (finalNo_empty v) no
    rw [finalYes_iff recorded failed nonempty, Joint.sure_iff hK] at yes
    rw [finalNo_iff recorded failed nonempty, Joint.sure_iff hK] at no
    unfold Joint.Fixed at yes no
    push Not at yes no
    obtain ⟨u, legal, ν, W, N, ref, not⟩ := yes
    obtain ⟨u', legal', ν', W', N', ref', is⟩ := no
    obtain ⟨Ω, _, μ, f, _, hf, all⟩ := Joint.full_sampler hK T
    have mass (u : List A → A) (legal : Joint.Legal (real K) s u) :
        0 < (sampler hf).given s {w | (sampler hf).table w = u} := by
      rw [(sampler hf).given_eq s (f := f) fun _ _ => rfl]
      exact all s u legal
    refine ⟨sampler hf, ⟨(sampler hf).refinement ref', ?_⟩, (sampler hf).refinement ref, ?_⟩
    · refine (mass u' legal').trans_le (measure_mono fun w hw => ?_)
      refine (Sampler.refinement_steps _ ref' v w D).mpr ?_
      rw [show Sampler.table _ w = u' from hw]
      simpa using is
    · refine (mass u legal).trans_le (measure_mono fun w hw => ?_)
      refine mt (Sampler.refinement_steps _ ref v w D).mp ?_
      rw [show Sampler.table _ w = u from hw]
      simpa using not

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
  cases nonempty_fintype A
  obtain ⟨a₀, _⟩ := exists_pair_ne A
  have : Inhabited A := ⟨a₀⟩
  have hK := real_stochastic K
  have hs := observed recorded
  rw [budget_iff D T [] D.card (Nat.zero_add T)]
  constructor
  · intro h
    by_contra open_
    obtain ⟨ν, W, N, ref, Ω, _, μ, f, _, hf, pos⟩ :=
      (Joint.certain_group hK hs failed D version.own).2.mpr open_
    have never := h (sampler hf) ((sampler hf).refinement ref)
    rw [(sampler hf).given_eq s (f := f) fun _ _ => rfl, ae_iff] at never
    refine pos.ne' (measure_mono_null (fun w hw => ?_) never)
    rintro ⟨t, ht, C, cause, mem⟩
    have cause := (Sampler.refinement_isCause _ ref version w C _).mp cause
    exact Finset.mem_compl.mp (((hw version.own).1 t).mp ⟨(· ∈ C), cause, mem⟩) ht
  · intro h S R
    exact ((sure_iff _).mp ((Joint.sure_pass hK hs failed D).mpr h) S).mono
      fun w p => blamed_of_pass R version p

end WhichStep.Main
