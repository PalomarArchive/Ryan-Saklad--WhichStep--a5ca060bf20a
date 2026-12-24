module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import WhichStep.Structural.OneBit
public import WhichStep.Joint.Certainty
public import WhichStep.Joint.Joint
public import WhichStep.Joint.Open

/-! # Final verdicts, finite witnesses and a countable separation

The six main statements share their definitions with `Challenge.lean`. The proofs connect
these definitions with those of the project. The main difference is the
context of a model. In this file it holds the random inputs of all steps. In the project it is the
table of the answers that the sampler would give after every history.
-/

@[expose] public section

namespace WhichStep.Main

open MeasureTheory Classical

/-! ## Structural models and their refinements -/

section Causes

variable {U ι : Type} {V : ι → Type}

/-- Each variable has a natural-number rank and reads the context and variables of lower rank. -/
structure Model (U ι : Type) (V : ι → Type) where
  rank : ι → ℕ
  eqn : U → (i : ι) → ((j : ι) → rank j < rank i → V j) → V i

/-- An intervention sets each variable with a nonempty entry. Its support can be infinite. -/
def Model.solve (M : Model U ι V) (u : U) (d : (j : ι) → Option (V j)) (i : ι) : V i :=
  (d i).getD (M.eqn u i fun j _ => M.solve u d j)
termination_by M.rank i

/-- Values with all variables free. -/
def Model.actual (M : Model U ι V) (u : U) (i : ι) : V i :=
  M.solve u (fun _ => none) i

/-- A refinement may add infinitely many variables. Every old intervention agrees with new variables free. -/
structure Refinement (M : Model U ι V) where
  New : Type
  Values : New → Type
  model : Model U (ι ⊕ New) (Sum.elim V Values)
  same : ∀ (u : U) (d : (i : ι) → Option (V i)) (i : ι),
    model.solve u (fun | .inl j => d j | .inr _ => none) (.inl i) = M.solve u d i

/-! ## Infinitary extensions of the three Halpern–Pearl tests -/

/-- Original (2001), updated (2005) and modified (2015) variants. -/
inductive Version
  | original
  | updated
  | modified

/-- Restore C and additional holds Z to actuality. Retain the part P of contingency c. -/
noncomputable def Model.restore (M : Model U ι V) (u : U) (C : Set ι) (c : (i : ι) → Option (V i))
    (P Z : Set ι) : (i : ι) → Option (V i) :=
  fun i =>
    if i ∈ C then some (M.actual u i)
    else if c i = none then (if i ∈ Z then some (M.actual u i) else none)
    else (if i ∈ P then c i else none)

/-- The modified test allows arbitrary changes inside C and only actual holds outside.
Original and updated require a contingency disjoint from C and the outcome. Restoration must
work for all further holds Z and, for updated, every part P of the contingency.
The sets C, Z, P and supports of d and c can all be infinite. -/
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

/-- A cause excludes the outcome and is inclusion-minimal for the same test. -/
def Model.IsCause (M : Model U ι V) (version : Version) (u : U) (C : Set ι) (y : ι) : Prop :=
  y ∉ C ∧ M.Passes version u C y ∧ ∀ D ⊂ C, ¬ M.Passes version u D y

/-- The intervention sets only finitely many variables, including holds at actual values. -/
def FiniteAct (d : (i : ι) → Option (V i)) : Prop := {i | d i ≠ none}.Finite

/-- The finite test requires a finite group and a finite intervention. Restoration may hold
any finite set of additional variables. Only the intersection of P with the support of c matters. -/
def Model.FinitePasses (M : Model U ι V) (version : Version) (u : U) (C : Set ι) (y : ι) : Prop :=
  C.Finite ∧ match version with
  | .modified => ∃ d : (i : ι) → Option (V i), FiniteAct d ∧
      (∀ i ∉ C, d i = none ∨ d i = some (M.actual u i)) ∧ M.solve u d y ≠ M.actual u y
  | .original => ∃ c : (i : ι) → Option (V i), FiniteAct c ∧
      (∀ i, i ∈ C ∨ i = y → c i = none) ∧
      (∃ v : (i : ι) → V i,
        M.solve u (fun i => if i ∈ C then some (v i) else c i) y ≠ M.actual u y) ∧
      ∀ Z : Set ι, Z.Finite → M.solve u (M.restore u C c Set.univ Z) y = M.actual u y
  | .updated => ∃ c : (i : ι) → Option (V i), FiniteAct c ∧
      (∀ i, i ∈ C ∨ i = y → c i = none) ∧
      (∃ v : (i : ι) → V i,
        M.solve u (fun i => if i ∈ C then some (v i) else c i) y ≠ M.actual u y) ∧
      ∀ P (Z : Set ι), Z.Finite → M.solve u (M.restore u C c P Z) y = M.actual u y

/-- Both passage and minimality now use the finite test. -/
def Model.FiniteCause (M : Model U ι V) (version : Version) (u : U) (C : Set ι) (y : ι) : Prop :=
  y ∉ C ∧ M.FinitePasses version u C y ∧ ∀ D ⊂ C, ¬ M.FinitePasses version u D y

end Causes

/-! ## Runs of an agent -/

variable {A : Type} {T : ℕ} {K : List A → PMF A}

/-- The history before step t. -/
def before (s : Fin T → A) (t : Fin T) : List A :=
  (List.ofFn s).take t

/-- The sampler realizes K at every history shorter than T. -/
structure Sampler (K : List A → PMF A) (T : ℕ) where
  Input : Type
  [space : MeasurableSpace Input]
  law : Measure Input
  [prob : IsProbabilityMeasure law]
  answer : List A → Input → A
  compatible : ∀ h : List A, h.length < T → ∀ b,
    MeasurableSet {z | answer h z = b} ∧ law {z | answer h z = b} = K h b

attribute [instance] Sampler.space Sampler.prob

/-- Independent inputs conditioned on the recorded answers at their recorded histories. -/
noncomputable def Sampler.given (S : Sampler K T) (s : Fin T → A) : Measure (Fin T → S.Input) :=
  ProbabilityTheory.cond (Measure.pi fun _ => S.law) {w | ∀ t, S.answer (before s t) (w t) = s t}

/-- Variable none is the Boolean success bit. Variable some t is the answer at step t. -/
def Value (A : Type) {T : ℕ} : Option (Fin T) → Type
  | none => Bool
  | some _ => A

/-- The sampler reads prior answers. The grader reads the entire run. -/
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

/-- Universal group causation, almost surely conditional on the run. -/
def FinalYes (version : Version) (D : Finset (Fin T)) : Prop :=
  ∀ (S : Sampler K T) (R : Refinement (S.model g)),
    ∀ᵐ w ∂S.given s, R.model.IsCause version w (steps D) (.inl none)

/-- Universal absence of group causation under the same quantifiers. -/
def FinalNo (version : Version) (D : Finset (Fin T)) : Prop :=
  ∀ (S : Sampler K T) (R : Refinement (S.model g)),
    ∀ᵐ w ∂S.given s, ¬ R.model.IsCause version w (steps D) (.inl none)

/-- A supported answer agreeing with the run at recorded histories. -/
def Natural (h : List A) (b : A) : Prop :=
  0 < K h b ∧ ∀ t, h = before s t → b = s t

/-- Force uses a recorded answer or all natural answers. At a leaf the grader decides. -/
def Force (h : List A) : Prop :=
  if more : h.length < T then
    Force (h ++ [s ⟨h.length, more⟩]) ∨ ∀ b, Natural K s h b → Force (h ++ [b])
  else g h = true
termination_by T - h.length
decreasing_by all_goals simp only [List.length_append, List.length_singleton]; omega

/-- Can uses some natural answer in place of all. -/
def Can (h : List A) : Prop :=
  if more : h.length < T then
    Can (h ++ [s ⟨h.length, more⟩]) ∨ ∃ b, Natural K s h b ∧ Can (h ++ [b])
  else g h = true
termination_by T - h.length
decreasing_by all_goals simp only [List.length_append, List.length_singleton]; omega

/-- F_D(h,k) adds at most k chosen edits in D to the branches of Force. -/
def Budget (D : Finset (Fin T)) (h : List A) (k : ℕ) : Prop :=
  if more : h.length < T then
    Budget D (h ++ [s ⟨h.length, more⟩]) k ∨
    (⟨h.length, more⟩ ∈ D ∧ 0 < k ∧ ∃ b, Budget D (h ++ [b]) (k - 1)) ∨
    ∀ b, Natural K s h b → Budget D (h ++ [b]) k
  else g h = true
termination_by T - h.length
decreasing_by all_goals simp only [List.length_append, List.length_singleton]; omega

/-- Either restrict the number of added variables or allow arbitrary refinements. -/
inductive RefinementScope
  | finite | arbitrary

/-- The finite scope limits the number of new variables. Value types remain unrestricted. -/
def RefinementScope.Admits (q : RefinementScope) (X : Type) : Prop := q = .arbitrary ∨ Finite X

/-- Final yes (b = true) or final no (b = false) using finite interventions and causes. -/
def FiniteVerdict (q : RefinementScope) (v : Version) (D : Finset (Fin T)) (b : Bool) : Prop :=
  ∀ (S : Sampler K T) (R : Refinement (S.model g)), q.Admits R.New →
    ∀ᵐ w ∂S.given s, R.model.FiniteCause v w (steps D) (.inl none) ↔ b = true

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

/-! ## Finite interventions and minimality -/

section
variable {U ι : Type} {V : ι → Type}

theorem Model.finitePasses_iff [Finite ι] (M : Model U ι V) (v : Version) (u : U) (C : Set ι) (y : ι) :
    M.FinitePasses v u C y ↔ M.Passes v u C y := by
  cases v <;> simp [FinitePasses, Passes, FiniteAct, Set.toFinite]

theorem Model.finiteCause_iff [Finite ι] (M : Model U ι V) (v : Version) (u : U) (C : Set ι) (y : ι) :
    M.FiniteCause v u C y ↔ M.IsCause v u C y := by
  simp only [FiniteCause, IsCause, finitePasses_iff]

end

section
variable {U ι : Type} {V : ι → Type} {c : (i : ι) → Option (V i)}

/-- Setting a finite group under a finite contingency intervenes on only finitely many variables. -/
theorem FiniteAct.set_group (hc : FiniteAct c) {C : Set ι} (hC : C.Finite)
    (v : (i : ι) → V i) : FiniteAct (fun i => if i ∈ C then some (v i) else c i) := by
  refine (hC.union hc).subset ?_
  intro i hi
  by_cases h : i ∈ C
  · exact Or.inl h
  · exact Or.inr fun e => hi ((ite_eq_right h).trans e)

/-- The selector matters only on the support of the contingency. One finite selector
works for every set of additional holds, even if the model has infinitely many variables. -/
theorem Model.finite_selector (M : Model U ι V) (u : U) (C : Set ι)
    (hc : FiniteAct c) (P : Set ι) :
    ∃ Q : Set ι, Q = P ∩ {i | c i ≠ none} ∧ Q.Finite ∧
      ∀ Z, M.restore u C c P Z = M.restore u C c Q Z := by
  refine ⟨_, rfl, hc.subset Set.inter_subset_right, ?_⟩
  intro Z
  funext i
  by_cases h : c i = none <;> simp [Model.restore, h]

end

section
variable {U ι : Type} {V : ι → Type}

/-- The empty group cannot change the outcome under any finite test. -/
theorem Model.finite_empty (M : Model U ι V) (v : Version) (u : U) (y : ι) :
    ¬ M.FinitePasses v u ∅ y := by
  have restore (c : (i : ι) → Option (V i)) :
      M.restore u ∅ c Set.univ ∅ = c := by
    funext i
    by_cases h : c i = none <;> simp [Model.restore, h]
  cases v with
  | modified =>
    rintro ⟨_, d, _, b, h⟩
    have p : M.Passes .modified u ∅ y := ⟨d, b, h⟩
    obtain ⟨i, hi, _⟩ := Structural.Version.member
      ((M.passes_iff .modified u ∅ y).mp p) (Set.notMem_empty y)
    exact hi
  | original =>
    rintro ⟨_, c, _, _, ⟨a, h⟩, safe⟩
    exact h (by simpa [restore] using safe ∅ Set.finite_empty)
  | updated =>
    rintro ⟨_, c, _, _, ⟨a, h⟩, safe⟩
    exact h (by simpa [restore] using safe Set.univ ∅ Set.finite_empty)

/-- Restoring a finite group and a finite set of holds with a finite contingency is finite. -/
theorem Model.finite_restore (M : Model U ι V) (u : U) {C : Set ι}
    {c : (i : ι) → Option (V i)} (P : Set ι) {Z : Set ι}
    (hC : C.Finite) (hc : FiniteAct c) (hZ : Z.Finite) :
    FiniteAct (M.restore u C c P Z) := by
  refine ((hC.union hc).union hZ).subset ?_
  intro i hi
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
  exact hi (by simp [Model.restore, h.1.1, h.1.2, h.2])

variable {M : Model U ι V} {u : U} {C : Set ι} {y : ι}

/-- Finite-support form of Halpern (2015), Theorem 2.3. If the modified test makes the
group a cause, any one of its members is an updated singleton cause. -/
theorem Model.finite_updated_member (h : M.FiniteCause .modified u C y)
    {x : ι} (hx : x ∈ C) : M.FiniteCause .updated u {x} y := by
  obtain ⟨hy, ⟨hC, d, hd, b, change⟩, least⟩ := h
  have yx : y ≠ x := fun e => hy (e.symm ▸ hx)
  have dy : d y = none := (b y hy).resolve_right fun h => change (by rw [Model.solve, h]; rfl)
  let c : (i : ι) → Option (V i) := fun i => if i = x then none else d i
  have hc : FiniteAct c := hd.subset fun i hi h => hi (by simp [c, h])
  refine ⟨yx, ⟨Set.finite_singleton x, c, hc, ?_, ⟨M.solve u d, ?_⟩, ?_⟩, ?_⟩
  · rintro i (e | rfl)
    · exact ite_eq_left (show i = x from e)
    · simp [c, dy]
  · apply ne_of_eq_of_ne _ change
    rw [← M.own_solve, ← M.own_solve u d]
    apply M.own.hold u d _ (fun _ => True) (fun _ _ _ _ => trivial) _ y trivial
    intro i _
    by_cases hi : i = x
    · right
      simp [hi, M.own_solve]
    · left
      simp [c, hi]
  · intro P Z hZ
    by_contra bad
    have sub : C \ {x} ⊂ C := ⟨Set.sdiff_subset, fun h => (h hx).2 rfl⟩
    refine least _ sub ⟨hC.subset sub.1, _, M.finite_restore u P (Set.finite_singleton x) hc hZ,
      ?_, bad⟩
    intro i hi
    by_cases ix : i = x
    · right
      simp [Model.restore, ix]
    have out : i ∉ C := fun h => hi ⟨h, ix⟩
    rcases b i out with free | held
    · by_cases hz : i ∈ Z <;> simp [Model.restore, c, ix, free, hz]
    · by_cases hp : i ∈ P <;> simp [Model.restore, c, ix, held, hp]
  · intro D sub
    rw [Set.eq_empty_of_ssubset_singleton sub]
    exact M.finite_empty _ _ _

/-- A group that passes the finite modified test and excludes the outcome contains a cause
for each finite test. It contains an original and an updated singleton cause even if the
ambient model has infinitely many variables. -/
theorem Model.finite_blamed (hy : y ∉ C) (p : M.FinitePasses .modified u C y) (v : Version) :
    ∃ D ⊆ C, D.Nonempty ∧ M.FiniteCause v u D y ∧ (v ≠ .modified → ∃ i, D = {i}) := by
  let candidates : Set (Set ι) := {D | D ⊆ C ∧ M.FinitePasses .modified u D y}
  have fin : candidates.Finite := p.1.powerset.subset fun D h => h.1
  obtain ⟨D, ⟨sub, pass⟩, least⟩ := fin.exists_minimal ⟨C, Set.Subset.rfl, p⟩
  have cause : M.FiniteCause .modified u D y :=
    ⟨fun h => hy (sub h), pass, fun E ss pe => ss.2 (least ⟨ss.1.trans sub, pe⟩ ss.1)⟩
  have ne : D.Nonempty := Set.nonempty_iff_ne_empty.mpr fun e =>
    M.finite_empty .modified u y (e ▸ pass)
  obtain ⟨x, hx⟩ := ne
  have one := Model.finite_updated_member cause hx
  cases v with
  | modified => exact ⟨D, sub, ⟨x, hx⟩, cause, fun no => (no rfl).elim⟩
  | updated => exact ⟨{x}, Set.singleton_subset_iff.mpr (sub hx), Set.singleton_nonempty _,
      one, fun _ => ⟨x, rfl⟩⟩
  | original =>
    obtain ⟨out, ⟨single, c, hc, valid, changed, safe⟩, _⟩ := one
    refine ⟨{x}, Set.singleton_subset_iff.mpr (sub hx), Set.singleton_nonempty _,
      ⟨out, ⟨single, c, hc, valid, changed, safe Set.univ⟩, ?_⟩, fun _ => ⟨x, rfl⟩⟩
    intro E ss
    rw [Set.eq_empty_of_ssubset_singleton ss]
    exact M.finite_empty _ _ _

end

section
variable {U ι : Type} {V : ι → Type} {M : Model U ι V} {u : U} {C : Set ι} {y : ι}

/-- In the original test with finite interventions, any member of a passing group
passes alone or can be removed. This is the Eiter–Lukasiewicz argument. In the
second case the additional holds come from a failed finite restoration. -/
theorem Model.finite_original_split (hy : y ∉ C) (h : M.FinitePasses .original u C y)
    {x : ι} (hx : x ∈ C) :
    M.FinitePasses .original u {x} y ∨ M.FinitePasses .original u (C \ {x}) y := by
  obtain ⟨fc, w, fw, out, ⟨v, changed⟩, safe⟩ := h
  have yx : y ≠ x := fun eq => hy (eq.symm ▸ hx)
  have wy : w y = none := out y (.inr rfl)
  let assign (D : Set ι) (a : (i : ι) → Option (V i)) :=
    fun i => if i ∈ D then some (v i) else a i
  let w₁ := fun i => if i = x then none else if i ∈ C then some (v i) else w i
  by_cases ok : ∀ Z : Set ι, Z.Finite → M.solve u (M.restore u {x} w₁ Set.univ Z) y = M.actual u y
  · left
    refine ⟨Set.finite_singleton x, w₁, ?_, ?_, ⟨v, ?_⟩, ok⟩
    · refine (fc.union fw).subset ?_
      intro i hi
      by_cases mem : i ∈ C
      · exact .inl mem
      · exact .inr fun eq => hi (by simp [w₁, mem, eq])
    · rintro i (hi | rfl)
      · simp [w₁, Set.mem_singleton_iff.mp hi]
      · simp [w₁, yx, hy, wy]
    · have eq : assign {x} w₁ = assign C w := by
        funext i
        by_cases ix : i = x
        · subst i
          simp [assign, hx]
        · simp [assign, w₁, ix]
      exact fun h => changed ((congrArg (fun a => M.solve u a y) eq).symm.trans h)
  · right
    push Not at ok
    obtain ⟨Z, fz, bad⟩ := ok
    let d := M.restore u {x} w₁ Set.univ Z
    have dy : d y = none := by
      by_cases hz : y ∈ Z
      · have he : d y = some (M.actual u y) := by simp [d, Model.restore, w₁, yx, hy, wy, hz]
        exfalso
        apply bad
        change M.solve u d y = _
        rw [Model.solve, he]
        rfl
      · simp [d, Model.restore, w₁, yx, hy, wy, hz]
    let w₂ := fun i => if i ∈ C \ {x} then none else d i
    refine ⟨fc.subset Set.sdiff_subset, w₂, ?_, ?_, ⟨v, ?_⟩, ?_⟩
    · refine ((fc.union fw).union fz).subset ?_
      intro i hi
      by_cases mem : i ∈ C
      · exact .inl (.inl mem)
      by_cases nz : i ∈ Z
      · exact .inr nz
      have ix : i ≠ x := fun eq => mem (eq.symm ▸ hx)
      exact .inl (.inr fun eq => hi (by simp [w₂, d, Model.restore, w₁, mem, nz, ix, eq]))
    · rintro i (hi | rfl)
      · exact ite_eq_left hi
      · simp [w₂, hy, dy]
    · have eq : assign (C \ {x}) w₂ = d := by
        funext i
        by_cases mem : i ∈ C \ {x}
        · have ix : i ≠ x := mem.2
          simp [assign, d, Model.restore, w₁, mem.1, ix]
        · simp only [assign, w₂, ite_eq_right mem]
      exact fun h => bad ((congrArg (fun a => M.solve u a y) eq).symm.trans h)
    · intro Z' fz'
      have eq : M.restore u (C \ {x}) w₂ Set.univ Z' = M.restore u C w Set.univ (Z ∪ Z') := by
        funext i
        by_cases ix : i = x
        · subst i
          simp [Model.restore, w₂, d, hx]
        by_cases mem : i ∈ C
        · simp [Model.restore, mem, ix]
        cases hi : w i <;> by_cases hz : i ∈ Z <;> simp [Model.restore, w₂, d, w₁, mem, ix, hi, hz]
      rw [eq]
      exact safe _ (fz.union fz')

/-- Every cause for the original test with finite contingencies is a singleton,
even when the model has infinitely many variables. -/
theorem Model.finite_original_single (h : M.FiniteCause .original u C y) : ∃ x, C = {x} := by
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr (show C ≠ ∅ from
    fun e => M.finite_empty .original u y (e ▸ h.2.1))
  rcases Model.finite_original_split h.1 h.2.1 hx with one | rest
  · have sub := Set.singleton_subset_iff.mpr hx
    refine ⟨x, Set.Subset.antisymm ?_ sub⟩
    by_contra no
    exact h.2.2 _ ⟨sub, no⟩ one
  · exact False.elim (h.2.2 _ ⟨Set.sdiff_subset, fun rev => (rev hx).2 rfl⟩ rest)

end

/-! ## Finite refinements for pointwise counterexamples -/

/-- The note construction uses two additional variables per old variable. -/
theorem finite_extra {ι : Type} [Finite ι] : Finite (Structural.Extra ι) := by
  apply Finite.of_surjective
    (Sum.elim (Structural.Extra.proposal (ι := ι)) Structural.Extra.record)
  rintro (i | i)
  · exact ⟨.inl i, rfl⟩
  · exact ⟨.inr i, rfl⟩

/-- If a group fails the modified pass test, a refinement adding finitely many
variables avoids blaming every member of the group at that table. -/
theorem finite_list_witness {A : Type} [Nontrivial A] {T : ℕ} (g : List A → Bool)
    (D : Finset (Fin T)) (u : List A → A) (v : Version) (np : ¬ Joint.Pass g D u) :
    ∃ (ν : Type) (_ : Finite ν) (W : ν → Type)
      (N : Structural.Model (List A → A) (Option (Fin T) ⊕ ν) (Sum.elim (Joint.Value A) W)),
      Structural.Refines (Sum.inl (α := Option (Fin T))) N (Joint.model T g) ∧
      ∀ i ∈ D, ¬ v.own.Blames N u (.inl (some i)) (.inl none) := by
  classical
  let requested (w : List A → A) : Option (Fin T) → Prop
    | none => False
    | some i => ¬ Joint.Pass g D w → i ∉ D
  have earlier (w) (i) (hi : requested w i) :
      (Joint.model T g).rank i < (Joint.model T g).rank none := by
    cases i with
    | none => exact False.elim hi
    | some i => exact i.isLt
  have meets (w) (G : Option (Fin T) → Prop)
      (b : ∀ i, G i → (Joint.model T g).rank i < (Joint.model T g).rank none)
      (p : Structural.Passes (Joint.model T g) w
        (Structural.Keeps (Joint.model T g) w none) G) :
      ∃ i, G i ∧ requested w i := by
    by_contra miss
    have no : ¬ G none := fun h => Nat.lt_irrefl _ (b none h)
    obtain ⟨i, hi, _⟩ := Structural.Version.member (v := .modified) p no
    cases i with
    | none => exact no hi
    | some i =>
      apply miss
      refine ⟨some i, hi, fun fail => False.elim (fail ?_)⟩
      apply Structural.passes_mono _ w _ _ p
      rintro (_ | j) hj
      · exact no hj
      · by_contra h
        exact miss ⟨some j, hj, fun _ => h⟩
  obtain ⟨N, ref, h⟩ := Structural.one_range_for (Joint.model T g) none requested earlier
    (fun _ i _ => ⟨Joint.step_alternatives i _, Joint.step_alternatives none _⟩) meets
  refine ⟨_, finite_extra, _, N, ref, ?_⟩
  exact fun i hi blame => ((h v.own u).1 (some i)).mp blame np hi

section

open Structural (Later Passes Keeps old passes_mono)

/-- One added bit per noninitial variable suffices for a modified cause when no proper
subset of the proposed group passes. Enlarge the passing family at the outcome by just
the supersets of the group. -/
theorem modified_finite_witness {A : Type} [Nontrivial A] {T : ℕ} (g : List A → Bool)
    {D : Finset (Fin T)} (many : 1 < D.card) (u : List A → A)
    (no : ¬ Joint.Within g D (D.card - 1) u) :
    ∃ (ν : Type) (_ : Finite ν) (W : ν → Type)
      (N : Structural.Model (List A → A) (Option (Fin T) ⊕ ν) (Sum.elim (Joint.Value A) W)),
      Structural.Refines (Sum.inl (α := Option (Fin T))) N (Joint.model T g) ∧
        Structural.Version.modified.Cause N u (old (Joint.group D)) (.inl none) := by
  classical
  let M := Joint.model T g
  let F := fun w y (C : Option (Fin T) → Prop) =>
    Passes M w (Keeps M w y) (fun i => C i ∧ M.rank i < M.rank y) ∨
    (y = none ∧ ∀ t ∈ D, C (some t))
  have ch : Structural.Choice M F := by
    constructor
    · rintro w y C hy ⟨d, b, p⟩
      exact .inl (passes_mono M w _ (fun _ h => ⟨h.1, h.2.2⟩)
        (Structural.passes_before M w y hy b p))
    · rintro w y C E sub (p | ⟨rfl, h⟩)
      · exact .inl (passes_mono M w _ (fun i hi => ⟨sub i hi.1, hi.2⟩) p)
      · exact .inr ⟨rfl, fun t ht => sub _ (h t ht)⟩
    · rintro w y C (p | ⟨rfl, h⟩)
      · exact .inl (passes_mono M w _ (fun _ hi => ⟨hi, hi.2⟩) p)
      · exact .inr ⟨rfl, fun t ht => ⟨h t ht, t.isLt⟩⟩
    · rintro w y (p | ⟨_, h⟩)
      · exact Structural.passes_empty M w (Keeps M w y) rfl
          (passes_mono M w _ (fun _ hi => hi.1) p)
      · obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
        exact h i hi
  obtain ⟨N, ref, _, exactF, _⟩ :=
    Structural.one_bit_enough _ _ _ M Joint.step_alternatives F ch
  have hy : ¬ old (ν := Later M) (Joint.group D) (.inl none) := by
    rintro ⟨i, hi, eq⟩
    cases Sum.inl.inj eq
    exact hi
  refine ⟨Later M, inferInstance, fun _ => Bool, N, ref, hy,
    (exactF u none _ hy).mpr (.inr ⟨rfl, fun t ht => ⟨some t, ht, rfl⟩⟩), ?_⟩
  intro G sub p
  have all : ∀ t ∈ D, G (.inl (some t)) := by
    rcases (exactF u none G (fun h => hy (sub _ h))).mp p with p | ⟨_, h⟩
    · let E := D.filter (fun i => G (.inl (some i)))
      have inside : E ⊆ D := Finset.filter_subset _ _
      have pass : Joint.Pass g E u := by
        refine passes_mono M u _ ?_ p
        rintro (_ | i) hi
        · exact False.elim (hy (sub _ hi.1))
        · obtain ⟨j, hj, eq⟩ := sub _ hi.1
          cases Sum.inl.inj eq
          exact Finset.mem_filter.mpr ⟨hj, hi.1⟩
      have rev : D ⊆ E := by
        by_contra small
        have lt := Finset.card_lt_card (show E ⊂ D from ⟨inside, small⟩)
        exact no ⟨E, inside, by omega, pass⟩
      exact fun _ ht => (Finset.mem_filter.mp (rev ht)).2
    · exact h
  rintro _ ⟨(_ | t), ht, rfl⟩
  · exact False.elim ht
  · exact all t ht

end

/-- With finitely many old variables there are finitely many notes and
finitely many switches, even with a switch for every possible group and target. -/
theorem finite_added {ι : Type} [Finite ι] : Finite (Structural.Added ι) := by
  let : Finite (Structural.Extra ι) := finite_extra
  let f : Structural.Extra ι ⊕ ((ι → Prop) × ι) → Structural.Added ι :=
    Sum.elim Structural.Added.note (fun p => .switch p.1 p.2)
  apply Finite.of_surjective f
  rintro (n | ⟨C, i⟩)
  · exact ⟨.inl n, rfl⟩
  · exact ⟨.inr (C, i), rfl⟩

/-- At any fixed table, if a verdict fails in some refinement, it already
fails in one adding finitely many variables. The witnessing refinement can
depend on the table, group, version and verdict. -/
theorem finite_witness {A : Type} [Nontrivial A] {T : ℕ}
    (g : List A → Bool) (D : Finset (Fin T)) (u : List A → A) (v : Version)
    (b : Bool) (h : ¬ Joint.Fixed v.own g D b u) :
    ∃ (ν : Type) (_ : Finite ν) (W : ν → Type)
      (N : Structural.Model (List A → A) (Option (Fin T) ⊕ ν) (Sum.elim (Joint.Value A) W)),
      Structural.Refines (Sum.inl (α := Option (Fin T))) N (Joint.model T g) ∧
      ¬ (v.own.Cause N u (Structural.old (Joint.group D)) (.inl none) ↔ b = true) := by
  cases b with
  | true =>
    -- One new variable already detects failure of universal causation.
    by_contra no
    apply h
    intro ν W N ref
    refine iff_of_true ?_ rfl
    refine (Structural.what_survives v.own (Joint.model T g) u (Joint.group D) none).mpr
      (Structural.survives_one v.own _ _ _ _ ?_) ν W N ref
    intro X N' ref'
    by_contra missed
    exact no ⟨Unit, inferInstance, fun _ => X, N', ref', fun e => missed (e.mpr rfl)⟩
  | false =>
    obtain rfl | nonempty := D.eq_empty_or_nonempty
    · apply False.elim
      apply h
      intro ν W N ref
      refine iff_of_false (fun p => ?_) Bool.false_ne_true
      obtain ⟨_, ⟨_ | i, hi, _⟩, _⟩ := Structural.Version.member p.2.1 p.1
      · exact hi
      · exact Finset.notMem_empty i hi
    by_cases many : 1 < D.card
    · cases v with
      | original => exact (h (Joint.original_no g many u)).elim
      | modified =>
        obtain ⟨ν, fin, W, N, ref, cause⟩ :=
          modified_finite_witness g many u (mt (Joint.modified_no g many u).mpr h)
        exact ⟨ν, fin, W, N, ref, fun e => Bool.false_ne_true (e.mp cause)⟩
      | updated =>
        have before : ∀ j, Joint.group D j →
            (Joint.model T g).rank j < (Joint.model T g).rank none := by
          rintro (_ | i) hi
          · exact False.elim hi
          · exact i.isLt
        obtain ⟨i, j, hi, hj, ne⟩ := Finset.one_lt_card_iff.mp many
        obtain ⟨N, ref, eq⟩ := Structural.updated_group (Joint.model T g)
          (Joint.model_total g) Joint.step_alternatives before
          ⟨some i, some j, hi, hj, fun e => ne (Option.some.inj e)⟩
        have cause := (eq u).mpr (mt (Joint.updated_no g many u).mpr h)
        exact ⟨_, finite_added, _, N, ref, fun e => Bool.false_ne_true (e.mp cause)⟩
    · have pos := Finset.card_pos.mpr nonempty
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (show D.card = 1 by omega)
      obtain ⟨N, ref, all⟩ := Structural.one_variable_blames (Joint.model T g)
        (x := some i) (y := none) i.isLt (Joint.step_alternatives _) (Joint.step_alternatives _)
      refine ⟨Unit, inferInstance, _, N, ref, fun e => Bool.false_ne_true (e.mp ?_)⟩
      rw [Structural.old_single.mpr (Joint.group_singleton i)]
      exact all v.own u

/-! ## Transport of finite interventions and obstructions -/

section
variable {A : Type} {T : ℕ} {K : List A → PMF A} {g : List A → Bool}
  {S : Sampler K T} {D : Finset (Fin T)} {w : Fin T → S.Input}

theorem steps_finite {ν : Type} (C : Finset (Fin T)) :
    (steps (New := ν) C).Finite := by
  refine ((C.finite_toSet).image (fun i => Sum.inl (β := ν) (some i))).subset ?_
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨i, hi, rfl⟩

theorem outcome_not_step {ν : Type} (C : Finset (Fin T)) :
    Sum.inl (β := ν) none ∉ steps C := by
  rintro ⟨_, _, h⟩
  cases h

theorem not_single_steps {ν : Type} (many : 2 ≤ D.card)
    {x : Option (Fin T) ⊕ ν} (one : steps D = {x}) : False := by
  obtain ⟨i, j, hi, hj, ne⟩ := Finset.one_lt_card_iff.mp many
  have h (t) (ht : t ∈ D) : Sum.inl (some t) = x :=
    Set.mem_singleton_iff.mp (one ▸ (show .inl (some t) ∈ steps (New := ν) D from ⟨t, ht, rfl⟩))
  exact ne (Option.some.inj (Sum.inl.inj ((h i hi).trans (h j hj).symm)))

variable [Inhabited A]

/-- A witness in the run lifts by leaving every new variable free. The lifted support
is contained in the finite image of the old variables even if infinitely many were added. -/
theorem finite_pass_lift (R : Refinement (S.model g)) (p : Joint.Pass g D (S.table w)) :
    R.model.FinitePasses .modified w (steps D) (.inl none) := by
  let C : Set (Option (Fin T)) := {i | ∃ t ∈ D, i = some t}
  have eq : (· ∈ C) = Joint.group D := by
    funext i
    cases i <;> simp [C, Joint.group]
  have pass : (S.model g).Passes .modified w C none := by
    rw [Model.passes_iff, eq]
    exact (S.pass_iff g w D).mp p
  obtain ⟨d, outside, change⟩ := pass
  let e : (i : Option (Fin T) ⊕ R.New) → Option (Sum.elim (Value A) R.Values i)
    | .inl i => d i
    | .inr _ => none
  have same (i : Option (Fin T)) :
      R.model.actual w (.inl i) = (S.model g).actual w i :=
    R.solve w (fun _ => none) (fun _ => none) (fun _ => rfl) (fun _ => rfl) i
  refine ⟨steps_finite D, e, ?_, ?_, ?_⟩
  · apply (Set.finite_range (Sum.inl (α := Option (Fin T)) (β := R.New))).subset
    rintro (i | n) hi
    · exact ⟨i, rfl⟩
    · exact (hi rfl).elim
  · rintro (i | n) h
    · have no : i ∉ C := by
        rintro ⟨t, ht, rfl⟩
        exact h ⟨t, ht, rfl⟩
      rw [same]
      exact outside i no
    · exact .inl rfl
  · rw [R.solve w d e (fun _ => rfl) (fun _ => rfl), same]
    exact change

theorem finite_yes_of_pass (R : Refinement (S.model g)) (v : Version) {t : Fin T}
    (p : Joint.Pass g {t} (S.table w)) :
    R.model.FiniteCause v w (steps {t}) (.inl none) := by
  obtain ⟨C, sub, ⟨x, hx⟩, cause, _⟩ := Model.finite_blamed (outcome_not_step _)
    (finite_pass_lift R p) v
  have eq : C = steps {t} := by
    apply Set.Subset.antisymm sub
    obtain ⟨i, hi, rfl⟩ := sub hx
    obtain rfl := Finset.mem_singleton.mp hi
    rintro _ ⟨j, hj, rfl⟩
    rwa [Finset.mem_singleton.mp hj]
  rwa [eq] at cause

theorem finite_updated_no (R : Refinement (S.model g)) (many : 2 ≤ D.card)
    (p : Joint.Pass g D (S.table w)) :
    ¬ R.model.FiniteCause .updated w (steps D) (.inl none) := by
  intro h
  obtain ⟨C, sub, _, cause, single⟩ := Model.finite_blamed (outcome_not_step _)
    (finite_pass_lift R p) .updated
  obtain ⟨i, rfl⟩ := single (by intro e; cases e)
  exact h.2.2 _ ⟨sub, fun rev => not_single_steps many (Set.Subset.antisymm rev sub)⟩ cause.2.1

theorem finite_modified_no (R : Refinement (S.model g)) (some_ : 1 ≤ D.card)
    (p : Joint.Within g D (D.card - 1) (S.table w)) :
    ¬ R.model.FiniteCause .modified w (steps D) (.inl none) := by
  obtain ⟨E, sub, size, pass⟩ := p
  intro h
  refine h.2.2 (steps E) ⟨fun k ⟨t, ht, eq⟩ => ⟨t, sub ht, eq⟩, fun rev => ?_⟩
    (finite_pass_lift R pass)
  have : D ⊆ E := by
    intro t ht
    obtain ⟨r, hr, eq⟩ := rev ⟨t, ht, rfl⟩
    rwa [Option.some.inj (Sum.inl.inj eq)]
  have := Finset.card_le_card this
  omega

end

/-! ## Finite counterexamples and uniform verdicts -/

section
variable {A : Type} {T : ℕ} {K : List A → PMF A} {g : List A → Bool} {s : Fin T → A}
  {D : Finset (Fin T)} {v : Version} {q : RefinementScope} [Fintype A] [Inhabited A] [Nontrivial A]

omit [Nontrivial A] in
/-- A single sampler gives every legal table positive conditional mass. -/
theorem full_support (K : List A → PMF A) (s : Fin T → A) :
    ∃ S : Sampler K T, ∀ u, Joint.Legal (real K) s u → 0 < S.given s {w | S.table w = u} := by
  obtain ⟨Ω, _, μ, f, _, hf, all⟩ := Joint.full_sampler (real_stochastic K) T
  refine ⟨sampler hf, fun u ok => ?_⟩
  rw [(sampler hf).given_eq s (f := f) fun _ _ => rfl]
  exact all s u ok

/-- For a full-support sampler a non-universal verdict already fails with positive mass
in a refinement adding only finitely many variables. -/
theorem finite_counterexample {S : Sampler K T}
    (mass : ∀ u, Joint.Legal (real K) s u → 0 < S.given s {w | S.table w = u})
    (b : Bool) (h : ¬ Joint.Sure (real K) s (Joint.Fixed v.own g D b)) :
    ∃ R : Refinement (S.model g), Finite R.New ∧
      0 < S.given s {w | ¬ (R.model.FiniteCause v w (steps D) (.inl none) ↔ b = true)} := by
  rw [Joint.sure_iff (real_stochastic K)] at h
  obtain ⟨u, hu⟩ := not_forall.mp h
  obtain ⟨legal, bad⟩ := not_imp.mp hu
  obtain ⟨ν, fin, W, N, ref, miss⟩ := finite_witness g D u v b bad
  have : Finite (S.refinement ref).New := fin
  refine ⟨S.refinement ref, fin, (mass u legal).trans_le (measure_mono ?_)⟩
  intro w hw
  change ¬ (_ ↔ b = true)
  rw [Model.finiteCause_iff, S.refinement_steps ref, show S.table w = u from hw]
  exact miss

theorem sure_of_finitary {b : Bool} (h : FiniteVerdict K s g q v D b) :
    Joint.Sure (real K) s (Joint.Fixed v.own g D b) := by
  by_contra bad
  obtain ⟨S, mass⟩ := full_support K s
  obtain ⟨R, fin, positive⟩ := finite_counterexample mass b bad
  exact positive.ne' (ae_iff.mp (h S R (.inr fin)))

/-- All three tests have the same universal yes criterion with finite witnesses. -/
theorem finitary_yes (recorded : ∀ t, 0 < K (before s t) (s t))
    (failed : g (List.ofFn s) = false) :
    FiniteVerdict K s g q v D true ↔ FinalYes K s g v D := by
  have hK := real_stochastic K
  have hs := observed recorded
  have forced := Joint.sure_yes hK hs failed D v.own
  constructor
  · intro h
    have sure : Joint.Sure (real K) s (Joint.Fixed v.own g D true) := sure_of_finitary h
    have pos := (forced.mp sure).1
    have ne : D.Nonempty := Finset.card_pos.mp (by omega)
    exact (finalYes_iff recorded failed ne v).mpr sure
  · intro h S R _
    obtain ⟨one, mark⟩ := forced.mp (sure_fixed (v := v) (D := D) true
      fun S' R' => (h S' R').mono fun w c => iff_of_true c rfl)
    obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp one
    exact ((sure_iff _).mp ((Joint.sure_pass hK hs failed {t}).mpr mark) S).mono
      fun w p => iff_of_true (finite_yes_of_pass R v p) rfl

/-- In every version the final no criterion is unchanged under the finite test. -/
theorem finitary_no (recorded : ∀ t, 0 < K (before s t) (s t))
    (failed : g (List.ofFn s) = false) :
    FiniteVerdict K s g q v D false ↔ FinalNo K s g v D := by
  obtain rfl | ne := D.eq_empty_or_nonempty
  · refine iff_of_true (fun S R _ => Filter.Eventually.of_forall fun w =>
      iff_of_false (fun h => ?_) Bool.false_ne_true) (finalNo_empty v)
    have empty : steps (New := R.New) (∅ : Finset (Fin T)) = ∅ := by ext; simp [steps]
    exact R.model.finite_empty v w (.inl none) (empty ▸ h.2.1)
  rw [finalNo_iff recorded failed ne]
  refine ⟨sure_of_finitary, fun h S R _ => ?_⟩
  have hK := real_stochastic K
  have hs := observed recorded
  obtain ⟨many, mark⟩ := (Joint.joint_verdicts hK hs failed ne v.own).2.mp h
  cases v with
  | original =>
    refine Filter.Eventually.of_forall fun w => iff_of_false (fun cause => ?_) Bool.false_ne_true
    obtain ⟨x, one⟩ := Model.finite_original_single cause
    exact not_single_steps many one
  | updated =>
    exact ((sure_iff _).mp ((Joint.sure_pass hK hs failed D).mpr mark) S).mono
      fun w p => iff_of_false (finite_updated_no R many p) Bool.false_ne_true
  | modified =>
    exact ((sure_iff _).mp ((Joint.group_test hK hs failed D (D.card - 1)).1.mpr mark) S).mono
      fun w p => iff_of_false (finite_modified_no R (by omega) p) Bool.false_ne_true

/-- The refinement that avoids a nonpassing group needs only finitely many variables.
In the converse direction the cause can be chosen inside the recorded group. -/
theorem finitary_blame (recorded : ∀ t, 0 < K (before s t) (s t))
    (failed : g (List.ofFn s) = false) (D : Finset (Fin T)) (v : Version) (q : RefinementScope) :
    (∀ (S : Sampler K T) (R : Refinement (S.model g)), q.Admits R.New → ∀ᵐ w ∂S.given s,
      ∃ t ∈ D, ∃ C, R.model.FiniteCause v w C (.inl none) ∧ .inl (some t) ∈ C) ↔
    Budget K s g D [] D.card := by
  have hK := real_stochastic K
  rw [budget_iff D T [] D.card (Nat.zero_add T), ← Joint.sure_pass hK (observed recorded) failed]
  constructor
  · intro h
    rw [Joint.sure_iff hK]
    intro u legal
    by_contra np
    obtain ⟨ν, fin, W, N, ref, miss⟩ := finite_list_witness g D u v np
    obtain ⟨S, mass⟩ := full_support K s
    have : Finite (S.refinement ref).New := fin
    refine (mass u legal).ne' (measure_mono_null ?_ (ae_iff.mp (h S (S.refinement ref) (.inr fin))))
    rintro w (hw : S.table w = u) ⟨t, ht, C, cause, mem⟩
    rw [Model.finiteCause_iff, S.refinement_isCause ref, hw] at cause
    exact miss t ht ⟨(· ∈ C), cause, mem⟩
  · intro h S R _
    refine ((sure_iff _).mp h S).mono fun w p => ?_
    obtain ⟨C, sub, ⟨x, hx⟩, cause, _⟩ := Model.finite_blamed (outcome_not_step _)
      (finite_pass_lift R p) v
    obtain ⟨t, ht, rfl⟩ := sub hx
    exact ⟨t, ht, C, cause, hx⟩

theorem finite_open (recorded : ∀ t, 0 < K (before s t) (s t))
    (failed : g (List.ofFn s) = false)
    (yes : ¬ FinalYes K s g v D) (no : ¬ FinalNo K s g v D) :
    ∃ S : Sampler K T,
      (∃ R : Refinement (S.model g), Finite R.New ∧
        0 < S.given s {w | R.model.FiniteCause v w (steps D) (.inl none)}) ∧
      ∃ R : Refinement (S.model g), Finite R.New ∧
        0 < S.given s {w | ¬ R.model.FiniteCause v w (steps D) (.inl none)} := by
  obtain rfl | ne := D.eq_empty_or_nonempty
  · exact (no (finalNo_empty _)).elim
  rw [finalYes_iff recorded failed ne] at yes
  rw [finalNo_iff recorded failed ne] at no
  obtain ⟨S, mass⟩ := full_support K s
  obtain ⟨R, fin, pos⟩ := finite_counterexample mass false no
  obtain ⟨R', fin', neg⟩ := finite_counterexample mass true yes
  refine ⟨S, ⟨R, fin, ?_⟩, R', fin', ?_⟩
  · simpa using pos
  · simpa using neg

end

/-! ## A countable refinement with a different verdict at a fixed model -/

namespace CountableExample

/-- The one-step response is deterministic at every history. -/
noncomputable def kernel (_ : List Bool) : PMF Bool := PMF.pure false

/-- The only random input has probability one. -/
noncomputable def engine : Sampler kernel 1 where
  Input := Unit
  law := Measure.dirac ()
  answer _ _ := false
  compatible := by
    intro _ _ b
    cases b <;> simp [kernel]

/-- The recorded answer. -/
def record (_ : Fin 1) := false

/-- The grader of the original model always rejects. -/
def reject (_ : List Bool) := false

abbrev Node := Option (Fin 1) ⊕ ℕ
abbrev Bit : Node → Type := Sum.elim (Value Bool) (fun _ => Bool)
abbrev Noise := Fin 1 → engine.Input
abbrev Act := (i : Node) → Option (Bit i)
abbrev step : Node := .inl (some 0)
abbrev outcome : Node := .inl none
abbrev added (n : ℕ) : Node := .inr n

/-- The added bits and the recorded step have rank zero. -/
noncomputable def gate : Model Noise Node Bit where
  rank
    | .inl none => 1
    | _ => 0
  eqn _
    | .inl none => fun x =>
        if x step Nat.zero_lt_one = true ∧ ∀ n, x (added n) Nat.zero_lt_one = true
        then true else false
    | .inl (some _) => fun _ => false
    | .inr _ => fun _ => false

private theorem solve_step (w : Noise) (d : Act) :
    gate.solve w d step = @Option.getD Bool (d step) false := by
  rw [Model.solve]
  rfl

private theorem solve_added (w : Noise) (d : Act) (n : ℕ) :
    gate.solve w d (added n) = @Option.getD Bool (d (added n)) false := by
  rw [Model.solve]
  rfl

private theorem solve_outcome (w : Noise) (d : Act) :
    gate.solve w d outcome =
      @Option.getD Bool (d outcome) (if @Option.getD Bool (d step) false = true ∧
        ∀ n, @Option.getD Bool (d (added n)) false = true then true else false) := by
  rw [Model.solve]
  change @Option.getD Bool (d outcome) (if gate.solve w d step = true ∧
      ∀ n, gate.solve w d (added n) = true then true else false) = _
  simp only [solve_step, solve_added]
  split_ifs <;> first | rfl | contradiction

/-- The countable gate is a refinement, including under interventions fixing the outcome. -/
noncomputable def extension : Refinement (engine.model reject) where
  New := ℕ
  Values _ := Bool
  model := gate
  same := by
    intro w d i
    cases i with
    | none =>
      conv_rhs => rw [Model.solve]
      rw [solve_outcome]
      split
      · rename_i h
        exact absurd (h.2 0) Bool.false_ne_true
      · rfl
    | some t =>
      conv_rhs => rw [Model.solve]
      rw [Model.solve]
      rfl

private theorem actual_step (w : Noise) : gate.actual w step = false := by
  rw [Model.actual, solve_step]
  rfl

private theorem actual_added (w : Noise) (n : ℕ) : gate.actual w (added n) = false := by
  rw [Model.actual, solve_added]
  rfl

private theorem actual_outcome (w : Noise) : gate.actual w outcome = false := by
  simp [Model.actual, solve_outcome]
  rfl

private def ones : (i : Node) → Bit i
  | .inl none => true
  | .inl (some _) => true
  | .inr _ => true

private def contingency : Act
  | .inl _ => none
  | .inr _ => some true

/-- Setting every added bit to true witnesses the updated test. Returning the step to
false forces failure independently of which added bits remain fixed. -/
theorem updated_singleton (w : Noise) : gate.IsCause .updated w {step} outcome := by
  rw [Model.isCause_iff]
  apply (Structural.Version.single (x := step) (y := outcome) (by decide)).mpr
  apply (gate.passes_iff .updated w {step} outcome).mp
  refine ⟨contingency, ?_, ⟨ones, ?_⟩, ?_⟩
  · rintro i (hi | rfl)
    · obtain rfl : i = step := hi
      rfl
    · rfl
  · rw [solve_outcome, actual_outcome]
    simp [step, outcome, added, contingency, ones]
    exact Ne.symm Bool.false_ne_true
  · intro P Z
    rw [solve_outcome, actual_outcome]
    have ne : outcome ≠ step := by decide
    simp [Model.restore, ne, actual_step, actual_outcome, show contingency outcome = none by rfl]
    split <;> rfl

/-- The same singleton also passes the original test. -/
theorem original_singleton (w : Noise) : gate.IsCause .original w {step} outcome := by
  rw [Model.isCause_iff]
  apply (Structural.Version.single (x := step) (y := outcome) (by decide)).mpr
  exact Structural.original_of_updated ((gate.passes_iff _ _ _ _).mp (updated_singleton w).2.1)

/-- The step and all added bits form the group of all inputs to the gate. -/
def inputs : Set Node := {i | i ≠ outcome}

theorem inputs_infinite : inputs.Infinite :=
  Set.infinite_of_injective_forall_mem (f := added) (fun _ _ e => Sum.inr.inj e)
    (fun _ => by simp [inputs, added, outcome])

/-- Under the modified test a passing group disjoint from the outcome must contain
every input. -/
theorem modified_requires_inputs (w : Noise) {C : Set Node} (hy : outcome ∉ C)
    (h : gate.Passes .modified w C outcome) : inputs ⊆ C := by
  obtain ⟨d, outside, change⟩ := h
  rw [solve_outcome, actual_outcome] at change
  have needed : @Option.getD Bool (d step) false = true ∧
      ∀ n, @Option.getD Bool (d (added n)) false = true := by
    by_contra missing
    rw [ite_eq_right missing] at change
    rcases outside outcome hy with e | e
    · exact change (by rw [e]; rfl)
    · exact change (by rw [e, actual_outcome]; rfl)
  rintro ((_ | t) | n) hi
  · exact (hi rfl).elim
  · obtain rfl : t = (0 : Fin 1) := Subsingleton.elim _ _
    change step ∈ C
    by_contra no
    have on := needed.1
    rcases outside step no with e | e
    · rw [e] at on
      exact Bool.false_ne_true on
    · rw [e, actual_step] at on
      exact Bool.false_ne_true on
  · change added n ∈ C
    by_contra no
    rcases outside (added n) no with e | e <;> simpa [e, actual_added] using needed.2 n

/-- The entire infinite group is a minimal cause under the modified test. -/
theorem modified_infinite (w : Noise) : gate.IsCause .modified w inputs outcome := by
  refine ⟨fun h => h rfl, ?_, fun D sub pass =>
    sub.2 (modified_requires_inputs w (fun h => (sub.1 h) rfl) pass)⟩
  refine ⟨fun i => if i ∈ inputs then some (ones i) else none,
    fun i hi => .inl (ite_eq_right hi), ?_⟩
  rw [solve_outcome, actual_outcome]
  simp [inputs, step, outcome, added, ones]
  exact Ne.symm Bool.false_ne_true

private theorem finite_failure (w : Noise) {d : Act} (hd : FiniteAct d)
    (hy : d outcome = none) : gate.solve w d outcome = gate.actual w outcome := by
  have missing : ¬ ∀ n, @Option.getD Bool (d (added n)) false = true := by
    intro all
    apply Set.infinite_of_injective_forall_mem (f := added) (s := {i | d i ≠ none})
      (fun _ _ e => Sum.inr.inj e) _ hd
    intro n h
    simpa [h] using all n
  rw [solve_outcome, actual_outcome]
  simp [hy, missing]
  rfl

/-- Changing a finite group under any finite contingency leaves the outcome at false,
provided neither intervention sets the outcome directly. This obstruction precedes
the restoration check. -/
theorem finite_contingency (w : Noise) {C : Set Node} (hy : outcome ∉ C)
    (hc : C.Finite) {c : Act} (small : FiniteAct c) (free : c outcome = none)
    (v : (i : Node) → Bit i) :
    gate.solve w (fun i => if i ∈ C then some (v i) else c i) outcome = gate.actual w outcome := by
  apply finite_failure
  · apply (hc.union small).subset
    intro i hi
    by_cases h : i ∈ C
    · exact .inl h
    · exact .inr (by simpa only [Set.mem_ofPred_eq, ite_eq_right h] using hi)
  · exact (ite_eq_right hy).trans free

/-- No finite group disjoint from the outcome passes with a finite witness in any version. -/
theorem no_finite_pass (w : Noise) (v : Version) (C : Set Node) (hy : outcome ∉ C) :
    ¬ gate.FinitePasses v w C outcome := by
  rintro ⟨hc, pass⟩
  cases v with
  | modified =>
    obtain ⟨d, _, outside, change⟩ := pass
    exact inputs_infinite (hc.subset (modified_requires_inputs w hy ⟨d, outside, change⟩))
  | original | updated =>
    obtain ⟨c, small, free, ⟨a, change⟩, _⟩ := pass
    exact change (finite_contingency w hy hc small (free _ (.inr rfl)) a)

/-- At a fixed refinement and every context, the recorded step belongs to an infinitary
cause in each version. No finite test finds a cause. Under the modified test, no finite
group excluding the outcome passes even when interventions may be infinite. -/
theorem separation :
    (∀ t, 0 < kernel (before record t) (record t)) ∧ reject (List.ofFn record) = false ∧
    ∀ w : Fin 1 → engine.Input,
      extension.model.actual w step = record 0 ∧ extension.model.actual w outcome = false ∧
      extension.model.IsCause .original w {step} outcome ∧
      extension.model.IsCause .updated w {step} outcome ∧
      (inputs.Infinite ∧ step ∈ inputs ∧ extension.model.IsCause .modified w inputs outcome) ∧
      (∀ C : Set Node, outcome ∉ C → C.Finite → ¬ extension.model.Passes .modified w C outcome) ∧
      (∀ v C, outcome ∉ C → ¬ extension.model.FinitePasses v w C outcome) ∧
      ∀ v C, ¬ extension.model.FiniteCause v w C outcome := by
  refine ⟨fun _ => by simp [kernel, record], rfl, fun w =>
    ⟨actual_step w, actual_outcome w, original_singleton w, updated_singleton w,
      ⟨inputs_infinite, ?_, modified_infinite w⟩,
      fun _ hy hc p => inputs_infinite (hc.subset (modified_requires_inputs w hy p)),
      no_finite_pass w, fun v C h => no_finite_pass w v C h.1 h.2.1⟩⟩
  simp [inputs, step, outcome]

end CountableExample

/-! ## The statements -/

variable [Finite A] [Nontrivial A] {s : Fin T → A} {g : List A → Bool}

/-- **Theorem 1 (one step).** Final verdicts and the two possibilities before refinement. -/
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

/-- **Theorem 2 (every group).** Group verdicts, budget tests and witnesses for both answers. -/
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

/-- **Corollary 3 (at least one).** The cause containing a step may be infinite. -/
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

/-- On a finite set of variables the two tests agree for every group and context. -/
theorem finite_agreement {U ι : Type} [Finite ι] {V : ι → Type}
    (M : Model U ι V) (v : Version) (u : U) (C : Set ι) (y : ι) :
    (M.FinitePasses v u C y ↔ M.Passes v u C y) ∧
    (M.FiniteCause v u C y ↔ M.IsCause v u C y) := by
  exact ⟨M.finitePasses_iff v u C y, M.finiteCause_iff v u C y⟩

/-- The finite test gives the same final yes, final no and unavoidable blame, both
over finite refinements and over all refinements. Both answers to an undecided
question have positive mass under one sampler in possibly different finite refinements. -/
theorem finite_verdicts (recorded : ∀ t, 0 < K (before s t) (s t)) (failed : g (List.ofFn s) = false)
    (D : Finset (Fin T)) (v : Version) (q : RefinementScope) :
    (FiniteVerdict K s g q v D true ↔ FinalYes K s g v D) ∧
    (FiniteVerdict K s g q v D false ↔ FinalNo K s g v D) ∧
    ((∀ (S : Sampler K T) (R : Refinement (S.model g)), q.Admits R.New → ∀ᵐ w ∂S.given s,
      ∃ t ∈ D, ∃ C, R.model.FiniteCause v w C (.inl none) ∧ .inl (some t) ∈ C) ↔
      Budget K s g D [] D.card) ∧
    (¬ FiniteVerdict K s g q v D true → ¬ FiniteVerdict K s g q v D false →
      ∃ S : Sampler K T,
        (∃ R : Refinement (S.model g), Finite R.New ∧
          0 < S.given s {w | R.model.FiniteCause v w (steps D) (.inl none)}) ∧
        ∃ R : Refinement (S.model g), Finite R.New ∧
          0 < S.given s {w | ¬ R.model.FiniteCause v w (steps D) (.inl none)}) := by
  cases nonempty_fintype A
  obtain ⟨a₀, _⟩ := exists_pair_ne A
  have : Inhabited A := ⟨a₀⟩
  refine ⟨finitary_yes recorded failed, finitary_no recorded failed,
    finitary_blame recorded failed D v q, fun yes no => ?_⟩
  exact finite_open recorded failed (mt (finitary_yes recorded failed).mpr yes)
    (mt (finitary_no recorded failed).mpr no)

/-- In one countably infinite refinement, each infinitary test blames the recorded step.
No finite group excluding the outcome passes with a finite intervention. -/
theorem countable_separation :
    ∃ (L : List Bool → PMF Bool) (S : Sampler L 1) (R : Refinement (S.model fun _ => false)),
      Nonempty (R.New ≃ ℕ) ∧ 0 < L [] false ∧ ∀ w : Fin 1 → S.Input,
      let x := Sum.inl (β := R.New) (some (0 : Fin 1))
      let y := Sum.inl (β := R.New) (none : Option (Fin 1))
      R.model.actual w x = false ∧ R.model.actual w y = false ∧
      R.model.IsCause .original w {x} y ∧ R.model.IsCause .updated w {x} y ∧
      (∃ C : Set (Option (Fin 1) ⊕ R.New), C.Infinite ∧ x ∈ C ∧ R.model.IsCause .modified w C y) ∧
      (∀ C : Set _, y ∉ C → C.Finite → ¬ R.model.Passes .modified w C y) ∧
      (∀ v C, y ∉ C → ¬ R.model.FinitePasses v w C y) ∧
      ∀ v C, ¬ R.model.FiniteCause v w C y := by
  refine ⟨CountableExample.kernel, CountableExample.engine, CountableExample.extension,
    ⟨Equiv.refl ℕ⟩, ?_, fun w => ?_⟩
  · simp [CountableExample.kernel]
  · obtain ⟨step, outcome, original, updated, infinite, groups, passes, causes⟩ :=
      CountableExample.separation.2.2 w
    exact ⟨step, outcome, original, updated, ⟨CountableExample.inputs, infinite⟩, groups, passes, causes⟩

/-! ## The three results stated directly with finite interventions and causes -/

/-- One-step criteria with finite interventions, including both original-model clauses. -/
theorem one_step_finite (recorded : ∀ t, 0 < K (before s t) (s t)) (failed : g (List.ofFn s) = false)
    (t : Fin T) (q : RefinementScope) :
    (∀ v, FiniteVerdict K s g q v {t} true ↔ ∃ a ≠ s t, Force K s g (before s t ++ [a])) ∧
    (∀ v, ¬ FiniteVerdict K s g q v {t} false) ∧
    ((∀ S : Sampler K T, ∀ᵐ w ∂S.given s, ¬ (S.model g).FiniteCause .modified w {some t} none) ↔
      ¬ ∃ a ≠ s t, Can K s g (before s t ++ [a])) ∧
    ((¬ ∃ a ≠ s t, Force K s g (before s t ++ [a])) → (∃ a ≠ s t, Can K s g (before s t ++ [a])) →
      ∃ S : Sampler K T,
        0 < S.given s {w | (S.model g).FiniteCause .modified w {some t} none} ∧
        0 < S.given s {w | ¬ (S.model g).FiniteCause .modified w {some t} none}) := by
  obtain ⟨yes, no, rest⟩ := one_step recorded failed t
  have eq (v) := finite_verdicts recorded failed {t} v q
  refine ⟨fun v => (eq v).1.trans (yes v), fun v h => no v ((eq v).2.1.mp h), ?_⟩
  simpa only [Model.finiteCause_iff] using rest

/-- Group verdicts with finite interventions and two finite refinements of the same sampler. -/
theorem every_group_finite (recorded : ∀ t, 0 < K (before s t) (s t)) (failed : g (List.ofFn s) = false)
    (D : Finset (Fin T)) (q : RefinementScope) :
    (D.card = 1 → ∀ v, FiniteVerdict K s g q v D true ↔ Budget K s g D [] 1) ∧
    (2 ≤ D.card →
      (∀ v, ¬ FiniteVerdict K s g q v D true) ∧
      (FiniteVerdict K s g q .modified D false ↔ Budget K s g D [] (D.card - 1)) ∧
      (FiniteVerdict K s g q .updated D false ↔ Budget K s g D [] D.card) ∧
      FiniteVerdict K s g q .original D false) ∧
    (∀ k, Budget K s g D [] k ↔ ∀ S : Sampler K T, ∀ᵐ w ∂S.given s,
      ∃ C ⊆ D, C.card ≤ k ∧ (S.model g).FinitePasses .modified w {i | ∃ t ∈ C, i = some t} none) ∧
    (∀ v, ¬ FiniteVerdict K s g q v D true → ¬ FiniteVerdict K s g q v D false →
      ∃ S : Sampler K T,
        (∃ R : Refinement (S.model g), Finite R.New ∧
          0 < S.given s {w | R.model.FiniteCause v w (steps D) (.inl none)}) ∧
        ∃ R : Refinement (S.model g), Finite R.New ∧
          0 < S.given s {w | ¬ R.model.FiniteCause v w (steps D) (.inl none)}) := by
  obtain ⟨single, many, budget, _⟩ := every_group recorded failed D
  have eq (v) := finite_verdicts recorded failed D v q
  refine ⟨fun h v => (eq v).1.trans (single h v), fun h => ?_, ?_, fun v => (eq v).2.2.2⟩
  · obtain ⟨yes, modified, updated, original⟩ := many h
    exact ⟨fun v p => yes v ((eq v).1.mp p), (eq .modified).2.1.trans modified,
      (eq .updated).2.1.trans updated, (eq .original).2.1.mpr original⟩
  · simpa only [Model.finitePasses_iff] using budget

/-- Unavoidable blame using only finite causes and finite interventions. -/
theorem at_least_one_finite (recorded : ∀ t, 0 < K (before s t) (s t)) (failed : g (List.ofFn s) = false)
    (D : Finset (Fin T)) (v : Version) (q : RefinementScope) :
    (∀ (S : Sampler K T) (R : Refinement (S.model g)), q.Admits R.New → ∀ᵐ w ∂S.given s,
      ∃ t ∈ D, ∃ C, R.model.FiniteCause v w C (.inl none) ∧ .inl (some t) ∈ C) ↔
    Budget K s g D [] D.card :=
  (finite_verdicts recorded failed D v q).2.2.1

end WhichStep.Main
