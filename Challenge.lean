module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-! # Which step broke the agent?

The first three statements use infinitary extensions of the Halpern–Pearl tests. The last
three compare finite tests, even on infinite refinements. Steps start at zero. -/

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
  sorry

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
  sorry

/-- **Corollary 3 (at least one).** The cause containing a step may be infinite. -/
theorem at_least_one (recorded : ∀ t, 0 < K (before s t) (s t)) (failed : g (List.ofFn s) = false)
    (D : Finset (Fin T)) (version : Version) :
    (∀ (S : Sampler K T) (R : Refinement (S.model g)), ∀ᵐ w ∂S.given s,
      ∃ t ∈ D, ∃ C, R.model.IsCause version w C (.inl none) ∧ .inl (some t) ∈ C) ↔
    Budget K s g D [] D.card := by
  sorry

/-- On a finite set of variables the two tests agree for every group and context. -/
theorem finite_agreement {U ι : Type} [Finite ι] {V : ι → Type}
    (M : Model U ι V) (v : Version) (u : U) (C : Set ι) (y : ι) :
    (M.FinitePasses v u C y ↔ M.Passes v u C y) ∧
    (M.FiniteCause v u C y ↔ M.IsCause v u C y) := by
  sorry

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
  sorry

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
  sorry

end WhichStep.Main
