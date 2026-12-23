module

public import WhichStep.Joint.Joint
public import WhichStep.Joint.ListStatement

/-! # Complete lists of steps blamed for one failure

The event that all members of a proposed list are singleton causes and
no other step belongs to any cause can be made as large as the event that
its complement fails the modified pass test. One refinement works for all
contexts and for all three versions simultaneously.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability Structural

variable {V : Type} {T : ℕ} {g : List V → Bool} {S : Finset (Fin T)}

section Structural

variable {ν : Type} {W : ν → Type}
    {N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)}

/-- Any version blaming exactly `S` must include a member of every passing group.
In particular the complement cannot pass. This implication does not require that
a blamed step also be a singleton cause. -/
theorem list_excludes (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g))
    {v : Version} {u : List V → V} (h : BlamedList N S v u) : ¬ Pass g Sᶜ u := by
  intro p
  obtain ⟨i, hi, b⟩ := someone_blamed (W := Sum.elim (Value V) W)
    (e := Sum.inl (α := Option (Fin T))) inl_inj N (model T g) ref (model_total g) v u
    (y := none) (G := group Sᶜ) (fun k => k) p
  cases i with
  | none => exact hi
  | some i => exact (Finset.mem_compl.mp hi) ((h i).mp b)

/-- One refinement attains the largest possible event of blaming `S`. The list
may itself be prescribed as a function of the response table. Elsewhere it
suffices to blame all steps, so no information about the sampler is required. -/
theorem list_refinement [Nontrivial V] (g : List V → Bool) (S : (List V → V) → Finset (Fin T)) :
    ∃ (ν : Type) (W : ν → Type)
      (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
      Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧
      ∀ u, AllLists N (S u) u ↔ ¬ Pass g (S u)ᶜ u := by
  classical
  let requested (u : List V → V) : Option (Fin T) → Prop
    | none => False
    | some i => ¬ Pass g (S u)ᶜ u → i ∈ S u
  have before (u) (i) (hi : requested u i) :
      (model T g).rank i < (model T g).rank none := by
    cases i with
    | none => exact False.elim hi
    | some i => exact i.isLt
  have meets (u) (G : Option (Fin T) → Prop)
      (b : ∀ i, G i → (model T g).rank i < (model T g).rank none)
      (p : Passes (model T g) u (Keeps (model T g) u none) G) :
      ∃ i, G i ∧ requested u i := by
    have no : ¬ G none := fun h => Nat.lt_irrefl _ (b none h)
    by_cases passes : Pass g (S u)ᶜ u
    · obtain ⟨i, hi, _⟩ := Version.member (v := .modified) p no
      cases i with
      | none => exact (no hi).elim
      | some i => exact ⟨some i, hi, fun np => (np passes).elim⟩
    · by_contra miss
      apply passes
      apply passes_mono _ u _ _ p
      rintro (_ | i) hi
      · exact no hi
      · exact Finset.mem_compl.mpr fun mem => miss ⟨some i, hi, fun _ => mem⟩
  obtain ⟨N, ref, h⟩ := one_range_for (model T g) none requested before
    (fun _ i _ => ⟨step_alternatives i _, step_alternatives none _⟩) meets
  refine ⟨_, _, N, ref, fun u => ⟨fun all => ?_, fun np v => ?_⟩⟩
  · exact list_excludes ref (all .modified).1
  · refine ⟨fun i => ((h v u).1 (some i)).trans ⟨fun imp => imp np, fun hi _ => hi⟩, ?_⟩
    exact fun i hi => (h v u).2 (some i) (fun _ => hi)

end Structural

variable [Fintype V] [Inhabited V] {K : TokenKernel V} {s : Fin T → V}

/-- Positive posterior probability is attainable exactly for properties
that hold at some legal table. -/
theorem possible_iff (hK : IsRowStochastic K) (s : Fin T → V) (P : (List V → V) → Prop) :
    PossibleOnRun K s P ↔ ∃ u, Legal K s u ∧ P u := by
  classical
  constructor
  · rintro ⟨Ω, inst, μ, f, prob, hf, pos⟩
    by_contra none
    apply pos.ne'
    apply measure_mono_null _ (ae_iff.mp (ae_legal (s := s) hf))
    exact fun w hw ok => none ⟨response f w, ok, hw⟩
  · rintro ⟨u, ok, p⟩
    obtain ⟨Ω, inst, μ, f, prob, hf, support⟩ := full_sampler hK T
    refine ⟨Ω, inst, μ, f, prob, hf, (support s u ok).trans_le (measure_mono ?_)⟩
    rintro w (eq : response f w = u)
    change P (response f w)
    rwa [eq]

/-- It suffices to inspect the complement, by monotonicity of the property. -/
theorem meets_iff {A : Finset (Fin T) → Prop}
    (mono : ∀ {C D : Finset (Fin T)}, C ⊆ D → A C → A D) (S : Finset (Fin T)) :
    (∀ D, A D → ∃ i ∈ D, i ∈ S) ↔ ¬ A Sᶜ := by
  constructor
  · intro meets pass
    obtain ⟨i, out, inside⟩ := meets _ pass
    exact (Finset.mem_compl.mp out) inside
  · intro clear D h
    by_contra miss
    exact clear (mono (fun i hi => Finset.mem_compl.mpr fun mem => miss ⟨i, hi, mem⟩) h)

theorem possible_pass (hK : IsRowStochastic K) (hs : Observed K s)
    (fail : g (List.ofFn s) = false) (C : Finset (Fin T)) :
    PossibleOnRun K s (Pass g C) ↔ Can K s g C T [] C.card := by
  classical
  have test := (group_test hK hs fail C C.card).2
  rw [show Within g C C.card = Pass g C from funext fun u => propext (within_all g C u),
    sure_iff hK] at test
  rw [possible_iff hK, ← not_iff_not, ← test]
  simp

omit [Fintype V] [Inhabited V] in
/-- Modified passing is upward closed in the group. -/
theorem pass_mono {C D : Finset (Fin T)} {u : List V → V} (sub : C ⊆ D)
    (p : Pass g C u) : Pass g D u := by
  apply passes_mono _ _ _ _ p
  rintro (_ | i)
  · exact id
  · exact fun hi => sub hi

/-- Hitting all forced groups is one failure of the force test, on `Sᶜ`. -/
theorem meets_forced (hK : IsRowStochastic K) (hs : Observed K s)
    (fail : g (List.ofFn s) = false) (S : Finset (Fin T)) :
    (∀ D, Force K s g D T [] D.card → ∃ i ∈ D, i ∈ S) ↔
      ¬ Force K s g Sᶜ T [] (Sᶜ).card := by
  apply meets_iff
  intro C D sub
  rw [← sure_pass hK hs fail, ← sure_pass hK hs fail, sure_iff hK, sure_iff hK]
  exact fun all u ok => pass_mono sub (all u ok)

/-- Hitting all possible groups is one failure of the possibility test. -/
theorem meets_possible (hK : IsRowStochastic K) (hs : Observed K s)
    (fail : g (List.ofFn s) = false) (S : Finset (Fin T)) :
    (∀ D, Can K s g D T [] D.card → ∃ i ∈ D, i ∈ S) ↔
      ¬ Can K s g Sᶜ T [] (Sᶜ).card := by
  apply meets_iff
  intro C D sub
  rw [← possible_pass hK hs fail, ← possible_pass hK hs fail, possible_iff hK, possible_iff hK]
  rintro ⟨u, ok, p⟩
  exact ⟨u, ok, pass_mono sub p⟩

/-- Realization of a complete list with the strongest common singleton witnesses. -/
theorem joint_lists : JointLists := by
  classical
  intro V _ _ _ T K hK s hs g fail S
  rw [meets_forced hK hs fail, meets_possible hK hs fail, ← sure_pass hK hs fail,
    ← possible_pass hK hs fail, sure_iff hK, possible_iff hK]
  obtain ⟨ν, W, N, ref, eq⟩ := list_refinement g (fun _ => S)
  constructor
  · constructor
    · rintro ⟨α, A, M, h, pos⟩ all
      obtain ⟨u, ok, reports⟩ := (possible_iff hK s _).mp pos
      exact list_excludes h (reports .modified).1 (all u ok)
    · intro no
      push Not at no
      obtain ⟨u, ok, np⟩ := no
      exact ⟨ν, W, N, ref, (possible_iff hK s _).mpr ⟨u, ok, (eq u).mpr np⟩⟩
  · constructor
    · rintro ⟨α, A, M, h, sure⟩ ⟨u, ok, p⟩
      exact list_excludes h (((sure_iff hK s _).mp sure u ok) .modified).1 p
    · intro no
      exact ⟨ν, W, N, ref, (sure_iff hK s _).mpr
        fun u ok => (eq u).mpr fun p => no ⟨u, ok, p⟩⟩

end WhichStep.Joint
