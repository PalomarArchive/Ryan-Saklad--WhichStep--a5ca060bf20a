module

public import WhichStep.Joint.Lists
public import WhichStep.Joint.NessClosure

/-! # Reading NESS lists directly from the recorded values and the kernel -/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability
open Replay

variable {V : Type} {T : ℕ} {g : List V → Bool} {S : Finset (Fin T)}
    {u : List V → V} {K : TokenKernel V} {s : Fin T → V}

private theorem equation_step (g : List V → Bool)
    (u : List V → V) (x : (j : Option (Fin T)) → Value V j) (i : Fin T) :
    (model T g).eqn u (some i) (fun j _ => x j) =
      u (before [] (fun j : Fin T => x (some j)) i) := by
  exact congrArg u (prior_history (V := V) (fun j => x (some j)) i)

variable [Inhabited V]

/-- Inspect every assignment of the unlisted steps. A single structural
closure test is equivalent to keeping the outcome and all listed equations. -/
theorem closed_iff_protects (valid : Legal K s u) (fail : g (List.ofFn s) = false) :
    ClosedList g S u ↔ Protects (fun h a => u h = a) s g S := by
  have obs := actual g valid
  constructor
  · intro closed x agree
    let z : (j : Option (Fin T)) → Value V j
      | none => g (List.ofFn s)
      | some i => x i
    have fixed (j : Option (Fin T)) (hj : protectedSet S j) :
        z j = (model T g).actual u j := by
      rw [obs]
      cases j with
      | none => rfl
      | some i => exact agree i hj
    have terminal := closed none trivial z fixed
    rw [obs] at terminal
    refine ⟨terminal.trans fail, ?_⟩
    intro i hi
    have step := closed (some i) hi z fixed
    rw [equation_step, obs] at step
    exact step
  · intro holds y hy x fixed
    have agree : ∀ i ∈ S, x (some i) = s i := by
      intro i hi
      have eq := fixed (some i) hi
      rw [obs] at eq
      exact eq
    have test := holds (fun i => x (some i)) agree
    rw [obs]
    cases y with
    | none => exact test.1.trans fail.symm
    | some i =>
      rw [equation_step]
      exact test.2 i hy

variable [Fintype V]

/-- A single table can keep all requested answers exactly when each can be
kept separately. Requests for a given history name the same recorded answer
because the length of that history fixes the step. -/
theorem possible_closed (hK : IsRowStochastic K) (hs : Observed K s)
    (fail : g (List.ofFn s) = false) (S : Finset (Fin T)) :
    PossibleOnRun K s (ClosedList g S) ↔ Protects (Allowed K s) s g S := by
  classical
  rw [possible_iff hK]
  constructor
  · rintro ⟨u, valid, closed⟩ x agree
    obtain ⟨terminal, step⟩ := (closed_iff_protects valid fail).mp closed x agree
    refine ⟨terminal, fun i hi => ?_⟩
    have ok := valid.1 (before [] x i) (by rw [length_before_nil]; exact i.isLt)
    rwa [step i hi] at ok
  · intro test
    obtain ⟨w, valid⟩ := exists_legal hK hs
    let query (h : List V) (i : Fin T) :=
      i ∈ S ∧ ∃ x : Fin T → V, (∀ j ∈ S, x j = s j) ∧ h = before [] x i
    have pick (h : List V) : ∃ a, (h.length < T → Allowed K s h a) ∧
        (T ≤ h.length → a = default) ∧ ∀ i, query h i → a = s i := by
      by_cases q : ∃ i, query h i
      · obtain ⟨i, hi, x, agree, rfl⟩ := q
        refine ⟨s i, fun _ => (test x agree).2 i hi, ?_, ?_⟩
        · rw [length_before_nil]
          exact fun le => (i.isLt.not_ge le).elim
        · rintro j ⟨_, y, _, eq⟩
          exact congrArg s (Fin.ext (by
            simpa only [length_before_nil] using congrArg List.length eq))
      · exact ⟨w h, valid.1 h, valid.2 h, fun i qi => (q ⟨i, qi⟩).elim⟩
    choose u hu using pick
    have ok : Legal K s u := ⟨fun h => (hu h).1, fun h => (hu h).2.1⟩
    refine ⟨u, ok, (closed_iff_protects ok fail).mpr ?_⟩
    exact fun x agree =>
      ⟨(test x agree).1, fun i hi => (hu _).2.2 i ⟨hi, x, agree, rfl⟩⟩

/-- Every allowed answer at a history is realized by some legal table. -/
theorem legal_answer (hK : IsRowStochastic K) (hs : Observed K s)
    {h : List V} (lt : h.length < T) {a : V} (allowed : Allowed K s h a) :
    ∃ u, Legal K s u ∧ u h = a := by
  classical
  obtain ⟨w, valid⟩ := exists_legal hK hs
  refine ⟨Function.update w h a, ⟨?_, ?_⟩, Function.update_self ..⟩
  · intro x hx
    by_cases eq : x = h
    · subst x
      rwa [Function.update_self]
    · rw [Function.update_of_ne eq]
      exact valid.1 _ hx
  · intro x hx
    have ne : x ≠ h := fun eq => lt.not_ge (eq ▸ hx)
    rw [Function.update_of_ne ne]
    exact valid.2 _ hx

/-- For certainty, every legal answer at each requested prefix has to work. -/
theorem sure_closed (hK : IsRowStochastic K) (hs : Observed K s)
    (fail : g (List.ofFn s) = false) (S : Finset (Fin T)) :
    Sure K s (ClosedList g S) ↔
      Protects (fun h a => ∀ b, Allowed K s h b → b = a) s g S := by
  rw [sure_iff hK]
  constructor
  · intro all x agree
    obtain ⟨w, valid⟩ := exists_legal hK hs
    refine ⟨((closed_iff_protects valid fail).mp (all w valid) x agree).1, ?_⟩
    intro i hi b hb
    obtain ⟨u, ok, eq⟩ := legal_answer hK hs (by rw [length_before_nil]; exact i.isLt) hb
    exact eq.symm.trans (((closed_iff_protects ok fail).mp (all _ ok) x agree).2 i hi)
  · intro test u valid
    refine (closed_iff_protects valid fail).mpr fun x agree => ?_
    obtain ⟨terminal, step⟩ := test x agree
    exact ⟨terminal, fun i hi => step i hi _ (valid.1 _ (by rw [length_before_nil]; exact i.isLt))⟩

/-- Full-history NESS list criterion, under both posterior quantifiers. -/
theorem joint_ness_lists : JointNessLists := by
  intro V _ _ _ T K hK s hs g fail S
  rw [← possible_closed hK hs fail, ← sure_closed hK hs fail,
    possible_iff hK, sure_iff hK]
  obtain ⟨N, ref, fin, h⟩ := ness_list_refinement g S
  constructor
  · constructor
    · rintro ⟨ν, W, M, hM, reasons, pos⟩
      obtain ⟨u, ok, list⟩ := (possible_iff hK s _).mp pos
      exact ⟨u, ok, nessList_closed hM (reasons u) list⟩
    · rintro ⟨u, ok, closed⟩
      exact ⟨_, _, N, ref, fin, (possible_iff hK s _).mpr ⟨u, ok, (h u).1.mpr closed⟩⟩
  · constructor
    · rintro ⟨ν, W, M, hM, reasons, all⟩ u ok
      exact nessList_closed hM (reasons u) ((sure_iff hK s _).mp all u ok)
    · intro all
      exact ⟨_, _, N, ref, fin, (sure_iff hK s _).mpr fun u ok => (h u).1.mpr (all u ok)⟩

end WhichStep.Joint
