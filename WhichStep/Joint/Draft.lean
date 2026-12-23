module

public import WhichStep.Joint.Certainty
public import WhichStep.Joint.DraftStatement
public import WhichStep.Joint.HonestUpper

/-! # One draft per listed step and one flag clear every other step

If no draft is set, a step differs from its draft exactly if it was edited, so the outcome
agrees with the old grader. Setting one listed step alone gives a success. If a contingency
gives a success without a listed step in the group, it sets a listed step to a new value. This
value still differs from the draft after the group is restored, because the draft is then held
at the recorded answer. So the success stays, and the group does not pass.
-/

@[expose] public section

namespace WhichStep.Joint.Draft

open Structural Basic.Sequence

variable {V : Type} [Inhabited V] {T : ℕ} {g : List V → Bool} {s : Fin T → V}
  {A : Finset (Fin T)} {B : (List V → V) → Finset (Fin T)} {u : List V → V}

local notation "N" => build s g A B

/-- The values of the drafts under an intervention. -/
noncomputable def drafts (s : Fin T → V) (g : List V → Bool) (A : Finset (Fin T))
    (B : (List V → V) → Finset (Fin T)) (u : List V → V) (d : Act (Values V A)) :
    {i // i ∈ A} → V := fun i => (build s g A B).solve u d (draft i)

/-- A step with a draft copies it, unless it is set itself. -/
theorem step_listed (d : Act (Values V A)) (i : {i // i ∈ A}) :
    (N).solve u d (step i.1) = (d (step i.1)).getD (drafts s g A B u d i : V) := by
  rw [Model.solve]
  congr 1
  exact dite_eq_left i.2

/-- A draft answers the current history, unless it is set. -/
theorem draft_eq (d : Act (Values V A)) (i : {i // i ∈ A}) :
    drafts s g A B u d i = (d (draft i)).getD (u (before [] (transcript N u d) i.1) : V) := by
  rw [drafts, Model.solve, ← prior_history]
  rfl

/-- A step whose draft is not set answers the current history, unless it is set itself. -/
theorem step_eq (d : Act (Values V A)) (free : ∀ i, d (draft i) = none) (i : Fin T) :
    (N).solve u d (step i) = (d (step i)).getD (u (before [] (transcript N u d) i) : V) := by
  by_cases h : i ∈ A
  · rw [step_listed d ⟨i, h⟩, draft_eq, free]
    rfl
  · rw [Model.solve, ← prior_history]
    congr 1
    exact dite_eq_right h

/-- The free flag at an active table: a listed step differs from its record and its draft, and
the transcript fails. -/
theorem flag_iff (act : Active s g B u) {d : Act (Values V A)} (free : d flag = none) :
    (N).solve u d flag = true ↔
      Trigger s (B u) (transcript N u d) (drafts s g A B u d) ∧
        g (List.ofFn (transcript N u d)) = false := by
  classical
  rw [Model.solve_free _ free]
  change (if Active s g B u then decide (Trigger s (B u) (transcript N u d)
    (drafts s g A B u d) ∧ g (List.ofFn (transcript N u d)) = false) else false) = true ↔ _
  rw [ite_eq_left act, decide_eq_true_eq]

/-- The free outcome at an active table: a listed step differs from its record and its draft, and
the flag is low. -/
theorem result_iff (act : Active s g B u) {d : Act (Values V A)} (free : d result = none) :
    (N).solve u d result = true ↔
      Trigger s (B u) (transcript N u d) (drafts s g A B u d) ∧ (N).solve u d flag = false := by
  classical
  rw [Model.solve_free _ free]
  change (if Active s g B u then decide (Trigger s (B u) (transcript N u d)
    (drafts s g A B u d) ∧ (N).solve u d flag = false)
      else g (List.ofFn (transcript N u d))) = true ↔ _
  rw [ite_eq_left act, decide_eq_true_eq]

/-- If no draft is set, a listed step differs from its draft exactly if it was edited. -/
theorem trigger_iff (sub : B u ⊆ A) {d : Act (Values V A)} (free : ∀ i, d (draft i) = none) :
    Trigger s (B u) (transcript N u d) (drafts s g A B u d) ↔
      ∃ i ∈ B u, Edited s u (transcript N u d) i := by
  have same (i : {i // i ∈ A}) :
      drafts s g A B u d i = u (before [] (transcript N u d) i.1) := by
    rw [draft_eq, free]
    rfl
  constructor
  · rintro ⟨i, mem, a, b⟩
    exact ⟨i.1, mem, a, by rwa [← same i]⟩
  · rintro ⟨i, mem, a, b⟩
    exact ⟨⟨i, sub mem⟩, mem, a, by rwa [same ⟨i, sub mem⟩]⟩

/-- With all added fields free, the outcome judges the transcript as before. -/
theorem verdict (fail : g (List.ofFn s) = false) (sub : B u ⊆ A) {d : Act (Values V A)}
    (free : ∀ i, d (draft i) = none) (check : d flag = none) (out : d result = none) :
    (N).solve u d result = g (List.ofFn (transcript N u d)) := by
  classical
  by_cases act : Active s g B u
  · cases grade : g (List.ofFn (transcript N u d)) with
    | false =>
      apply Bool.eq_false_of_not_eq_true
      intro accepted
      obtain ⟨trigger, low⟩ := (result_iff act out).mp accepted
      exact Bool.false_ne_true (low.symm.trans ((flag_iff act check).mpr ⟨trigger, grade⟩))
    | true =>
      refine (result_iff act out).mpr ⟨(trigger_iff sub free).mpr ?_, ?_⟩
      · by_contra missed
        exact act.2 ((pass_iff_edited act.1 fail _).mpr
          ⟨_, grade, fun i e => Finset.mem_compl.mpr fun h => missed ⟨i, h, e⟩⟩)
      · exact Bool.eq_false_of_not_eq_true fun high =>
          Bool.false_ne_true (((flag_iff act check).mp high).2.symm.trans grade)
  · rw [Model.solve_free _ out]
    change (if Active s g B u then decide (Trigger s (B u) (transcript N u d)
      (drafts s g A B u d) ∧ (N).solve u d flag = false)
        else g (List.ofFn (transcript N u d))) = _
    exact ite_eq_right act

/-- The model with drafts and a flag is a refinement. -/
theorem refines (fail : g (List.ofFn s) = false) (sub : ∀ u, B u ⊆ A) :
    Refines (Sum.inl (α := Option (Fin T))) N (model T g) := by
  intro v d D lift i
  have added (k) : D (.inr k) = none := lift.2 _ (by intro j h; cases h)
  let x : (j : Option (Fin T)) → Value V j := fun j => (N).solve v D (.inl j)
  suffices same : x = (model T g).solve v d from congrFun same i
  apply Model.solve_unique
  rintro (_ | j)
  · cases out : d none with
    | some b => exact (N).solve_set ((lift.1 none).trans out)
    | none =>
      exact verdict fail (sub v) (fun i => added (.inl i)) (added (.inr ()))
        ((lift.1 none).trans out)
  · have t := step_eq (s := s) (g := g) (B := B) (u := v) D (fun i => added (.inl i)) j
    rw [← prior_history] at t
    rw [← lift.1]
    exact t

section Causes

variable {K : TokenKernel V}

/-- On the recorded run each draft is the recorded answer. -/
theorem recorded_draft (valid : Legal K s u)
    (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g)) (i : {i // i ∈ A}) :
    (N).actual u (draft i) = s i.1 := by
  have same : transcript N u (fun _ => none) = s := funext (recorded_step ref valid)
  have eq := draft_eq (s := s) (g := g) (B := B) (u := u) (fun _ => none) i
  rw [same] at eq
  exact eq.trans (valid.factual i.1)

/-- On the recorded run the flag is low. -/
theorem recorded_flag (act : Active s g B u) (valid : Legal K s u)
    (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g)) :
    (N).actual u flag = false := by
  have same : transcript N u (fun _ => none) = s := funext (recorded_step ref valid)
  apply Bool.eq_false_of_not_eq_true
  intro high
  obtain ⟨⟨i, _, changed, _⟩, _⟩ := (flag_iff act (d := fun _ => none) rfl).mp high
  exact changed (congrFun same i.1)

/-- Change one listed step and hold all the rest. The run succeeds. -/
theorem singleton [Nontrivial V] (act : Active s g B u) (sub : B u ⊆ A) (valid : Legal K s u)
    (fail : g (List.ofFn s) = false)
    (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g)) {i : Fin T} (mem : i ∈ B u) :
    Version.modified.Passes N u (fun k => k = step i) result := by
  obtain ⟨a, diff⟩ := exists_ne (s i)
  let x : Fin T → V := fun j => if j = i then a else s j
  let d : Act (Values V A)
    | .inl (some j) => some (x j)
    | .inr (.inl j) => some (s j.1)
    | .inr (.inr _) => some false
    | .inl none => none
  refine ⟨d, ?_, ?_⟩
  · rintro ((_ | j) | (j | _))
    · exact .inr (.inl rfl)
    · by_cases ji : j = i
      · exact .inl (congrArg step ji)
      · right; right
        exact congrArg some ((show x j = s j from ite_eq_right ji).trans
          (recorded_step ref valid j).symm)
    · exact .inr (.inr (congrArg some (recorded_draft valid ref j).symm))
    · exact .inr (.inr (congrArg some (recorded_flag act valid ref).symm))
  · change (N).solve u d result ≠ (N).actual u (.inl none)
    rw [recorded_result ref valid, fail]
    apply Bool.ne_false_iff.mpr
    apply (result_iff act (d := d) rfl).mpr
    have own : transcript N u d i = a :=
      ((N).solve_set (d := d) (i := step i) rfl).trans (ite_eq_left rfl)
    have old : drafts s g A B u d ⟨i, sub mem⟩ = s i :=
      (N).solve_set (d := d) (i := draft ⟨i, sub mem⟩) rfl
    refine ⟨⟨⟨i, sub mem⟩, mem, ?_, ?_⟩, (N).solve_set (d := d) (i := flag) rfl⟩
    · exact fun eq => diff (own.symm.trans eq)
    · exact fun eq => diff (own.symm.trans (eq.trans old))

/-- A group that passes under the original definition contains a listed step. -/
theorem required (act : Active s g B u) (valid : Legal K s u) (fail : g (List.ofFn s) = false)
    (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g)) {C : Index A → Prop}
    (out : ¬ C result) (p : Version.original.Passes N u C result) : ∃ i ∈ B u, C (step i) := by
  classical
  obtain ⟨w, cont⟩ := p
  have failure : (N).actual u result = false := (recorded_result ref valid).trans fail
  obtain ⟨c, change⟩ := cont.changes
  have untouched := cont.others _ (.inr rfl)
  have free : setGroup C c w result = none := (ite_eq_right out).trans untouched
  have win : (N).solve u (setGroup C c w) result = true :=
    Bool.eq_true_of_not_eq_false fun h => change (h.trans failure.symm)
  obtain ⟨⟨i, mem, altered, moved⟩, low⟩ := (result_iff act free).mp win
  refine ⟨i.1, mem, ?_⟩
  by_contra outside
  have here : setGroup C c w (step i.1) = w (step i.1) := ite_eq_right outside
  cases hw : w (step i.1) with
  | none =>
    apply moved
    have eq := step_listed (s := s) (g := g) (B := B) (u := u) (setGroup C c w) i
    rw [here, hw] at eq
    exact eq
  | some a =>
    have value : (N).solve u (setGroup C c w) (step i.1) = a := (N).solve_set (here.trans hw)
    have new : a ≠ s i.1 := fun eq => altered (value.trans eq)
    let r := reset N u C w (fun _ => True) (fun k => k = flag ∨ k = draft i)
    have after : (N).solve u r (step i.1) = a := (N).solve_set (reset_set outside hw trivial)
    have kept : a ≠ (N).solve u r (draft i) := by
      by_cases h : C (draft i)
      · rw [(N).solve_set (reset_group h), recorded_draft valid ref]
        exact new
      · cases hq : w (draft i) with
        | none =>
          rw [(N).solve_set (reset_back h hq (.inr rfl)), recorded_draft valid ref]
          exact new
        | some b =>
          have was : drafts s g A B u (setGroup C c w) i = b :=
            (N).solve_set ((ite_eq_right h).trans hq)
          rw [(N).solve_set (reset_set h hq trivial)]
          exact fun eq => moved (value.trans (eq.trans was.symm))
    have still : (N).solve u r flag = false := by
      have fact := recorded_flag act valid ref
      by_cases h : C flag
      · exact ((N).solve_set (reset_group h)).trans fact
      · cases hf : w flag with
        | none => exact ((N).solve_set (reset_back h hf (.inl rfl))).trans fact
        | some b =>
          have was : b = false := ((N).solve_set ((ite_eq_right h).trans hf)).symm.trans low
          exact ((N).solve_set (reset_set h hf trivial)).trans was
    have free' : r result = none := reset_free out untouched (by rintro (h | h) <;> cases h)
    have success : (N).solve u r result = true :=
      (result_iff act free').mpr ⟨⟨i, mem, fun eq => new (after.symm.trans eq),
        fun eq => kept (after.symm.trans eq)⟩, still⟩
    exact Bool.false_ne_true (((cont.safe _).trans failure).symm.trans success)

end Causes

end WhichStep.Joint.Draft

namespace WhichStep.Joint

open Structural

/-- Drafts and one flag realize the listed single steps under all three definitions. -/
theorem draft_fields : DraftFields := by
  intro V _ _ T s g fail A B sub
  have ref := Draft.refines (s := s) fail sub
  refine ⟨ref, fun {K u} valid closed v C => ?_⟩
  have act : Draft.Active s g B u := ⟨⟨fun h lt => ⟨one_pos, (valid.1 h lt).2⟩, valid.2⟩, closed⟩
  have alone {i} (mem : i ∈ B u) := v.of_modified (Draft.singleton act (sub u) valid fail ref mem)
  constructor
  · intro cause
    obtain ⟨i, mem, h⟩ := Draft.required act valid fail ref cause.1
      (Version.to_original cause.2.1)
    exact ⟨i, mem, cause.alone h (alone mem)⟩
  · rintro ⟨i, mem, rfl⟩
    exact (Version.single (by intro eq; cases eq)).mpr (alone mem)

end WhichStep.Joint
