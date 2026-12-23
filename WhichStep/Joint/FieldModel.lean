module

public import WhichStep.Joint.Certainty
public import WhichStep.Joint.FieldStatement
public import WhichStep.Joint.HonestUpper

/-! # The one-field model preserves every old intervention -/

@[expose] public section

namespace WhichStep.Joint.Field

open Structural Basic.Sequence

variable {V : Type} {T : ℕ} {K : TokenKernel V} {g : List V → Bool}
    {s : Fin T → V} {u : List V → V} {B : Finset (Fin T)}

local notation "N" => build s g u B

theorem step_eq (v : List V → V) (d : Act (Values T V)) (i : Fin T) :
    (N).solve v d (step i) = (d (step i)).getD (v (before [] (transcript N v d) i)) := by
  rw [Model.solve, ← prior_history]
  rfl

theorem flag_iff {d : Act (Values T V)} (free : d flag = none) :
    (N).solve u d flag = true ↔
      Trigger s u B (transcript N u d) ∧ g (List.ofFn (transcript N u d)) = false := by
  classical
  rw [Model.solve_free _ free]
  change (if u = u then decide (Trigger s u B (transcript N u d) ∧
    g (List.ofFn (transcript N u d)) = false) else false) = true ↔ _
  rw [ite_eq_left rfl, decide_eq_true_eq]

theorem result_iff {d : Act (Values T V)} (free : d result = none) :
    (N).solve u d result = true ↔ Trigger s u B (transcript N u d) ∧ (N).solve u d flag = false := by
  classical
  rw [Model.solve_free _ free]
  change (if u = u then decide (Trigger s u B (transcript N u d) ∧ (N).solve u d flag = false)
    else g (List.ofFn (transcript N u d))) = true ↔ _
  rw [ite_eq_left rfl, decide_eq_true_eq]

variable [Inhabited V]

theorem trigger_of_win (valid : Legal K s u) (fail : g (List.ofFn s) = false)
    (closed : ¬ Pass g Bᶜ u) {x : Fin T → V} (win : g (List.ofFn x) = true) :
    Trigger s u B x := by
  by_contra missed
  exact closed ((pass_iff_edited valid fail Bᶜ).mpr
    ⟨x, win, fun i e => Finset.mem_compl.mpr fun h => missed ⟨i, h, e⟩⟩)

theorem verdict (valid : Legal K s u) (fail : g (List.ofFn s) = false)
    (closed : ¬ Pass g Bᶜ u) {v : List V → V} {d : Act (Values T V)}
    (check : d flag = none) (free : d result = none) :
    (N).solve v d result = g (List.ofFn (transcript N v d)) := by
  classical
  by_cases target : v = u
  · subst v
    cases grade : g (List.ofFn (transcript N u d)) with
    | false =>
      apply Bool.eq_false_of_not_eq_true
      intro accepted
      obtain ⟨trigger, low⟩ := (result_iff free).mp accepted
      exact Bool.false_ne_true (low.symm.trans ((flag_iff check).mpr ⟨trigger, grade⟩))
    | true =>
      refine (result_iff free).mpr ⟨trigger_of_win valid fail closed grade, ?_⟩
      exact Bool.eq_false_of_not_eq_true fun high =>
        Bool.false_ne_true (((flag_iff check).mp high).2.symm.trans grade)
  · rw [Model.solve_free _ free]
    change (if v = u then decide (Trigger s u B (transcript N v d) ∧ (N).solve v d flag = false)
      else g (List.ofFn (transcript N v d))) = _
    exact ite_eq_right target

theorem refines (valid : Legal K s u) (fail : g (List.ofFn s) = false)
    (closed : ¬ Pass g Bᶜ u) : Refines (Sum.inl (α := Option (Fin T))) N (model T g) := by
  intro v d D lift i
  let x : (j : Option (Fin T)) → Value V j := fun j => (N).solve v D (.inl j)
  suffices same : x = (model T g).solve v d from congrFun same i
  apply Model.solve_unique
  rintro (_ | j)
  · cases out : d none with
    | some b => exact (N).solve_set ((lift.1 none).trans out)
    | none =>
      exact verdict valid fail closed (lift.2 flag (by intro j h; cases h))
        ((lift.1 none).trans out)
  · have t := step_eq (s := s) (g := g) (u := u) (B := B) v D j
    rw [← prior_history] at t
    rw [← lift.1]
    exact t

theorem recorded_flag (valid : Legal K s u)
    (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g)) :
    (N).actual u flag = false := by
  have same : transcript N u (fun _ => none) = s := funext (recorded_step ref valid)
  apply Bool.eq_false_of_not_eq_true
  intro high
  obtain ⟨⟨i, _, edit⟩, _⟩ := (flag_iff (d := fun _ => none) rfl).mp high
  exact edit.1 (congrFun same i)

end WhichStep.Joint.Field
