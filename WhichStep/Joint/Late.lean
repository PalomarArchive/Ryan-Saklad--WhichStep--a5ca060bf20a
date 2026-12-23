module

public import WhichStep.Joint.Certainty
public import WhichStep.Joint.Edits
public import WhichStep.Joint.HonestUpper
public import WhichStep.Joint.LateStatement

/-! # Late fields leave one of the first two steps to blame

Set the second bit to one. The third bit follows. If some set of late fields can be held at the
recorded values so that the run then succeeds, the second step passes alone. If not, setting
the last two bits is a contingency for the first step: changing the first bit too gives `111`,
and restoring it fails for every choice of fields to restore.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability Structural

namespace Late

theorem rows : IsRowStochastic kernel := by
  refine IsRowStochastic.mk (fun h b => ?_) (fun h => ?_)
  · unfold kernel
    split <;> norm_num
  · simp [kernel]

theorem observed : Observed kernel zeros := by
  intro i
  fin_cases i <;> norm_num [kernel, zeros, before, echo]

/-- All answers are certain, so only one table is legal. -/
theorem legal_iff (u : List Bool → Bool) : Legal kernel zeros u ↔ u = echo := by
  have support (h : List Bool) (b : Bool) : 0 < kernel h b ↔ b = echo h := by
    unfold kernel
    split <;> simp_all
  constructor
  · intro valid
    funext h
    by_cases short : h.length < 3
    · exact (support h _).mp (valid.1 h short).1
    · rw [valid.2 h (not_lt.mp short)]
      match h, short with
      | [], short => exact absurd (by decide) short
      | [_], short => exact absurd (by simp) short
      | [_, _], short => exact absurd (by simp) short
      | _ :: _ :: _ :: _, _ => rfl
  · rintro rfl
    refine ⟨fun h _ => ⟨(support h _).mpr rfl, fun i eq => ?_⟩, fun h long => ?_⟩
    · subst eq
      fin_cases i <;> rfl
    · match h, long with
      | [], long => exact absurd long (by decide)
      | [_], long => exact absurd long (by simp)
      | [_, _], long => exact absurd long (by simp)
      | _ :: _ :: _ :: _, _ => rfl

theorem legal : Legal kernel zeros echo := (legal_iff echo).mpr rfl

/-- The first two steps cannot save the run together. -/
theorem closed : ¬ Pass accept ({2} : Finset (Fin 3))ᶜ echo := by
  rw [pass_iff_edited legal rfl]
  rintro ⟨x, win, paid⟩
  have ones : x 0 = true ∧ x 1 = true ∧ x 2 = true := by
    have : (x 0 && x 1 && x 2) = true := win
    simpa [and_assoc] using this
  have edited : Edited zeros echo x 2 := by
    refine ⟨by rw [ones.2.2]; decide, ?_⟩
    have prior : before [] x 2 = [x 0, x 1] := by
      rw [← prior_history]
      rfl
    rw [prior, ones.1, ones.2.1, ones.2.2]
    decide
  exact absurd (paid 2 edited) (by decide)

/-- Set the chosen steps and leave everything else free. -/
def force (d : Fin 3 → Option Bool) : Act (Value Bool (T := 3))
  | none => none
  | some i => d i

/-- The old model under interventions on steps. -/
theorem old_run (d : Fin 3 → Option Bool) :
    let x0 := (d 0).getD false
    let x1 := (d 1).getD false
    let x2 := (d 2).getD (!x0 && x1)
    (model 3 accept).solve echo (force d) = assign accept ![x0, x1, x2] := by
  intro x0 x1 x2
  apply solution _ _ _ rfl
  intro i
  fin_cases i <;> rfl

variable {ν : Type} {W : ν → Type}
  {N : Model (List Bool → Bool) (Option (Fin 3) ⊕ ν) (Sum.elim (Value Bool) W)}

/-- An intervention on steps acts as in the old model. -/
theorem steps_run (ref : Refines (Sum.inl (α := Option (Fin 3))) N (model 3 accept))
    (d : Fin 3 → Option Bool) (k : Option (Fin 3)) :
    N.solve echo (extend (force d)) (.inl k) = (model 3 accept).solve echo (force d) k :=
  ref _ _ _ (lifts _) k

open Classical in
/-- Set the second bit to one and hold the added fields in `Z` at their recorded values. -/
noncomputable def late (N : Model (List Bool → Bool) (Option (Fin 3) ⊕ ν)
    (Sum.elim (Value Bool) W)) (Z : ν → Prop) : Act (Sum.elim (Value Bool (T := 3)) W)
  | .inl none => none
  | .inl (some i) => if i = 1 then some true else none
  | .inr k => if Z k then some (N.actual echo (.inr k)) else none

/-- Late fields do not act on the steps. After the second bit is set to one, the transcript is
`011` whatever fields are held. -/
theorem late_steps (ref : Refines (Sum.inl (α := Option (Fin 3))) N (model 3 accept))
    (after : ∀ (i : Fin 3) (k : ν), N.rank (.inl (some i)) < N.rank (.inr k))
    (Z : ν → Prop) (i : Fin 3) :
    N.solve echo (late N Z) (.inl (some i)) = ![false, true, true] i := by
  let e : Fin 3 → Option Bool := fun i => if i = 1 then some true else none
  have same := N.hold echo (extend (force e)) (late N Z)
    (fun k => N.rank k ≤ N.rank (.inl (some i))) (fun a b h l => l.le.trans h)
    (by
      rintro ((_ | j) | k) h
      · exact .inl rfl
      · exact .inl rfl
      · exact absurd h (not_le.mpr (after i k))) (.inl (some i)) le_rfl
  rw [same, steps_run ref, old_run]
  fin_cases i <;> rfl

/-- If all added fields come after the steps, one of the first two steps is an original cause. -/
theorem original (ref : Refines (Sum.inl (α := Option (Fin 3))) N (model 3 accept))
    (after : ∀ (i : Fin 3) (k : ν), N.rank (.inl (some i)) < N.rank (.inr k)) :
    ∃ i : Fin 3, i ≠ 2 ∧
      Version.original.Cause N echo (fun k => k = .inl (some i)) (.inl none) := by
  classical
  have failure : N.actual echo (.inl none) = false := recorded_result ref legal
  have start (i : Fin 3) : N.actual echo (.inl (some i)) = false := recorded_step ref legal i
  by_cases rescue : ∃ Z : ν → Prop, N.solve echo (late N Z) (.inl none) = true
  · obtain ⟨Z, win⟩ := rescue
    refine ⟨1, by decide, (Version.single (by intro h; cases h)).mpr
      (Version.of_modified _ ⟨late N Z, ?_, ?_⟩)⟩
    · rintro ((_ | i) | k)
      · exact .inr (.inl rfl)
      · by_cases h : i = 1
        · exact .inl (by rw [h])
        · exact .inr (.inl (ite_eq_right h))
      · by_cases h : Z k
        · exact .inr (.inr (ite_eq_left h))
        · exact .inr (.inl (ite_eq_right h))
    · change N.solve echo (late N Z) (.inl none) ≠ N.actual echo (.inl none)
      rw [win, failure]
      exact Bool.false_ne_true.symm
  · refine ⟨0, by decide, (Version.single (by intro h; cases h)).mpr ?_⟩
    let w : Act (Sum.elim (Value Bool (T := 3)) W)
      | .inl none => none
      | .inl (some i) => if i = 0 then none else some true
      | .inr _ => none
    have others : ∀ k, k = .inl (some 0) ∨ k = .inl none → w k = none := by
      rintro _ (rfl | rfl) <;> rfl
    let c : (k : Option (Fin 3) ⊕ ν) → Sum.elim (Value Bool (T := 3)) W k
      | .inl none => false
      | .inl (some _) => true
      | .inr k => N.actual echo (.inr k)
    refine ⟨w, others, ⟨c, ?_⟩, fun Z => ?_⟩
    · have eq : setGroup (fun k => k = .inl (some 0)) c w =
          extend (force fun _ => some true) := by
        funext k
        rcases k with (_ | i) | k
        · exact ite_eq_right (by intro h; cases h)
        · by_cases h : i = 0
          · subst h
            exact ite_eq_left rfl
          · refine (ite_eq_right (by intro e; exact h (by simpa using e))).trans ?_
            exact ite_eq_right h
        · exact ite_eq_right (by intro h; cases h)
      rw [eq, steps_run ref, old_run, failure]
      exact Bool.false_ne_true.symm
    · let r := reset N echo (fun k => k = .inl (some 0)) w (fun _ => True) Z
      change N.solve echo r (.inl none) = N.actual echo (.inl none)
      by_cases out : Z (.inl none)
      · exact N.solve_set (reset_back (by intro h; cases h) rfl out)
      let E : ν → Prop := fun k => Z (.inr k)
      have low : N.solve echo (late N E) (.inl none) = false :=
        Bool.eq_false_of_not_eq_true fun h => rescue ⟨E, h⟩
      rw [failure, ← low]
      apply N.hold echo (late N E) r (fun _ => True) (fun _ _ _ _ => trivial) _ _ trivial
      rintro ((_ | i) | k) _
      · exact .inl (reset_free (by intro h; cases h) rfl out)
      · have value := late_steps ref after E i
        right
        rw [value]
        by_cases h : i = 0
        · subst h
          exact (reset_group (C := fun k => k = .inl (some 0)) rfl).trans (congrArg some (start 0))
        · refine (reset_set (v := true) (by intro e; exact h (by simpa using e))
            (ite_eq_right h) trivial).trans ?_
          fin_cases i
          · exact absurd rfl h
          · rfl
          · rfl
      · left
        by_cases h : Z (.inr k)
        · exact (reset_back (by intro h; cases h) rfl h).trans (ite_eq_left h).symm
        · exact (reset_free (by intro h; cases h) rfl h).trans (ite_eq_right h).symm

end Late

/-- Arbitrarily many fields after the last step do not give the list of the last step alone. -/
theorem late_fields : LateFields :=
  ⟨Late.rows, Late.observed, rfl, Late.legal_iff, Late.closed, fun _ ref after =>
    Late.original ref after⟩

end WhichStep.Joint
