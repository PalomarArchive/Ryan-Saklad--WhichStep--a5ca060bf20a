module

public import WhichStep.Joint.ToolFlat
public import WhichStep.Structural.UpdatedRange

/-! # Worked example, part III. Recording the intervenable rejection gate

Request A or result C triggers review. Review rejects if the certificate B or
the usable result C is missing. Success means review was triggered and did
not reject. With no intervention on the gate the two descriptions are equal,
for every possible response table and every intervention on the old variables.
-/

@[expose] public section

namespace WhichStep.Joint.Tool

open Structural

abbrev Field := Step ⊕ Unit
abbrev Extended := Sum.elim Values (fun _ : Unit => Bool)
abbrev L : Field := .inr ()

def rejection (_ : Context) (x : (i : Step) → Values i) : Bool :=
  (x A || x C) && !(x B && x C)

def decision (_ : Context) (x : (i : Step) → Values i) (l : Bool) : Values Y :=
  (x A || x C) && !l

noncomputable abbrev logged := addOne flat Y rejection decision

theorem compose (u : Context) (x : (i : Step) → Values i) :
    decision u x (rejection u x) = flat.eqn u Y (fun i _ => x i) := by
  change ((x A || x C) && !((x A || x C) && !(x B && x C))) = (x B && x C)
  generalize (x A : Bool) = a
  generalize (x B : Bool) = b
  generalize (x C : Bool) = c
  cases a <;> cases b <;> cases c <;> rfl

/-- The agreement covers simultaneous interventions at arbitrary contexts,
including those which never occur on an ordinary rerun. -/
theorem same_predictions : Refines (Sum.inl (α := Step)) logged flat :=
  addOne_refines flat Y rejection decision compose

theorem logged_actual : logged.actual zeros (.inl Y) = false :=
  (same_predictions.actual zeros Y).trans flat_actual

theorem gate_actual : logged.actual zeros L = false := by
  have e := addOne_actual flat Y rejection decision zeros compose
  change logged.actual zeros L = rejection zeros (flat.actual zeros) at e
  unfold rejection at e
  rw [flat_step, flat_step, flat_step] at e
  exact e

def inputs (d : Act Extended) : Act Values := fun j => d (.inl j)

def trigger (d : Act Extended) : Bool := bit (inputs d) 0 || bit (inputs d) 2

theorem input_eval (d : Act Extended) (i : Fin 3) :
    logged.solve zeros d (.inl (some i)) = bit (inputs d) i := by
  cases e : d (.inl (some i)) with
  | none =>
    have h := addOne_other flat Y rejection decision zeros (i := some i) (by simp [Y]) e
    unfold bit inputs
    rw [e]
    exact h
  | some v =>
    unfold bit inputs
    rw [e]
    exact logged.solve_set e

theorem output_eval {d : Act Extended} (dy : d (.inl Y) = none) :
    logged.solve zeros d (.inl Y) = (trigger d && !logged.solve zeros d L) := by
  have e := addOne_outcome flat Y rejection decision zeros dy
  have early (i : Fin 3) : trunc flat zeros (olds logged zeros d) (flat.rank Y) (some i) =
      bit (inputs d) i :=
    (ite_eq_left (show flat.rank (some i) < flat.rank Y from i.isLt)).trans (input_eval d i)
  change logged.solve zeros d (.inl Y) = decision zeros
    (trunc flat zeros (olds logged zeros d) (flat.rank Y)) (logged.solve zeros d L) at e
  unfold decision at e
  rw [early 0, early 2] at e
  exact e

/-- Holding the rejection gate at its actual value witnesses both singleton
verdicts under modified HP, hence under all three versions. -/
theorem charged (v : Version) (i : Fin 3) (hi : i = 0 ∨ i = 2) :
    v.Cause logged zeros (fun j => j = .inl (some i)) (.inl Y) := by
  apply (Version.single (by simp [Y])).mpr
  apply v.of_modified
  let d : Act Extended
    | .inl none => none
    | .inl (some j) => if j = i then some true else none
    | .inr _ => some false
  refine ⟨d, ?_, ?_⟩
  · rintro ((_ | j) | _)
    · exact .inr (.inl rfl)
    · by_cases e : j = i
      · exact .inl (by rw [e])
      · exact .inr (.inl (by simp [d, e]))
    · exact .inr (.inr (congrArg some gate_actual.symm))
  · change logged.solve zeros d (.inl Y) ≠ logged.actual zeros (.inl Y)
    have gate : logged.solve zeros d L = false := logged.solve_set rfl
    have on : trigger d = true := by
      rcases hi with rfl | rfl <;> rfl
    rw [output_eval (d := d) rfl, gate, on, logged_actual]
    exact Bool.false_ne_true.symm

/-- B cannot be blamed alone even under the original definition. If the
changed run succeeds, review is triggered and the contingency cannot force
rejection. Reset B and restore the rejection gate. This still succeeds and
therefore violates AC2(b). -/
theorem certificate_spared (v : Version) :
    ¬ v.Cause logged zeros (fun j => j = .inl B) (.inl Y) := by
  intro cause
  obtain ⟨w, p⟩ := Version.to_original cause.2.1
  obtain ⟨c, changed⟩ := p.changes
  let D := fun j : Field => j = .inl B
  let d := setGroup D c w
  let r := reset logged zeros D w (fun _ => True) (fun j => j = L)
  have wy : w (.inl Y) = none := p.others _ (.inr rfl)
  have outside (j) (ne : j ≠ (.inl B : Field)) : d j = w j := ite_eq_right ne
  have steady (j) (ne : j ≠ (.inl B : Field)) (other : j ≠ L) : r j = w j := by
    unfold r reset
    rw [ite_eq_right (show ¬ D j from ne), ite_eq_right other, ite_eq_left trivial]
    split
    · exact ‹w j = none›.symm
    · rfl
  have dy := (outside _ (show (.inl Y : Field) ≠ .inl B by decide)).trans wy
  change logged.solve zeros d (.inl Y) ≠ logged.actual zeros (.inl Y) at changed
  rw [output_eval dy, logged_actual] at changed
  have on : trigger d = true := by
    cases e : trigger d
    · rw [e] at changed
      exact (changed rfl).elim
    · rfl
  have not_forced : w L ≠ some true := by
    intro sets
    have forced : logged.solve zeros d L = true :=
      logged.solve_set ((outside L (by decide)).trans sets)
    rw [forced, on] at changed
    exact changed rfl
  have restored : r L = some false := by
    cases e : w L with
    | none =>
      have q : r L = some (logged.actual zeros L) :=
        reset_back (show ¬ D L by simp [D, L]) e rfl
      rw [q, gate_actual]
      rfl
    | some b =>
      have q : r L = some b := reset_set (show ¬ D L by simp [D, L]) e trivial
      cases b with
      | false => exact q
      | true => exact (not_forced e).elim
  have still : trigger r = true := by
    rw [← on]
    unfold trigger bit inputs
    rw [steady (.inl A) (by decide) (by decide), steady (.inl C) (by decide) (by decide),
      outside (.inl A) (by decide), outside (.inl C) (by decide)]
  have safe : logged.solve zeros r (.inl Y) = logged.actual zeros (.inl Y) := p.safe _
  have ry : r (.inl Y) = none := (steady _ (by decide) (by decide)).trans wy
  rw [output_eval ry, logged.solve_set restored, still, logged_actual] at safe
  exact Bool.false_ne_true safe.symm

/-- Complete old-only families in the more detailed model. -/
theorem logged_causes (v : Version) (D : Step → Prop) :
    v.Cause logged zeros (old D) (.inl Y) ↔ (D = fun k => k = A) ∨ (D = fun k => k = C) := by
  have a := charged v 0 (.inl rfl)
  have c := charged v 2 (.inr rfl)
  constructor
  · intro h
    by_cases da : D A
    · exact .inl (old_single.mp (h.alone ⟨_, da, rfl⟩ a.2.1))
    by_cases dc : D C
    · exact .inr (old_single.mp (h.alone ⟨_, dc, rfl⟩ c.2.1))
    have only (k) (dk : D k) : k = B := by
      cases k with
      | none => exact (h.1 ⟨_, dk, rfl⟩).elim
      | some i =>
        fin_cases i
        · exact (da dk).elim
        · rfl
        · exact (dc dk).elim
    obtain ⟨_, ⟨j, dj, rfl⟩, _⟩ := Version.member h.2.1 h.1
    have e : D = fun k => k = B := by
      funext k
      exact propext ⟨only k, fun kb => (kb.trans (only j dj).symm).symm ▸ dj⟩
    rw [old_single.mpr e] at h
    exact (certificate_spared v h).elim
  · rintro (e | e)
    · rw [old_single.mpr e]
      exact a
    · rw [old_single.mpr e]
      exact c

end WhichStep.Joint.Tool
