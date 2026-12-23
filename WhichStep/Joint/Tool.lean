module

public import WhichStep.Joint.Edits
public import WhichStep.Joint.ToolLogged

/-! # The two ambiguities affect the same step of the same observed run -/

@[expose] public section

namespace WhichStep.Joint.Tool

open Basic.Sequence Structural

/-- In the unrefined model the request has singleton verdict exactly when
the sampler complements the later draws. This holds at every compatible tape
of the observed run, in every version. -/
theorem request_verdict (v : Version) (flip : Bool) (w : Fin 3 → Bool)
    (run : rollout (sample flip) [] 3 w = failed) :
    v.Cause flat (response (sample flip) w) (fun k => k = A) Y ↔ flip = true := by
  cases flip with
  | false =>
    rw [same_context w run]
    exact iff_of_false (fun h => request_spared v ⟨_, h, rfl⟩) Bool.false_ne_true
  | true =>
    refine ⟨fun _ => rfl, fun _ =>
      (Version.single (show A ≠ Y by decide)).mpr (v.of_modified ?_)⟩
    let u := response (sample true) w
    have actual_zero : flat.actual u = assign success failed := by
      rw [← run]
      apply solution _ _ _ rfl
      intro i
      have law := (rollout_eq_iff (sample true) [] 3 w _).mp rfl i
      unfold u
      rw [response_at]
      exact law.symm
    refine ⟨edit 0 true, ?_, ?_⟩
    · rintro (_ | i)
      · exact .inr (.inl rfl)
      by_cases eq : i = 0
      · exact .inl (by rw [eq])
      · exact .inr (.inl (by rw [edit]; erw [ite_eq_right eq]))
    · change flat.solve u (edit 0 true) Y ≠ flat.actual u Y
      rw [actual_zero]
      unfold u
      rw [solve_edit, show (0 : Fin 3).val = 0 by rfl, (tape true w run).2]
      exact Bool.false_ne_true.symm

/-- A fixed compatible sampler and the very same response table. The fine
description names the request and the result. The flat description names
the certificate and result, together or separately depending on the version. -/
theorem tool_logging (w : Fin 3 → Bool) (run : rollout (sample false) [] 3 w = failed)
    (v : Version) (D : Step → Prop) :
    let u := response (sample false) w
    Refines (Sum.inl (α := Step)) logged flat ∧
    (v.Cause flat u D Y ↔
      match v with
      | .modified => D = fun i => i = B ∨ i = C
      | _ => (D = fun k => k = B) ∨ (D = fun k => k = C)) ∧
    (v.Cause logged u (old D) (.inl Y) ↔ (D = fun k => k = A) ∨ (D = fun k => k = C)) := by
  rw [same_context w run]
  refine ⟨same_predictions, ?_, logged_causes v D⟩
  cases v with
  | modified => exact flat_modified D
  | original => exact flat_older .original (by intro h; cases h) D
  | updated => exact flat_older .updated (by intro h; cases h) D

end WhichStep.Joint.Tool
