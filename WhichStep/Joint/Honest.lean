module

public import WhichStep.Joint.Controller
public import WhichStep.Joint.HonestUpper

/-! # Exact universal and possible passes under an honest grader

The same controller works for all groups and all tables at once. Its
intervention for a feasible transcript does not even depend on the table.
-/

@[expose] public section

namespace WhichStep.Joint

open Structural Basic.Sequence
open Classical

variable {V : Type} {T : ℕ} {K : TokenKernel V} {g : List V → Bool}
    {s x : Fin T → V} {u : List V → V} {C : Finset (Fin T)}

namespace Controller

noncomputable section

/-- Pay for the designated steps, hold other recorded values, and request
the specified token at every step by holding its field low. -/
def edit (s x : Fin T → V) (C : Finset (Fin T)) : Act (Fields T V)
  | .inl none => none
  | .inl (some i) => if i ∈ C ∨ x i = s i then some (x i) else none
  | .inr (i, a) => if a = x i then some false else none

def target (s x : Fin T → V) (g : List V → Bool) : (j : Index T V) → Fields T V j
  | .inl k => assign g x k
  | .inr (i, a) => if a = x i then false else decide (before [] x i ≠ before [] s i)

theorem realizes (walk : Route K s C x) :
    (build K s g true).solve u (edit s x C) = target s x g := by
  symm
  apply Model.solve_unique
  rintro ((_ | i) | ⟨i, a⟩)
  · rfl
  · by_cases paid : i ∈ C ∨ x i = s i
    · rw [edit, ite_eq_left paid]
      rfl
    obtain ⟨support, off⟩ := ((walk i).resolve_left (fun h => paid (.inl h))).resolve_left
      (fun h => paid (.inr h))
    rw [edit, ite_eq_right paid]
    let flags := fun a : V => if a = x i then false else decide (before [] x i ≠ before [] s i)
    have hi : ∀ b, b ≠ x i → flags b = true := fun b ne => by simp [flags, ne, off]
    have eq := select_token (a := u (before [] x i)) (flags := flags) off support
      (by simp [flags]) hi
    rw [← prior_history x] at eq
    exact eq.symm
  · by_cases take : a = x i
    · erw [target, edit, ite_eq_left take, ite_eq_left take]
      rfl
    · erw [target, edit, ite_eq_right take, ite_eq_right take, ← prior_history x]
      rfl

variable [Inhabited V]

theorem flag_low (valid : Legal K s u) (i : Fin T) (a : V) :
    (build K s g true).actual u (.inr (i, a)) = false := by
  have fact : transcript (build K s g true) u (fun _ => none) = s :=
    funext fun j => recorded_step (refines K s g true) valid j
  unfold Model.actual
  rw [flag_free rfl, fact]
  exact decide_eq_false (fun ne => ne rfl)

theorem legal_edit (valid : Legal K s u) : Budget (build K s g true) u (old (group C)) (edit s x C) := by
  rintro ((_ | i) | ⟨i, a⟩)
  · exact .inr (.inl rfl)
  · by_cases paid : i ∈ C
    · exact .inl ⟨some i, paid, rfl⟩
    by_cases held : x i = s i
    · refine .inr (.inr ?_)
      rw [edit, ite_eq_left (Or.inr held), recorded_step (refines K s g true) valid, held]
    · refine .inr (.inl ?_)
      simp [edit, paid, held]
  · by_cases take : a = x i
    · refine .inr (.inr ?_)
      rw [edit, ite_eq_left take, flag_low valid]
    · refine .inr (.inl ?_)
      rw [edit, ite_eq_right take]

theorem passes (valid : Legal K s u) (fail : g (List.ofFn s) = false)
    (walk : Route K s C x) (win : g (List.ofFn x) = true) :
    PassIn (build K s g true) C u := by
  refine ⟨edit s x C, legal_edit valid, ?_⟩
  change (build K s g true).solve u (edit s x C) (.inl none) ≠
    (build K s g true).actual u (.inl none)
  rw [realizes walk, recorded_result (refines K s g true) valid, fail]
  change g (List.ofFn x) ≠ false
  simp [win]

end

end Controller

/-- The joint sharp tests under a transcript-only grader. -/
theorem honest_passes : HonestPasses := by
  intro V _ _ _ T K hK s hs g fail
  refine ⟨fun C => ?_, ?_, ?_⟩
  · rw [← sure_pass hK hs fail, sure_iff hK]
    constructor
    · intro always v ok
      have pas := Controller.passive K s g
      have pass := (sure_iff hK s (PassIn (Controller.build K s g false) C)).mp
        (always _ _ _ pas.refines (Controller.honest K s g false)) v ok
      exact (pas.passes .modified v (group C) none).mp pass
    · intro all ν W N ref _
      rw [sure_iff hK]
      exact fun v ok => passes_persists (W := Sum.elim (Value V) W)
        (e := Sum.inl (α := Option (Fin T))) inl_inj N (model T g) ref v none (group C) (all v ok)
  · intro ν W N ref honest v ok C
    exact honest_upper hK hs fail ref honest ok
  · have ref := Controller.refines K s g true
    have honest := Controller.honest K s g true
    refine ⟨_, ref, honest, fun v ok C =>
      ⟨honest_upper hK hs fail ref honest ok, fun can => ?_⟩⟩
    obtain ⟨y, win, walk⟩ := (can_route hK hs fail).mp can
    exact Controller.passes ok fail walk win

end WhichStep.Joint
