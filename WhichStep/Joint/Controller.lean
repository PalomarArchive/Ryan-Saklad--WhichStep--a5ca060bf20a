module

public import WhichStep.Joint.HonestStatement
public import WhichStep.Joint.Passive
public import WhichStep.Joint.Structure

/-! # A single refinement attaining every feasible transcript

At step i there is one new Boolean field per token. All its fields signal
whether the prefix differs from the record. Off the record only, holding one
of these fields low requests the corresponding token, if supported. Even an
arbitrary intervention on the fields cannot force an unsupported free step.
-/

@[expose] public section

namespace WhichStep.Joint.Controller

open Structural Basic.Sequence
open Replay (length_before_nil)
open Classical

noncomputable section

variable {V : Type} {T : ℕ} {K : TokenKernel V} {g : List V → Bool}
    {s : Fin T → V} {u : List V → V}

abbrev Index (T : ℕ) (V : Type) := Option (Fin T) ⊕ Fin T × V
abbrev Fields (T : ℕ) (V : Type) : Index T V → Type :=
  Sum.elim (Value V) (fun _ => Bool)

/-- A held field only works away from the record and on a supported value. -/
def request (K : TokenKernel V) (s : Fin T → V) (on : Bool) (i : Fin T)
    (h : List V) (flags : V → Bool) (a : V) : Prop :=
  on = true ∧ h ≠ before [] s i ∧ flags a = false ∧ 0 < K h a

def select (K : TokenKernel V) (s : Fin T → V) (on : Bool) (i : Fin T)
    (h : List V) (flags : V → Bool) (fallback : V) : V :=
  if hit : ∃ a, request K s on i h flags a then hit.choose else fallback

variable {on : Bool} {i : Fin T} {h : List V} {flags : V → Bool} {a : V}

theorem select_supported (ok : 0 < K h a) : 0 < K h (select K s on i h flags a) := by
  unfold select
  split
  · rename_i hit
    exact hit.choose_spec.2.2.2
  · exact ok

theorem select_default (quiet : on = false ∨
    (h ≠ before [] s i → ∀ b, flags b = true)) : select K s on i h flags a = a := by
  refine dite_eq_right ?_
  rintro ⟨b, enabled, off, lo, _⟩
  rcases quiet with disabled | hi
  · exact Bool.false_ne_true (disabled.symm.trans enabled)
  · exact Bool.false_ne_true (lo.symm.trans (hi off b))

theorem select_token {b : V} (off : h ≠ before [] s i) (ok : 0 < K h b)
    (lo : flags b = false) (hi : ∀ c, c ≠ b → flags c = true) :
    select K s true i h flags a = b := by
  have hit : ∃ c, request K s true i h flags c := ⟨b, rfl, off, lo, ok⟩
  rw [select, dite_eq_left hit]
  by_contra ne
  exact Bool.false_ne_true (hit.choose_spec.2.2.1.symm.trans (hi _ ne))

def level : Index T V → ℕ
  | .inl none => 2 * T
  | .inl (some j) => 2 * j.val + 1
  | .inr (j, _) => 2 * j.val

/-- The enabled controller and the passive negative control share the
same fields, order and natural answers. -/
def build (K : TokenKernel V) (s : Fin T → V) (g : List V → Bool) (on : Bool) :
    Model (List V → V) (Index T V) (Fields T V) where
  rank := level
  eqn u
    | .inl none => fun x => g (List.ofFn fun j : Fin T =>
        x (.inl (some j)) (by simp only [level]; omega))
    | .inl (some j) => fun x =>
        let h : List V := List.ofFn fun k : Fin j.val =>
          x (.inl (some ⟨k.val, k.isLt.trans j.isLt⟩)) (by simp only [level]; omega)
        select K s on j h (fun b => x (.inr (j, b)) (by simp only [level]; omega)) (u h)
    | .inr (j, _) => fun x =>
        let h : List V := List.ofFn fun k : Fin j.val =>
          x (.inl (some ⟨k.val, k.isLt.trans j.isLt⟩)) (by simp only [level]; omega)
        decide (h ≠ before [] s j)

variable {d : Act (Fields T V)}

theorem flag_free (free : d (.inr (i, a)) = none) :
    (build K s g on).solve u d (.inr (i, a)) =
      decide (before [] (transcript (build K s g on) u d) i ≠ before [] s i) := by
  rw [Model.solve_free _ free, ← prior_history (transcript _ _ _)]
  rfl

theorem step (d : Act (Fields T V)) (i : Fin T) :
    (build K s g on).solve u d (.inl (some i)) =
      (d (.inl (some i))).getD (select (V := V) K s on i
        (before [] (transcript (build K s g on) u d) i)
        (fun a => (build K s g on).solve u d (.inr (i, a)))
        (u (before [] (transcript (build K s g on) u d) i))) := by
  erw [Model.solve, ← prior_history]
  rfl

theorem honest (K : TokenKernel V) (s : Fin T → V) (g : List V → Bool) (on : Bool) :
    Honest K g (build K s g on) := by
  intro u ok d
  constructor
  · intro free
    rw [Model.solve_free _ free]
    rfl
  intro j free
  have eq := step (K := K) (s := s) (g := g) (on := on) (u := u) d j
  rw [free] at eq
  change 0 < K _ ((build K s g on).solve u d (.inl (some j)))
  rw [eq]
  exact select_supported (V := V) (ok _ ((length_before_nil (transcript (build K s g on) u d) j).trans_lt j.isLt))

/-- Project when all fields are free, or for *any* intervention in the
passive control. This is an equality even at unsupported tables. -/
theorem project (quiet : on = false ∨ ∀ j b, d (.inr (j, b)) = none) :
    (fun i => (build K s g on).solve u d (.inl i)) =
      (model T g).solve u (fun j => d (.inl j)) := by
  apply Model.solve_unique
  rintro (_ | j)
  · rw [Model.solve]
    rfl
  rw [step]
  have req : on = false ∨ (before [] (transcript (build K s g on) u d) j ≠ before [] s j →
      ∀ b, (build K s g on).solve u d (.inr (j, b)) = true) := by
    rcases quiet with disabled | free
    · exact Or.inl disabled
    right
    intro off b
    rw [flag_free (free j b)]
    exact decide_eq_true off
  erw [select_default req, ← prior_history]
  rfl

theorem refines (K : TokenKernel V) (s : Fin T → V) (g : List V → Bool) (on : Bool) :
    Refines (Sum.inl (α := Option (Fin T))) (build K s g on) (model T g) := by
  intro u d D lift i
  have free : ∀ j b, D (.inr (j, b)) = none :=
    fun j b => lift.2 _ (by intro k eq; cases eq)
  have p := project (K := K) (s := s) (g := g) (on := on) (u := u) (Or.inr free)
  rw [show (fun j => D (.inl j)) = d from funext lift.1] at p
  exact congrFun p i

theorem passive (K : TokenKernel V) (s : Fin T → V) (g : List V → Bool) :
    Passive (build K s g false) (model T g) := by
  intro u d j
  exact congrFun (project (K := K) (s := s) (g := g) (on := false)
    (u := u) (d := d) (Or.inl rfl)) j

end

end WhichStep.Joint.Controller
