module

public import WhichStep.Joint.MixedPath

/-! # One or more Boolean switches between two response tables -/

@[expose] public section

namespace WhichStep.Joint.Mixed.Switch

open Basic.Sequence Structural
open Replay (length_before_nil)

variable {V : Type} {T m : ℕ} {K : TokenKernel V} {g : List V → Bool} {u w : List V → V}

abbrev Index (T m : ℕ) := Option (Fin T) ⊕ Fin (m+1)
abbrev Values (T m : ℕ) (V : Type) : Index T m → Type :=
  Sum.elim (Value V) (fun _ => Bool)

def level : Index T m → ℕ
  | .inl (some i) => i.val + 1
  | .inl none => T + 1
  | .inr _ => 0

open Classical in
/-- The free steps switch to `w` only when all `m+1` added bits are on.
Each bit is false in every factual context. The grade is unchanged. -/
noncomputable def build (T m : ℕ) (g : List V → Bool) (w : List V → V) :
    Model (List V → V) (Index T m) (Values T m V) where
  rank := level
  eqn u
    | .inl (some i) => fun z =>
        let h := List.ofFn fun j : Fin i.val =>
          (z (.inl (some ⟨j.val, j.isLt.trans i.isLt⟩)) (Nat.succ_lt_succ j.isLt) : V)
        if ∀ a, (z (.inr a) (Nat.zero_lt_succ i.val) : Bool) = true then w h else u h
    | .inl none => fun z =>
        g (List.ofFn fun i : Fin T => z (.inl (some i)) (Nat.succ_lt_succ i.isLt))
    | .inr _ => fun _ => false

local notation "N" => build T m g w

def On (d : Act (Values T m V)) : Prop := ∀ a, d (.inr a) = some true

theorem bit_eq (d : Act (Values T m V)) (a : Fin (m+1)) :
    (N).solve u d (.inr a) = true ↔ d (.inr a) = some true := by
  rw [Model.solve]
  change (d (.inr a)).getD false = true ↔ _
  cases hx : d (.inr a) with
  | none => simp
  | some b =>
    change b = true ↔ some b = some true
    exact ⟨congrArg some, Option.some.inj⟩

open Classical in
theorem step_eq (u : List V → V) (d : Act (Values T m V)) (i : Fin T) :
    (N).solve u d (.inl (some i)) = (d (.inl (some i))).getD
      ((if On d then w else u) (before [] (transcript N u d) i)) := by
  rw [Model.solve, ← prior_history]
  have eq : (∀ a, (N).solve u d (.inr a) = true) ↔ On d :=
    forall_congr' fun a => bit_eq d a
  let h := List.ofFn fun j : Fin i.val => transcript N u d ⟨j.val, j.isLt.trans i.isLt⟩
  change (d (.inl (some i))).getD
    (if ∀ a, (N).solve u d (.inr a) = true then w h else u h) = _
  by_cases on : On d
  · erw [ite_eq_left (eq.mpr on), ite_eq_left on]
  · erw [ite_eq_right (mt eq.mp on), ite_eq_right on]

theorem grade (d : Act (Values T m V)) (out : d (.inl none) = none) :
    (N).solve u d (.inl none) = g (List.ofFn (transcript N u d)) := by
  rw [Model.solve_free _ out]
  rfl

theorem refines : Refines (Sum.inl (α := Option (Fin T))) N (model T g) := by
  intro v d D lift i
  let x : (j : Option (Fin T)) → Value V j := fun j => (N).solve v D (.inl j)
  suffices same : x = (model T g).solve v d from congrFun same i
  have off : ¬ On D := by
    intro active
    have dark := lift.2 (.inr 0) (by intro j h; cases h)
    cases dark.symm.trans (active 0)
  apply Model.solve_unique
  rintro (_ | j)
  · cases out : d none with
    | some b => exact (N).solve_set ((lift.1 none).trans out)
    | none => exact grade D ((lift.1 none).trans out)
  · have t := step_eq (g := g) (w := w) v D j
    rw [ite_eq_right off, ← prior_history] at t
    rw [← lift.1]
    exact t

open Classical in
theorem honest (support : SupportedTable K T w) : Honest K g N := by
  intro u valid d
  refine ⟨grade d, ?_⟩
  intro i free
  have h : (before [] (transcript N u d) i).length < T :=
    (length_before_nil _ i).trans_lt i.isLt
  have t := step_eq (g := g) (w := w) u d i
  rw [free] at t
  change transcript N u d i = (if On d then w else u) (before [] (transcript N u d) i) at t
  nth_rw 1 [t]
  split
  · exact support _ h
  · exact valid _ h

open Classical in
theorem responds (d : Act (Values T m V)) :
    Follows N u d (if On d then w else u) := by
  intro e _ same i free
  have eq : On e ↔ On d := forall_congr' fun a => by rw [same a]
  have t := step_eq (g := g) (w := w) u e i
  erw [free, ite_congr (propext eq) (fun _ => rfl) (fun _ => rfl)] at t
  exact t

end WhichStep.Joint.Mixed.Switch
