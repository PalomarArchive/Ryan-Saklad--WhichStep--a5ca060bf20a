module

public import WhichStep.Joint.FieldModel

/-! # Restoring one edit while leaving the outcome free

For the updated definition it suffices to retain the edited step and the
Boolean flag from the contingency. The original test keeps the entire
contingency, which is enough when the table always repeats the recording.
-/

@[expose] public section

namespace WhichStep.Joint.Field

open Structural Basic.Sequence
open Replay (length_before_nil)

variable {V : Type} {T : ℕ} {K : TokenKernel V} {g : List V → Bool}
    {s : Fin T → V} {u : List V → V} {B : Finset (Fin T)}

local notation "N" => build s g u B

variable {C : Index T → Prop} {w : Act (Values T V)} {i : Fin T} {full : Prop}

/-- Keep all contingent settings for the original definition, or just the
selected step and the flag for the updated one. -/
def keep (full : Prop) (i : Fin T) : Index T → Prop :=
  fun k => full ∨ k = step i ∨ k = flag

/-- The only extra field to restore is the flag. In particular the outcome
is never restored in this test. -/
noncomputable def restore (s : Fin T → V) (g : List V → Bool) (u : List V → V)
    (B : Finset (Fin T)) (C : Index T → Prop) (w : Act (Values T V)) (full : Prop)
    (i : Fin T) := reset (build s g u B) u C w (keep full i) (fun k => k = flag)

local notation "R" => restore s g u B C w full i

theorem earlier (part : ¬ full) (k : Index T) (lt : (N).rank k < (N).rank (step i)) :
    R k = none ∨ R k = some ((N).actual u k) := by
  have nf : k ≠ flag := by
    rintro rfl
    exact i.isLt.asymm lt
  by_cases mem : C k
  · exact .inr (reset_group mem)
  left
  cases hw : w k with
  | none => exact reset_free mem hw nf
  | some b =>
    apply reset_unset mem hw
    rintro (h | eq | eq)
    · exact part h
    · exact lt.ne (by rw [eq])
    · exact nf eq

variable [Inhabited V]

theorem natural (valid : Legal K s u)
    (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g))
    (same : full → Repeats s u) :
    u (before [] (transcript N u R) i) = s i := by
  by_cases b : full
  · exact same b i _ (length_before_nil _ i)
  have prefix_agrees := (N).hold u (fun _ => none) R (fun k => (N).rank k < (N).rank (step i))
    (fun _ _ h l => l.trans h) (earlier b)
  apply Eq.trans _ (valid.factual i)
  apply congrArg u
  rw [← prior_history, ← prior_history]
  apply congrArg List.ofFn
  funext j
  let k : Fin T := ⟨j.val, j.isLt.trans i.isLt⟩
  exact (prefix_agrees (step k) j.isLt).trans (recorded_step ref valid k)

theorem low (valid : Legal K s u)
    (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g))
    {c : (j : Index T) → Values T V j}
    (before : (N).solve u (setGroup C c w) flag = false) :
    (N).solve u R flag = false := by
  have h := recorded_flag valid ref
  by_cases mem : C flag
  · exact ((N).solve_set (reset_group mem)).trans h
  cases hw : w flag with
  | none => exact ((N).solve_set (reset_back (Z := fun k => k = flag) mem hw rfl)).trans h
  | some b =>
    have hw' : setGroup C c w flag = some b := (ite_eq_right mem).trans hw
    have eq : b = false := ((N).solve_set hw').symm.trans before
    exact ((N).solve_set (reset_set mem hw (.inr (.inr rfl)))).trans eq

end WhichStep.Joint.Field
