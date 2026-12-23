module

public import Mathlib
public import WhichStep.Joint.RowLawStatement
public import WhichStep.Replay.RenamedTokens

/-! # Completing the kernel beyond the horizon

Assigning one fixed answer at all histories of length at least the horizon
preserves the attainable probabilities of table events.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability
open Replay
open scoped Finset Nat

/-! ### Rows that do not matter -/

/-- The kernel `K` with other rows at the histories of `T` or more tokens. There the token `v₀` is
certain. -/
noncomputable def completed {V : Type} [DecidableEq V] (K : TokenKernel V) (T : ℕ) (v₀ : V) :
    TokenKernel V :=
  fun h a => if h.length < T then K h a else if a = v₀ then 1 else 0

section Completed

variable {V : Type} [DecidableEq V] {K : TokenKernel V} {T : ℕ} (v₀ : V)

theorem completed_of_lt {h : List V} (lt : h.length < T) : completed K T v₀ h = K h :=
  funext fun _ => ite_eq_left lt

theorem completed_of_not_lt {h : List V} (ge : ¬ h.length < T) :
    completed K T v₀ h = fun a => if a = v₀ then 1 else 0 :=
  funext fun _ => ite_eq_right ge

theorem isRowStochastic_completed [Fintype V]
    (rows : ∀ h : List V, h.length < T → IsProbVec (K h)) :
    IsRowStochastic (completed K T v₀) := by
  intro h
  by_cases lt : h.length < T
  · rw [completed_of_lt v₀ lt]
    exact rows h lt
  · rw [completed_of_not_lt v₀ lt]
    refine ⟨fun a => ?_, by simp⟩
    change (0 : ℝ) ≤ if a = v₀ then 1 else 0
    split_ifs <;> norm_num

/-- The rows at complete histories have no effect on the probabilities. -/
theorem attainable_completed [Inhabited V] (s : Fin T → V) (P : (List V → V) → Prop) :
    attainable (completed K T v₀) s P = attainable K s P := by
  ext p
  constructor <;> rintro ⟨Ω, _, μ, f, _, sampler, rfl⟩
  · exact ⟨Ω, _, μ, f, ‹_›,
      (isSampler_congr (fun _ lt => completed_of_lt v₀ lt) f).mp sampler, rfl⟩
  · exact ⟨Ω, _, μ, f, ‹_›,
      (isSampler_congr (fun _ lt => completed_of_lt v₀ lt) f).mpr sampler, rfl⟩

end Completed

end WhichStep.Joint
