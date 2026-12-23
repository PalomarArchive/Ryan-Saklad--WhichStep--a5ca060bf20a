module

public import WhichStep.Joint.ToolReplay
public import WhichStep.Replay.QuickBound

/-! # Worked example, part I. What the reruns leave open

The request A, tool certificate B and usable result C are fair bits, and the run is all zeros. So
every token of the run had probability one half. Success means B and C.

One backward pass gives the interval for the blame of each edit. It is `[0, 1]` for the edit of A
and for the edit of B. Editing C alone never helps, so its interval is the single point `0`.
-/

@[expose] public section

namespace WhichStep.Joint.Tool

open Basic.Probability Basic.Sequence
open Replay

/-- Every token of the run had probability one half. -/
theorem taken_half {r : ℕ} (hr : r < 3) : taken kernel failed r = 1 / 2 := by
  rw [taken, dite_eq_left hr]
  rfl

/-- If the edited run needs `n` more ones, the least chance is `0` and the greatest is `1`. -/
private theorem ends (h : List Bool) (n : ℕ) (pos : 0 < n) (fits : h.length + n = 3)
    (out : ∀ w : List Bool, w.length = n → score (h ++ w) = if w.all id then 1 else 0) :
    worst kernel (taken kernel failed) score n h = 0 ∧
      best kernel (taken kernel failed) score n h = 1 := by
  have row (w : List Bool) : kernel (h ++ w) = bernoulliVec (1 / 2) := by
    funext b
    cases b <;> norm_num [kernel, bernoulliVec_apply_true, bernoulliVec_apply_false]
  obtain ⟨-, low, high⟩ := pass_of_stages (p := fun _ => 1 / 2)
    (fun r => ⟨taken_pos observed r, taken_le_one rows failed r⟩) (fun _ => by norm_num)
    (fun w _ => row w) out
  have level (i : ℕ) (hi : i ∈ Finset.range n) :
      taken kernel failed (h.length + i) = 1 / 2 :=
    taken_half (by have := Finset.mem_range.mp hi; omega)
  rw [low, high]
  constructor
  · exact Finset.prod_eq_zero (Finset.mem_range.mpr pos)
      (by rw [level 0 (Finset.mem_range.mpr pos)]; norm_num)
  · exact Finset.prod_eq_one fun i hi => by rw [level i hi]; norm_num

/-- **The intervals of the worked example.** Every token of the run had probability one half. The
blame of A and the blame of B can each be any number in `[0, 1]`, as far as reruns tell. The blame
of C is `0`. -/
theorem tool_intervals :
    (∀ r : Fin 3, kernel (before [] failed r) (failed r) = 1 / 2) ∧
    (worstBlame kernel score failed 0 true = 0 ∧ bestBlame kernel score failed 0 true = 1) ∧
    (worstBlame kernel score failed 1 true = 0 ∧ bestBlame kernel score failed 1 true = 1) ∧
    (worstBlame kernel score failed 2 true = 0 ∧ bestBlame kernel score failed 2 true = 0) := by
  refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
  · refine ends [true] 2 two_pos rfl fun w hw => ?_
    obtain ⟨b, c, rfl⟩ := List.length_eq_two.mp hw
    simp [score, success]
  · refine ends [false, true] 1 one_pos rfl fun w hw => ?_
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hw
    simp [score, success]
  · have fails : score [false, false, true] = 0 := by simp [score, success]
    exact ⟨fails, fails⟩

end WhichStep.Joint.Tool
