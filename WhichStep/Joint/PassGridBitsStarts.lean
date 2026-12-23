module

public import WhichStep.Joint.PassEnvelopeThreeStatement
public import WhichStep.Joint.PassGridBitsScores

/-! # Computing the starts of a pass profile

Each candidate history is tested along its own prefixes, using only positivity of table
entries, the recorded transcript and the set of editable steps.
-/

@[expose] public section

namespace WhichStep.Joint.PassGridBits

open Replay

variable {A : AgentTable} {s : Fin A.steps → Fin A.tokens}

/-- Check the allowed extensions of one path, starting at depth `n`. -/
def path (A : AgentTable) (s : Fin A.steps → Fin A.tokens) (D : Finset (Fin A.steps))
    (n : ℕ) {m : ℕ} (x : Fin m → Fin A.tokens) : Bool :=
  decide (∀ i : Fin A.steps, n ≤ i.val → ∀ lt : i.val < m,
    i ∈ D ∨ x ⟨i, lt⟩ = s i ∨ supported A s i ((List.ofFn x).take i) (x ⟨i, lt⟩))

/-- Compute the incoming histories for a profile, including the empty set for an
unreachable initial prefix. -/
def starts (A : AgentTable) (s : Fin A.steps → Fin A.tokens) (D : Finset (Fin A.steps))
    (r u : Fin A.steps) (h : Fin r → Fin A.tokens) (b : Fin A.tokens) :
    Finset (Fin u → Fin A.tokens) :=
  if path A s D 0 h then
    let tokens := if r ∈ D then (Finset.univ : Finset (Fin A.tokens)) else {s r, b}
    let B := tokens.image fun a => Fin.snoc h a
    Finset.univ.filter fun y => r.val + 1 ≤ u.val ∧
      (∃ x ∈ B, ∀ (i : Fin (r.val + 1)) (hi : i.val < u.val), y ⟨i, hi⟩ = x i) ∧
      path A s D (r.val + 1) y
  else ∅

variable (run : IsFailedRun A s) (c : Fin A.tokens)

local notation "K" => completed A.kernel A.steps c

include run in
private theorem path_iff (D : Finset (Fin A.steps)) (n : ℕ) {m : ℕ}
    (x : Fin m → Fin A.tokens) :
    path A s D n x ↔ ∀ i : Fin A.steps, n ≤ i.val → ∀ lt : i.val < m,
      i ∈ D ∨ x ⟨i, lt⟩ = s i ∨ Allowed K s ((List.ofFn x).take i) (x ⟨i, lt⟩) := by
  rw [path, decide_eq_true_eq]
  refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun lt =>
    or_congr_right (or_congr_right ?_)
  exact supported_iff run c i (by simp [List.length_take, lt.le]) _

include run in
/-- Integer path tests give exactly the starts in the maximum defining the pass profile. -/
theorem starts_eq (D : Finset (Fin A.steps)) (r u : Fin A.steps)
    (h : Fin r → Fin A.tokens) (b : Fin A.tokens) :
    starts A s D r u h b = profileStarts K s D r u h b := by
  classical
  have first : path A s D 0 h ↔ h ∈ allStarts K s D r := by
    simp [path_iff run c, allStarts]
  unfold starts profileStarts
  by_cases ok : path A s D 0 h
  · simp only [ite_eq_left ok, ite_eq_left (first.mp ok), nextStarts, Finset.singleton_biUnion,
      nextTokens, propagate]
    ext y
    by_cases mem : r ∈ D <;> simp [path_iff run c, mem]
  · simp only [ite_eq_right ok, ite_eq_right (first.not.mp ok)]

end WhichStep.Joint.PassGridBits
