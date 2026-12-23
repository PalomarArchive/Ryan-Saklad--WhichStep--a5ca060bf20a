module

public import WhichStep.Parents.GroupedBacktrackState
public import WhichStep.Parents.GroupedDesign
public import WhichStep.Parents.GroupedSplit

/-! # Backtracking bisection as an adaptive query tree

Three reads test the two endpoints and a midpoint. The answer at the midpoint can be
ignored when popping or copying a pair. At depth `b+e+1` the pair is certified. The
accounting bounds show that this depth is reached without emptying the list of pairs.
-/

@[expose] public section

namespace WhichStep.Parents.Backtrack

open Finset Basic.Sequence

section Ask

variable {Q Y O : Type*} {f : Q → Y} {out : O} {k T : ℕ}

private theorem ask_ok (q : Q) (t : Y → QueryTree Q Y O)
    (h : ∀ y k', k' ≤ k → (k' = k → y = f q) → ReadGuarantee f out (t y) k' T) :
    ReadGuarantee f out (.ask q t) k (T + 1) := by
  rw [ReadGuarantee, Nat.add_sub_cancel]
  refine ⟨Nat.succ_pos _, h _ _ le_rfl (fun _ => rfl), fun y _ pos => ?_⟩
  exact h y _ (by omega) (fun _ => by omega)

private theorem three_ok (p q r : Q) (t : Y → Y → Y → QueryTree Q Y O)
    (h : ∀ a b c k', k' ≤ k → (k' = k → a = f p ∧ b = f q ∧ c = f r) →
      ReadGuarantee f out (t a b c) k' T) :
    ReadGuarantee f out (.ask p fun a => .ask q fun b => .ask r fun c => t a b c)
      k (T + 3) := by
  apply ask_ok
  intro a i le₁ h₁
  apply ask_ok
  intro b j le₂ h₂
  apply ask_ok
  intro c l le₃ h₃
  exact h a b c l (by omega) fun _ => ⟨h₁ (by omega), h₂ (by omega), h₃ (by omega)⟩

end Ask

variable {I Y : Type*} [Fintype I] [DecidableEq I] [DecidableEq Y]

/-- Bisection with a limit of `n` operations. Reaching the last level calls `next` with
one more coordinate. The fallback for an empty list is unreachable under the guarantee. -/
noncomputable def walk (b e : ℕ) (R : Finset I)
    (next : Finset I → QueryTree (I → Bool) Y (Finset I)) :
    ℕ → List (Frame I) → QueryTree (I → Bool) Y (Finset I)
  | _, [] => .done R
  | 0, (_, z) :: _ => next (R ∪ univ.filter fun i => z.1 i ≠ z.2 i)
  | n+1, (d, z) :: st =>
    if b + e + 1 ≤ d then next (R ∪ univ.filter fun i => z.1 i ≠ z.2 i)
    else .ask z.1 fun a => .ask z.2 fun c => .ask (probeMid b d z) fun m =>
      if a = c then walk b e R next n st
      else walk b e R next n ((d+1, probeHalf b d z (decide (m = a))) :: (d, z) :: st)

variable {f : (I → Bool) → Y} {R S : Finset I} {k n T b e d : ℕ}
  {next : Finset I → QueryTree (I → Bool) Y (Finset I)}
  {z : Pair I} {st : List (Frame I)}

private theorem finish (h : Ready f R b e ((d, z) :: st))
    (credit : Credit f b e n k ((d, z) :: st)) (deep : b + e + 1 ≤ d)
    (go : ∀ i, i ∉ R → Pivotal f i → ReadGuarantee f S (next (insert i R)) k T) :
    ReadGuarantee f S (next (R ∪ univ.filter fun i => z.1 i ≠ z.2 i)) k T := by
  rw [Ready] at h
  obtain ⟨_, copied, near, agr, _⟩ := h
  have diff : f z.1 ≠ f z.2 := by
    intro eq
    have many := copied eq
    have bound := credit.few
    rw [bad_cons] at bound
    omega
  rw [Nat.sub_eq_zero_of_le (by omega : b ≤ d), pow_zero] at near
  obtain ⟨i, fresh, pivot, eq⟩ := probeFound f near agr diff
  rw [eq]
  exact go i fresh pivot

/-- The extra reads suffice to find a true pivotal coordinate outside `R` and run
any continuation that is correct for the remaining errors. -/
theorem walk_ok (h : Ready f R b e st) (credit : Credit f b e n k st)
    (go : ∀ i, i ∉ R → Pivotal f i → ∀ j ≤ k,
      ReadGuarantee f S (next (insert i R)) j T) :
    ReadGuarantee f S (walk b e R next n st) k (3 * n + T) := by
  induction n generalizing st k with
  | zero =>
    cases st with
    | nil => have := credit.good; simp at this
    | cons p st =>
      obtain ⟨d, z⟩ := p
      have deep : b + e + 1 ≤ d := by
        have le := credit.steps
        rw [Ready] at h
        rw [List.length_cons] at le
        omega
      rw [walk, Nat.mul_zero, Nat.zero_add]
      exact finish h credit deep (fun i hi hp => go i hi hp k le_rfl)
  | succ n ih =>
    cases st with
    | nil => have := credit.good; simp at this
    | cons p st =>
      obtain ⟨d, z⟩ := p
      rw [walk]
      split
      · next deep =>
        exact (finish h credit deep (fun i hi hp => go i hi hp k le_rfl)).mono (by omega)
      · rw [show 3 * (n + 1) + T = 3 * n + T + 3 by omega]
        apply three_ok
        intro a c m j le honest
        have go' := fun i hi hp l (hl : l ≤ j) => go i hi hp l (hl.trans le)
        split
        · next eq =>
          rw [Ready] at h
          exact ih h.2.2.2.2 (credit.pop le (fun same => by
            obtain ⟨rfl, rfl, _⟩ := honest same
            exact eq)) go'
        · next ne =>
          have data := h
          rw [Ready] at data
          obtain ⟨near, agr, same, good⟩ :=
            probeHalf_ok f data.2.2.1 data.2.2.2.1 (decide (m = a))
          exact ih (h.push near agr same) (credit.push le (fun eq => by
            obtain ⟨rfl, rfl, rfl⟩ := honest eq
            exact good ne rfl)) go'

end WhichStep.Parents.Backtrack
