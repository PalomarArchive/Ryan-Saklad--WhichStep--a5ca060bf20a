module

public import WhichStep.Parents.GroupedDesignStatement

/-! # Repeating an adaptive read until one answer occurs often enough

Each simulated read needs at most `e+1` true responses, plus one read for each error
that actually occurs. The bound therefore charges the extra `e` only once.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset Basic.Sequence

universe u v w

section Simulation

variable {Q : Type u} {Y : Type v} {O : Type w} {f : Q → Y} {out : O}

/-- A larger budget of reads preserves the same guarantee. -/
theorem ReadGuarantee.mono {tree : QueryTree Q Y O} {e T T' : ℕ}
    (h : ReadGuarantee f out tree e T) (le : T ≤ T') : ReadGuarantee f out tree e T' := by
  induction tree generalizing e T T' with
  | done => exact h
  | ask q next ih =>
    rw [ReadGuarantee] at h ⊢
    exact ⟨lt_of_lt_of_le h.1 le, ih _ h.2.1 (by omega),
      fun a ne pos => ih a (h.2.2 a ne pos) (by omega)⟩

variable [DecidableEq Y]

/-- Keep a count per reported answer. At the first count past `e` take that branch.
The fallback at zero remaining trials is never used on a legal path. -/
private def confirm (q : Q) (next : Y → QueryTree Q Y O) (e : ℕ) :
    ℕ → (Y → ℕ) → QueryTree Q Y O
  | 0, _ => .ask q next
  | n+1, c => .ask q fun y =>
    if e ≤ c y then next y else confirm q next e n (Function.update c y (c y + 1))

private theorem confirm_ok (q : Q) (next : Y → QueryTree Q Y O) (e t : ℕ)
    (go : ∀ b ≤ e, ReadGuarantee f out (next (f q)) b (t + b))
    (n b : ℕ) (c : Y → ℕ) (rem : b ≤ e) (trueCount : c (f q) ≤ e)
    (wrong : ∀ a, a ≠ f q → c a + b ≤ e) (fuel : e + 1 + b ≤ n + c (f q)) :
    ReadGuarantee f out (confirm q next e n c) b (t + e + 1 + b - c (f q)) := by
  induction n generalizing b c with
  | zero => omega
  | succ n ih =>
    rw [confirm, ReadGuarantee]
    refine ⟨by omega, ?_, ?_⟩
    · split
      · exact (go b rem).mono (by omega)
      · have good := ih b (Function.update c (f q) (c (f q) + 1)) rem
          (by simp; omega) (fun a ne => by simpa [ne] using wrong a ne) (by simp; omega)
        exact good.mono (by simp; omega)
    · intro a ne pos
      have h := wrong a ne
      rw [ite_eq_right (by omega)]
      have good := ih (b - 1) (Function.update c a (c a + 1)) (by omega)
        (by simp [Ne.symm ne, trueCount]) (by
          intro a' ne'
          have aux := wrong a' ne'
          by_cases eq : a' = a
          · subst a'; simp; omega
          · simp [eq]; omega) (by simp [Ne.symm ne]; omega)
      exact good.mono (by simp [Ne.symm ne]; omega)

private def safeTree (e : ℕ) : QueryTree Q Y O → QueryTree Q Y O
  | .done o => .done o
  | .ask q next => confirm q (fun a => safeTree e (next a)) e (2 * e + 1) (fun _ => 0)

private theorem safeTree_ok (tree : QueryTree Q Y O) (e b : ℕ) (le : b ≤ e) (f : Q → Y) :
    ReadGuarantee f (tree.run f) (safeTree e tree) b ((e + 1) * tree.depth f + b) := by
  induction tree generalizing b with
  | done => rfl
  | ask q next ih =>
    rw [safeTree, QueryTree.run_ask]
    have depth : (QueryTree.ask q next).depth f = (next (f q)).depth f + 1 := rfl
    rw [depth, Nat.mul_add, Nat.mul_one]
    exact (confirm_ok q (fun a => safeTree e (next a)) e _ (ih (f q))
      (2 * e + 1) b (fun _ => 0) le (Nat.zero_le _) (fun _ _ => by simpa using le)
      (by omega)).mono (by simp)

theorem adaptiveReadSimulation : AdaptiveReadSimulation.{u, v, w} := by
  classical
  intro Q Y O tree e
  exact ⟨safeTree e tree, safeTree_ok tree e e le_rfl⟩

end Simulation

end WhichStep.Parents
