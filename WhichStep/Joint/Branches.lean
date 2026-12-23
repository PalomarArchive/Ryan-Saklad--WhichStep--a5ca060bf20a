module

public import WhichStep.Joint.GuardStatement

/-! # Combining independent table choices below different child histories -/

@[expose] public section

namespace WhichStep.Joint

open Structural Basic.Sequence

variable {V : Type} {T : ℕ} {g : List V → Bool} {K : TokenKernel V}
    {s : Fin T → V} {v : Version} {F : Family T} {u : List V → V}
variable {n : ℕ} {h : List V} {J : Finset (Fin T)} {b : V}

theorem guard_agree {w : List V → V}
    (agree : ∀ r, u (h ++ r) = w (h ++ r)) :
    tableGuard u s g v F n h J ↔ tableGuard w s g v F n h J := by
  induction n generalizing h J with
  | zero => simp only [tableGuard, guardTree]
  | succ n ih =>
    have top : u h = w h := by simpa using agree []
    rw [tableGuard, tableGuard, guardTree, guardTree]
    simp only [top]
    refine exists_congr fun j => and_congr_right fun _ => forall_congr' fun a => ?_
    exact ih (h := h ++ [a]) fun r => by rw [List.append_assoc]; exact agree _

variable [Inhabited V]

/-- The response at this history and every subtree can be chosen separately.
Rows neither at the root nor in any needed subtree are immaterial. -/
theorem join_rows (len : h.length < T) (home : Legal K s u) (allowed : Allowed K s h b)
    (each : V → List V → V) (ok : ∀ a, Legal K s (each a)) :
    ∃ w, Legal K s w ∧ w h = b ∧ ∀ a r, w (h ++ [a] ++ r) = each a (h ++ [a] ++ r) := by
  classical
  let w (k : List V) := if k = h then b else
    match k.drop h.length with
    | [] => u k
    | a :: _ => each a k
  refine ⟨w, ⟨?_, ?_⟩, ite_eq_left rfl, ?_⟩
  · intro k lt
    by_cases eq : k = h
    · subst k
      simpa [w] using allowed
    simp only [w, ite_eq_right eq]
    split
    · exact home.1 k lt
    · exact (ok _).1 k lt
  · intro k le
    have ne : k ≠ h := fun eq => len.not_ge (eq ▸ le)
    simp only [w, ite_eq_right ne]
    split
    · exact home.2 k le
    · exact (ok _).2 k le
  · intro a r
    simp [w, List.append_assoc]

end WhichStep.Joint
