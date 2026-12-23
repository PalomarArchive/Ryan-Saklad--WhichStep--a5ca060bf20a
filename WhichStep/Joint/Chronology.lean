module

public import WhichStep.Joint.HonestStatement
public import WhichStep.Joint.Structure

/-! # Refinement across all response tables forces temporal order

The proof uses hypothetical contexts, which need not have positive probability
under a particular kernel. A description required to agree only on a restricted
space of contexts would need the order as a separate hypothesis.
-/

@[expose] public section

namespace WhichStep.Joint

open Structural Basic.Sequence

variable {V : Type} {T : ℕ}

theorem eq_of_before_eq (x y : Fin T → V) {i j : Fin T} (lt : i < j)
    (eq : before [] x j = before [] y j) : x i = y i := by
  rw [← prior_history, ← prior_history, List.ofFn_inj] at eq
  exact congrFun eq ⟨i.val, lt⟩

/-- Varying a single earlier step can affect each later one in at least one
table. If the enlarged model put them in reverse order or tied them, those
two interventions would agree through the rank of the later step. -/
theorem chronological : Chronological := by
  classical
  intro V _ _ T g ν W N ref i j lt
  by_contra wrong
  let a : V := default
  obtain ⟨b, ne⟩ := exists_ne a
  let x : Fin T → V := fun _ => a
  let y : Fin T → V := fun k => if k = i ∨ k = j then b else a
  let u : List V → V := fun h => if h = before [] x j then a else b
  have diff : before [] y j ≠ before [] x j :=
    fun eq => ne (by simpa [x, y] using eq_of_before_eq y x lt eq)
  let set (z : Fin T → V) : Act (Value V (T := T))
    | none => none
    | some k => if k = j then none else some (z k)
  let D (z : Fin T → V) : Act (Sum.elim (Value V (T := T)) W)
    | .inl k => set z k
    | .inr _ => none
  have lift (z) : Lifts (W := Sum.elim (Value V (T := T)) W) Sum.inl (set z) (D z) := by
    refine ⟨fun _ => rfl, ?_⟩
    rintro (k | k) out
    · exact (out k rfl).elim
    · rfl
  have sx : (model T g).solve u (set x) = assign g x := by
    apply solution g x _ rfl
    intro k
    by_cases h : k = j
    · subst k; simp [set, u, x]; rfl
    · simp [set, h]; rfl
  have sy : (model T g).solve u (set y) = assign g y := by
    apply solution g y _ rfl
    intro k
    by_cases h : k = j
    · subst k; simp only [set, ite_true, u, ite_eq_right diff]
      simp [y]; rfl
    · simp [set, h]; rfl
  have eq := N.hold u (D x) (D y)
      (fun k => k = .inl (some j) ∨ N.rank k < N.rank (.inl (some j)))
      (by rintro k m (rfl | h) l; exact Or.inr l; exact Or.inr (l.trans h))
      (by
        rintro ((_ | k) | k) low
        · exact Or.inl rfl
        · have out : k ≠ i := by
            rintro rfl
            rcases low with e | e
            · exact lt.ne (Option.some.inj (Sum.inl.inj e))
            · exact wrong e
          left
          by_cases h : k = j <;> simp [D, set, h, x, y, out]
        · exact Or.inl rfl)
      (.inl (some j)) (Or.inl rfl)
  rw [ref u _ _ (lift y), ref u _ _ (lift x)] at eq
  change (model T g).solve u (set y) (some j) = (model T g).solve u (set x) (some j) at eq
  rw [sx, sy] at eq
  change y j = x j at eq
  exact ne (by simpa [x, y] using eq)

end WhichStep.Joint
