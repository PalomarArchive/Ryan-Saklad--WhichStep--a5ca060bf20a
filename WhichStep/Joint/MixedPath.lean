module

public import WhichStep.Joint.MixedTable

/-! # At fixed settings of all added fields, passing amounts to a path -/

@[expose] public section

namespace WhichStep.Joint.Mixed

open Basic.Sequence Structural

variable {V : Type} [Inhabited V] {T : ℕ} {ν : Type} {W : ν → Type}
    {K : TokenKernel V} {s : Fin T → V} {g : List V → Bool} {u : List V → V}
    {N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)}
    {d e : Act (Sum.elim (Value V (T := T)) W)}
    {w : List V → V} {D : Finset (Fin T)} {A : ν → Prop}

/-- The assignment of the added fields need not remain fixed. Only their
intervention settings must remain fixed. -/
def Follows (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W))
    (u : List V → V) (d : Act (Sum.elim (Value V (T := T)) W)) (w : List V → V) : Prop :=
  ∀ e : Act (Sum.elim (Value V (T := T)) W), e (.inl none) = none →
    (∀ a, e (.inr a) = d (.inr a)) → ∀ i : Fin T, e (.inl (some i)) = none →
    transcript N u e i = w (before [] (transcript N u e) i)

def Settings (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W))
    (u : List V → V) (A : ν → Prop) (d : Act (Sum.elim (Value V (T := T)) W)) : Prop :=
  ∀ a, A a ∨ d (.inr a) = none ∨ d (.inr a) = some (N.actual u (.inr a))

theorem path_of_win
    (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g))
    (honest : Honest K g N) (valid : Legal K s u) (fail : g (List.ofFn s) = false)
    (resp : Follows N u d w) (budget : Budget N u (Sum.elim (group D) A) d)
    (win : ¬ Keeps N u (.inl none) (N.solve u d)) : PathAt s g w D := by
  have out : d (.inl none) = none := by
    rcases budget (.inl none) with nope | free | held
    · exact False.elim nope
    · exact free
    · exact (win (N.solve_set held)).elim
  refine ⟨transcript N u d, ?_, fun i => ?_⟩
  · change N.solve u d (.inl none) ≠ N.actual u (.inl none) at win
    rw [(honest u (fun h l => (valid.1 h l).1) d).1 out, recorded_result ref valid, fail] at win
    exact Bool.eq_true_of_not_eq_false win
  · rcases budget (.inl (some i)) with mem | free | held
    · exact Or.inl mem
    · exact Or.inr (Or.inr (resp d out (fun _ => rfl) i free))
    · exact Or.inr (Or.inl ((N.solve_set held).trans (recorded_step ref valid i)))

/-- The path test has no support condition at edited positions, and holds
always mean the originally recorded values. -/
theorem win_of_path
    (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g))
    (honest : Honest K g N) (valid : Legal K s u) (fail : g (List.ofFn s) = false)
    (resp : Follows N u d w) (allowed : Settings N u A d) (path : PathAt s g w D) :
    Version.modified.Passes N u (Sum.elim (group D) A) (.inl none) := by
  classical
  obtain ⟨x, success, walk⟩ := path
  let act : Act (Sum.elim (Value V (T := T)) W)
    | .inl none => none
    | .inl (some i) => if i ∈ D ∨ x i = s i then some (x i) else none
    | .inr a => d (.inr a)
  have replay (i : Fin T) : transcript N u act i = x i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      by_cases take : i ∈ D ∨ x i = s i
      · exact N.solve_set (show act (.inl (some i)) = some (x i) by simp [act, take]; rfl)
      have natural : x i = w (before [] x i) :=
        ((walk i).resolve_left fun mem => take (Or.inl mem)).resolve_left fun eq => take (Or.inr eq)
      have eq : before [] (transcript N u act) i = before [] x i := by
        rw [← prior_history, ← prior_history]
        congr 1
        funext j
        exact ih _ j.isLt
      rw [resp act rfl (fun _ => rfl) i (by simp [act, take]), eq, ← natural]
  refine ⟨act, ?_, ?_⟩
  · rintro ((_ | i) | a)
    · exact Or.inr (Or.inl rfl)
    · by_cases mem : i ∈ D
      · exact Or.inl mem
      by_cases eq : x i = s i
      · exact Or.inr (Or.inr (by simp [act, eq, recorded_step ref valid i]))
      · exact Or.inr (Or.inl (by simp [act, mem, eq]))
    · exact allowed a
  · change N.solve u act (.inl none) ≠ N.actual u (.inl none)
    rw [(honest u (fun h l => (valid.1 h l).1) act).1 rfl, funext replay,
      recorded_result ref valid, fail, success]
    intro eq
    cases eq

theorem follows [Nontrivial V]
    (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g)) :
    Follows N u d (table N u d) :=
  fun _ out same i free => table_step ref out same i free

end WhichStep.Joint.Mixed
