module

public import WhichStep.Joint.HonestUpper
public import WhichStep.Joint.MixedStatement

/-! # The table induced by one fixed intervention on added fields -/

@[expose] public section

namespace WhichStep.Joint.Mixed

open Basic.Sequence Structural
open Replay (length_before_nil)

variable {V : Type} [Inhabited V] {T : ℕ} {ν : Type} {W : ν → Type}
    {K : TokenKernel V} {s : Fin T → V} {g : List V → Bool} {u : List V → V}
    {N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)}
    {d e : Act (Sum.elim (Value V (T := T)) W)}

/-- Force the prefix, release the rest of the old variables and retain all
settings of the added fields from the given intervention. -/
def stage (d : Act (Sum.elim (Value V (T := T)) W)) (h : List V) :
    Act (Sum.elim (Value V (T := T)) W)
  | .inl none => none
  | .inl (some i) => if m : i.val < h.length then some h[i.val] else none
  | .inr k => d (.inr k)

/-- A response table usable for all subsequent choices of old interventions. -/
noncomputable def table (N : Model (List V → V) (Option (Fin T) ⊕ ν)
    (Sum.elim (Value V) W)) (u : List V → V) (d : Act (Sum.elim (Value V (T := T)) W))
    (h : List V) : V :=
  if lt : h.length < T then transcript N u (stage d h) ⟨h.length, lt⟩ else default

omit [Inhabited V] in
theorem staged_history (N : Model (List V → V) (Option (Fin T) ⊕ ν)
    (Sum.elim (Value V) W)) (u : List V → V) (d : Act (Sum.elim (Value V (T := T)) W))
    (h : List V) (lt : h.length < T) :
    before [] (transcript N u (stage d h)) ⟨h.length, lt⟩ = h := by
  rw [← prior_history]
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    rw [List.getElem_ofFn]
    apply N.solve_set
    simp only [stage, dite_eq_left hj']

theorem table_supported (honest : Honest K g N) (valid : Legal K s u)
    (d : Act (Sum.elim (Value V (T := T)) W)) : SupportedTable K T (table N u d) := by
  intro h lt
  have support := (honest u (fun h l => (valid.1 h l).1) (stage d h)).2
    ⟨h.length, lt⟩ (by simp [stage])
  rw [staged_history] at support
  simpa only [table, dite_eq_left lt] using support

/-- No later step can affect the current answer. Added fields may be
interleaved arbitrarily with the old steps. -/
theorem table_step [Nontrivial V]
    (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g))
    (out : e (.inl none) = none) (same : ∀ a, e (.inr a) = d (.inr a))
    (i : Fin T) (free : e (.inl (some i)) = none) :
    transcript N u e i = table N u d (before [] (transcript N u e) i) := by
  let x := transcript N u e
  have lt : (before [] x i).length < T := (length_before_nil x i).trans_lt i.isLt
  change x i = table N u d (before [] x i)
  rw [table, dite_eq_left lt, show (⟨_, lt⟩ : Fin T) = i from Fin.ext (length_before_nil x i)]
  symm
  apply N.hold u e (stage d (before [] x i))
    (fun k => k = .inl (some i) ∨ N.rank k < N.rank (.inl (some i)))
  · rintro k m (rfl | h) l
    · exact Or.inr l
    · exact Or.inr (l.trans h)
  · rintro ((_ | j) | a) low
    · exact Or.inl out.symm
    · rcases low with eq | less
      · have ji := Option.some.inj (Sum.inl.inj eq)
        subst j
        left
        simp [stage, length_before_nil, free]
      have prev : j < i := by
        rcases lt_trichotomy j i with earlier | eq | later
        · exact earlier
        · exact (less.ne (by rw [eq])).elim
        · exact (less.asymm (chronological N ref _ _ later)).elim
      right
      have ok : j.val < (before [] x i).length :=
        (show j.val < i.val from prev).trans_eq (length_before_nil x i).symm
      rw [stage, dite_eq_left ok]
      simp only [← prior_history, List.getElem_ofFn]
      rfl
    · exact Or.inl (same a).symm
  · exact Or.inl rfl

/-- If all retained controls were holds, the table still replays the record. -/
theorem table_legal [Nontrivial V]
    (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g))
    (honest : Honest K g N) (valid : Legal K s u)
    (hold : ∀ a, d (.inr a) = none ∨ d (.inr a) = some (N.actual u (.inr a))) :
    Legal K s (table N u d) := by
  have replay : transcript N u (stage d []) = s := by
    funext i
    apply Eq.trans _ (recorded_step ref valid i)
    apply N.hold u (fun _ => none) (stage d []) (fun _ => True) (by intros; trivial)
    · rintro ((_ | j) | a) _
      · exact Or.inl rfl
      · exact Or.inl (by simp [stage])
      · exact hold a
    · trivial
  constructor
  · intro h lt
    refine ⟨table_supported honest valid d h lt, ?_⟩
    rintro i rfl
    have fact := table_step (u := u) (d := d) (e := stage d []) ref rfl
      (fun _ => rfl) i (by simp [stage])
    rw [replay] at fact
    exact fact.symm
  · intro h le
    simp [table, not_lt.mpr le]

end WhichStep.Joint.Mixed
