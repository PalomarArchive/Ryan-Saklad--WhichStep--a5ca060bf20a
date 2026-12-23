module

public import WhichStep.Joint.Chronology
public import WhichStep.Joint.Lists

/-! # A transcript certificate for every passing group with a fixed grader -/

@[expose] public section

namespace WhichStep.Joint

open Structural Basic.Sequence Basic.Probability
open Replay (length_before_nil)

variable {V : Type} {T : ℕ} {K : TokenKernel V} {g : List V → Bool}
    {s : Fin T → V} {u : List V → V} {C : Finset (Fin T)}

/-- Only off the recorded path may a natural token differ from the record.
Each row after such a deviation can be assigned separately. -/
def Route (K : TokenKernel V) (s : Fin T → V) (C : Finset (Fin T)) (x : Fin T → V) : Prop :=
  ∀ i : Fin T, i ∈ C ∨ x i = s i ∨
    (0 < K (before [] x i) (x i) ∧ before [] x i ≠ before [] s i)

variable [Inhabited V]

theorem route_of_table (valid : Legal K s u) (x : Fin T → V)
    (walk : ∀ i, i ∈ C ∨ x i = s i ∨ x i = u (before [] x i)) : Route K s C x := by
  intro i
  rcases walk i with c | fact | natural
  · exact Or.inl c
  · exact Or.inr (Or.inl fact)
  right
  by_cases h : before [] x i = before [] s i
  · exact Or.inl (natural.trans (by rw [h]; exact valid.factual i))
  · exact Or.inr ⟨by rw [natural]; exact (valid.1 _ ((length_before_nil x i).trans_lt i.isLt)).1, h⟩

theorem table_of_route (valid : Legal K s u) (x : Fin T → V) (walk : Route K s C x) :
    ∃ v, Legal K s v ∧ ∀ i, i ∈ C ∨ x i = s i ∨ x i = v (before [] x i) := by
  classical
  let v (h : List V) :=
    if l : h.length < T then
      let i : Fin T := ⟨h.length, l⟩
      if before [] x i = h ∧ i ∉ C ∧ x i ≠ s i then x i else u h
    else default
  refine ⟨v, ⟨?_, fun h hl => dite_eq_right (not_lt.mpr hl)⟩, fun i => ?_⟩
  · intro h hl
    simp only [v, dite_eq_left hl]
    split
    · rename_i hit
      let i : Fin T := ⟨h.length, hl⟩
      have r := ((walk i).resolve_left hit.2.1).resolve_left hit.2.2
      refine ⟨?_, ?_⟩
      · exact (congrArg (fun k => 0 < K k (x i)) hit.1).mp r.1
      intro j hj
      have eq : i = j := Fin.ext (by simpa only [length_before_nil] using congrArg List.length hj)
      exact (r.2 (hit.1.trans (by rw [hj, eq]))).elim
    · exact valid.1 h hl
  · by_cases c : i ∈ C
    · exact .inl c
    by_cases same : x i = s i
    · exact .inr (.inl same)
    have l : (before [] x i).length < T := (length_before_nil x i).trans_lt i.isLt
    have idx : (⟨(before [] x i).length, l⟩ : Fin T) = i := Fin.ext (length_before_nil x i)
    right; right
    simp [v, l, idx, c, same]

theorem can_route [Fintype V] (hK : IsRowStochastic K) (hs : Observed K s)
    (fail : g (List.ofFn s) = false) :
    Can K s g C T [] C.card ↔ ∃ x, g (List.ofFn x) = true ∧ Route K s C x := by
  rw [← possible_pass hK hs fail C, possible_iff hK]
  constructor
  · rintro ⟨v, valid, pass⟩
    obtain ⟨x, success, walk⟩ := (pass_iff valid fail C).mp pass
    exact ⟨x, success, route_of_table valid x walk⟩
  · rintro ⟨x, success, walk⟩
    obtain ⟨u, valid⟩ := exists_legal hK hs
    obtain ⟨v, ok, path⟩ := table_of_route valid x walk
    exact ⟨v, ok, (pass_iff ok fail C).mpr ⟨x, success, path⟩⟩

variable {ν : Type} {W : ν → Type}
    {N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)}

theorem recorded_step (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g))
    (valid : Legal K s u) (i : Fin T) : N.actual u (.inl (some i)) = s i := by
  refine (ref.actual u (some i)).trans ?_
  exact congrFun (actual g valid) (some i)

theorem recorded_result (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g))
    (valid : Legal K s u) : N.actual u (.inl none) = g (List.ofFn s) := by
  refine (ref.actual u none).trans ?_
  exact congrFun (actual g valid) none

/-- Holding extra fields at factual values cannot produce the first change.
There is no assumption that these fields themselves obey the kernel. -/
theorem first_change [Nontrivial V]
    (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g))
    (valid : Legal K s u) {d : Act (Sum.elim (Value V (T := T)) W)}
    (allowed : Budget N u (old (group C)) d) (i : Fin T) (free : d (.inl (some i)) = none)
    (same : before [] (transcript N u d) i = before [] s i) : transcript N u d i = s i := by
  apply Eq.trans _ (recorded_step ref valid i)
  apply N.hold u (fun _ => none) d
    (fun k => k = .inl (some i) ∨ N.rank k < N.rank (.inl (some i)))
  · rintro k m (rfl | h) l
    · exact Or.inr l
    · exact Or.inr (l.trans h)
  · intro k hk
    rcases allowed k with ⟨(_ | j), mem, rfl⟩ | hold
    · exact False.elim mem
    · rcases hk with eq | lt
      · exact Or.inl (by rw [eq]; exact free)
      have prev : j < i := by
        rcases lt_trichotomy j i with earlier | eq | later
        · exact earlier
        · exact (lt.ne (by rw [eq])).elim
        · exact (lt.asymm (chronological N ref _ _ later)).elim
      cases sel : d (.inl (some j)) with
      | none => exact Or.inl rfl
      | some a =>
        have obs : N.solve u d (.inl (some j)) = s j := eq_of_before_eq _ _ prev same
        exact Or.inr (congrArg some <|
          (N.solve_set sel).symm.trans (obs.trans (recorded_step ref valid j).symm))
    · exact hold
  · exact Or.inl rfl

theorem honest_upper [Fintype V] [Nontrivial V]
    (hK : IsRowStochastic K) (hs : Observed K s) (fail : g (List.ofFn s) = false)
    (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g)) (honest : Honest K g N)
    (valid : Legal K s u) (pass : PassIn N C u) : Can K s g C T [] C.card := by
  obtain ⟨d, allowed, change⟩ := pass
  have out : d (.inl none) = none := by
    rcases allowed (.inl none) with ⟨(_ | j), mem, eq⟩ | free | hold
    · exact False.elim mem
    · cases eq
    · exact free
    · exact (change (N.solve_set hold)).elim
  obtain ⟨grade, support⟩ := honest u (fun h hl => (valid.1 h hl).1) d
  apply (can_route hK hs fail).mpr
  refine ⟨transcript N u d, ?_, fun i => ?_⟩
  · change N.solve u d (.inl none) ≠ N.actual u (.inl none) at change
    rw [grade out, recorded_result ref valid, fail] at change
    exact Bool.eq_true_of_not_eq_false change
  · rcases allowed (.inl (some i)) with ⟨(_ | j), mem, eq⟩ | free | hold
    · exact False.elim mem
    · exact Or.inl (Option.some.inj (Sum.inl.inj eq) ▸ mem)
    · by_cases same : before [] (transcript N u d) i = before [] s i
      · exact Or.inr (Or.inl (first_change ref valid allowed i free same))
      · exact Or.inr (Or.inr ⟨support i free, same⟩)
    · exact Or.inr (Or.inl ((N.solve_set hold).trans (recorded_step ref valid i)))

end WhichStep.Joint
