module

public import WhichStep.Joint.HonestLargerStatement
public import WhichStep.Joint.Mixed

/-! # Larger causes with an honest grader

Split a larger cause into its steps and its added variables. If it has no added variable, then it
has a second step and the first group test applies. Otherwise the second one does.
-/

@[expose] public section

namespace WhichStep.Joint

/-- A step belongs to a larger cause exactly if one of the two group tests holds for a group that
contains it, where the first test needs a second step. -/
theorem honest_larger : HonestLarger := by
  classical
  intro V _ _ _ T K hK s hs g fail i
  have test (D : Finset (Fin T)) (mem : i ∈ D) (mixed : Bool) :=
    (honest_groups hK hs fail D ⟨i, mem⟩ mixed).1
  constructor
  · rintro ⟨ν, W, N, ref, honest, possible⟩
    obtain ⟨u, valid, C, cause, mem, k, hk, ne⟩ := (possible_iff hK s _).mp possible
    let D := Finset.univ.filter fun j : Fin T => C (.inl (some j))
    have inside (j : Fin T) : C (.inl (some j)) ↔ j ∈ D := by simp [D]
    have part (mixed : Bool) (extra : (∃ a, C (.inr a)) ↔ mixed = true) :
        ProjectionTest K s g D mixed :=
      (test D ((inside i).mp mem) mixed).mp ⟨ν, W, N, ref, honest,
        (possible_iff hK s _).mpr ⟨u, valid, C, cause, inside, extra⟩⟩
    by_cases extra : ∃ a, C (.inr a)
    · exact .inr ⟨D, (inside i).mp mem, part true (iff_of_true extra rfl)⟩
    refine .inl ⟨D, (inside i).mp mem, ?_, part false (iff_of_false extra Bool.false_ne_true)⟩
    rcases k with (_ | j) | a
    · exact (cause.1 hk).elim
    · exact Finset.one_lt_card.mpr
        ⟨i, (inside i).mp mem, j, (inside j).mp hk, fun eq => ne (by rw [eq])⟩
    · exact (extra ⟨a, hk⟩).elim
  · rintro (⟨D, mem, many, proj⟩ | ⟨D, mem, proj⟩)
    · obtain ⟨ν, W, N, ref, honest, possible⟩ := (test D mem false).mpr proj
      obtain ⟨u, valid, C, cause, parts, _⟩ := (possible_iff hK s _).mp possible
      obtain ⟨j, hj, ne⟩ := Finset.exists_mem_ne many i
      exact ⟨ν, W, N, ref, honest, (possible_iff hK s _).mpr ⟨u, valid, C, cause,
        (parts i).mpr mem, .inl (some j), (parts j).mpr hj,
        fun eq => ne (Option.some.inj (Sum.inl.inj eq))⟩⟩
    · obtain ⟨ν, W, N, ref, honest, possible⟩ := (test D mem true).mpr proj
      obtain ⟨u, valid, C, cause, parts, extra⟩ := (possible_iff hK s _).mp possible
      obtain ⟨a, ha⟩ := extra.mpr rfl
      exact ⟨ν, W, N, ref, honest, (possible_iff hK s _).mpr ⟨u, valid, C, cause,
        (parts i).mpr mem, .inr a, ha, fun eq => nomatch eq⟩⟩

end WhichStep.Joint
