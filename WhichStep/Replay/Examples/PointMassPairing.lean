module

public import WhichStep.Replay.ListsWithZeros

/-! # A certain answer needs no further law

`NoFiniteListIsEnough` is about two laws that do not put all their mass on one token. This condition
cannot be dropped (`pointMass_pairIsForced`). Here the first law draws one of the first two tokens,
and the second law always draws the third token. The way from the first law to the second one raises
one token and lowers two, and still the list of the two laws forces the joint law of the two
answers. The second answer is certain, so there is nothing to pair.
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open Basic.Probability (IsProbVec)

universe u

/-- The law that draws the first or the second token, each with probability `1/2`. -/
noncomputable def firstTwo : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]

/-- The law that always draws the third token. -/
noncomputable def thirdOnly : Fin 3 → ℝ := ![0, 0, 1]

theorem isProbVec_firstTwo : IsProbVec firstTwo :=
  ⟨fun a => by fin_cases a <;> norm_num [firstTwo], by norm_num [firstTwo, Fin.sum_univ_three]⟩

theorem isProbVec_thirdOnly : IsProbVec thirdOnly :=
  ⟨fun a => by fin_cases a <;> norm_num [thirdOnly], by norm_num [thirdOnly, Fin.sum_univ_three]⟩

/-- **The condition on point masses is needed.** The two laws do not both arise from one law by
lowering at most one token each, but the list of the two laws forces the joint law of their
answers. -/
theorem pointMass_pairIsForced :
    (¬∃ m, IsProbVec m ∧ LowersOne (n := 0) m firstTwo ∧ LowersOne (n := 0) m thirdOnly) ∧
      PairIsForced.{u} (n := 0) {firstTwo, thirdOnly} firstTwo thirdOnly := by
  constructor
  · rintro ⟨m, -, ⟨j, ρ, same, lower⟩, ⟨k, σ, same', lower'⟩⟩
    have le (a : Fin 3) : firstTwo a ≤ ρ * m a :=
      if h : a = j then h ▸ lower else (same a h).le
    have third : thirdOnly 2 ≤ σ * m 2 :=
      if h : (2 : Fin 3) = k then h ▸ lower' else (same' 2 h).le
    have hσ : σ ≠ 0 := by
      rintro rfl
      norm_num [thirdOnly] at third
    have some_ (b : Fin 3) (hb : firstTwo b = 1 / 2) : m b ≠ 0 := by
      intro h
      have := le b
      rw [hb, h, mul_zero] at this
      norm_num at this
    have none_ (b : Fin 3) (hk : b ≠ k) (hb : thirdOnly b = 0) : m b = 0 :=
      (mul_eq_zero.mp ((same' b hk).symm.trans hb)).resolve_left hσ
    by_cases h : (0 : Fin 3) = k
    · exact some_ 1 rfl (none_ 1 (by rw [← h]; decide) rfl)
    · exact some_ 0 rfl (none_ 0 h rfl)
  · refine (pairIsForcedIffLowersOne (Set.toFinite _) ?_ _ (Set.mem_insert _ _) _
      (Set.mem_insert_of_mem _ rfl)).mpr (.inr (.inl ⟨2, rfl⟩))
    rintro _ (rfl | rfl)
    · exact isProbVec_firstTwo
    · exact isProbVec_thirdOnly

end WhichStep.Replay.Examples
