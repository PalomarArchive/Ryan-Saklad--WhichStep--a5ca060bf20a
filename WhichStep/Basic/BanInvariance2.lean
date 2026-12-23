module

public import WhichStep.Basic.Stability

/-! # Exactness on uniform laws does not give Gumbel-max

A ranking of the tokens gives a sampler: return the token of highest rank among those with positive
probability (`firstRanked`). This sampler survives removal for all laws, because it reads the
support only. If all rankings are equally likely, it is exact on the uniform laws of all sets of
tokens. Take only the even permutations of at least four tokens instead. The sampler is still exact
on these laws, but its answers do not have the joint law of Gumbel-max: an odd ranking of the tokens
is then impossible, and under Gumbel-max it has positive probability (`even_rankings`).

The sampler is not exact for laws that are not uniform on a set. So `GumbelResponseLaw` needs
exactness on more laws than these.
-/

@[expose] public section

namespace WhichStep.Basic.BanInvariance.Examples

open MeasureTheory Set
open Choice (rankParityLaw rankParityLaw_isProbVec rankParityMenuAmbiguity rankWinnerEvent)
open Probability (IsFullSupport restrictLaw_of_mem restrictLaw_of_not_mem toMeasure toMeasure_real
  toMeasure_real_singleton)
open Sampling (IsCalibratedOn clocks clocks_positive draw draw_respects winner winner_iff_gumbel)
open Gumbel (uniform uniform_nonneg)

variable {n : ℕ}

open Classical in
/-- The token of highest rank among those with positive probability. -/
noncomputable def firstRanked (p : Fin (n + 4) → ℝ) (r : Equiv.Perm (Fin (n + 4))) : Fin (n + 4) :=
  if h : ∃ a, 0 < p a ∧ ∀ b, 0 < p b → r b ≤ r a then h.choose else 0

/-- `firstRanked` returns the token of highest rank in the support. -/
theorem firstRanked_eq_iff {p : Fin (n + 4) → ℝ} (some_ : ∃ a, 0 < p a)
    (r : Equiv.Perm (Fin (n + 4))) (a : Fin (n + 4)) :
    firstRanked p r = a ↔ 0 < p a ∧ ∀ b, 0 < p b → r b ≤ r a := by
  have h : ∃ a, 0 < p a ∧ ∀ b, 0 < p b → r b ≤ r a :=
    {a | 0 < p a}.exists_max_image r (toFinite _) some_
  rw [firstRanked, dite_eq_left h]
  refine ⟨fun e => e ▸ h.choose_spec, fun ha => ?_⟩
  exact r.injective (le_antisymm (ha.2 _ h.choose_spec.1) (h.choose_spec.2 _ ha.1))

private theorem uniform_pos_iff {M : Finset (Fin (n + 4))} {a : Fin (n + 4)} :
    0 < uniform M a ↔ a ∈ M := by
  unfold uniform
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => by have := Finset.card_pos.mpr ⟨a, h⟩; positivity⟩
  · exact ⟨fun no => absurd no (lt_irrefl _), fun h' => absurd h' h⟩

/-- `firstRanked` survives the removal of tokens, for every law and every ranking. -/
theorem firstRanked_restrictLaw {p : Fin (n + 4) → ℝ} {M : Finset (Fin (n + 4))}
    (mass : 0 < ∑ a ∈ M, p a) (r : Equiv.Perm (Fin (n + 4))) (mem : firstRanked p r ∈ M) :
    firstRanked (restrictLaw p M) r = firstRanked p r := by
  have pos (a) : 0 < restrictLaw p M a ↔ a ∈ M ∧ 0 < p a := by
    by_cases ha : a ∈ M
    · rw [restrictLaw, restrictLaw_of_mem p ha]
      exact ⟨fun h => ⟨ha, (div_pos_iff_of_pos_right mass).mp h⟩, fun h => div_pos h.2 mass⟩
    · rw [restrictLaw, restrictLaw_of_not_mem p ha]
      exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h.1 ha⟩
  obtain ⟨a, ha, pa⟩ := Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℝ))
    ((Finset.sum_const_zero).trans_lt mass)
  obtain ⟨win, best⟩ := (firstRanked_eq_iff ⟨a, pa⟩ r _).mp rfl
  exact (firstRanked_eq_iff ⟨a, (pos a).mpr ⟨ha, pa⟩⟩ r _).mpr
    ⟨(pos _).mpr ⟨mem, win⟩, fun b hb => best b ((pos b).mp hb).2⟩

/-- Rankings carry the measurable space in which every set is measurable. -/
local instance : MeasurableSpace (Equiv.Perm (Fin (n + 4))) := ⊤

local instance : MeasurableSingletonClass (Equiv.Perm (Fin (n + 4))) := ⟨fun _ => trivial⟩

/-- The law of a random even permutation. -/
noncomputable def evenRanking (n : ℕ) : Measure (Equiv.Perm (Fin (n + 4))) :=
  toMeasure (rankParityLaw true) (rankParityLaw_isProbVec (by simp) true)

/-- The first token in the order that is given by exchanging the ranks of `0` and `1`. -/
private def oddFirst (i j : Fin (n + 4)) : Fin (n + 4) :=
  if Equiv.swap 0 1 j ≤ Equiv.swap 0 1 i then i else j

/-- **A random even ranking.** On at least four tokens rank the tokens by a random even permutation,
and return the token of highest rank among those with positive probability. This sampler is exact
for the uniform laws of all nonempty sets of tokens, and it survives the removal of tokens for all
laws. But its answers do not have the joint law of Gumbel-max: some answers to the uniform laws on
all sets of at most two tokens have probability zero here and positive probability there. -/
theorem even_rankings (n : ℕ) :
    IsProbabilityMeasure (evenRanking n) ∧
    IsCalibratedOn {p | ∃ M : Finset (Fin (n + 4)), M.Nonempty ∧ p = uniform M} (evenRanking n)
      firstRanked ∧
    BanInvariant (evenRanking n) firstRanked ∧
    ∃ a : Fin (n + 4) → Fin (n + 4) → Fin (n + 4),
      evenRanking n {r | ∀ i j, firstRanked (uniform {i, j}) r = a i j} = 0 ∧
      0 < clocks (Fin (n + 4)) {z | ∀ i j, draw (uniform {i, j}) z = a i j} := by
  have prob : IsProbabilityMeasure (evenRanking n) := by
    unfold evenRanking
    infer_instance
  have pos_pair (i j : Fin (n + 4)) (a) : 0 < uniform {i, j} a ↔ a = i ∨ a = j := by
    rw [uniform_pos_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨prob, ?_, fun p _ M mass => .of_forall fun r => firstRanked_restrictLaw mass r,
    oddFirst, ?_, ?_⟩
  · rintro _ ⟨M, ⟨c, hc⟩, rfl⟩ a
    have event : {r | firstRanked (uniform M) r = a} = rankWinnerEvent M a := by
      ext r
      refine (firstRanked_eq_iff ⟨c, uniform_pos_iff.mpr hc⟩ r a).trans ?_
      simp only [uniform_pos_iff]
      rfl
    rw [event, evenRanking, toMeasure_real]
    by_cases ha : a ∈ M
    · rw [(rankParityMenuAmbiguity (V := Fin (n + 4)) (by simp)).2.2.2 true M a ha, uniform,
        ite_eq_left ha]
    · have none : rankWinnerEvent M a = ∅ := eq_empty_of_forall_notMem fun r hr => ha hr.1
      rw [none, Probability.eventMass_empty, uniform, ite_eq_right ha]
  · -- only the odd permutation gives these answers
    refine measure_mono_null (t := {Equiv.swap 0 1}) (fun r hr => ?_) ?_
    · have le_iff (i j) : r j ≤ r i ↔ Equiv.swap 0 1 j ≤ Equiv.swap (0 : Fin (n + 4)) 1 i := by
        have first := (firstRanked_eq_iff ⟨i, (pos_pair i j i).mpr (.inl rfl)⟩ r _).mp (hr i j)
        simp only [pos_pair, forall_eq_or_imp, forall_eq] at first
        obtain ⟨-, hi, hj⟩ := first
        unfold oddFirst at hi hj
        split_ifs at hi hj with h
        · exact ⟨fun _ => h, fun _ => hj⟩
        · refine ⟨fun h' => ?_, fun h' => absurd h' h⟩
          have : i = j := r.injective (le_antisymm hi h')
          exact absurd (this ▸ le_rfl) h
      let e : Fin (n + 4) ≃o Fin (n + 4) :=
        { toEquiv := (Equiv.swap 0 1).symm.trans r
          map_rel_iff' := fun {x y} => by simp [le_iff] }
      have id : e = OrderIso.refl _ := Subsingleton.elim _ _
      refine Equiv.ext fun x => ?_
      have := DFunLike.congr_fun id (Equiv.swap 0 1 x)
      simpa [e] using this
    · rw [← measureReal_eq_zero_iff, evenRanking, toMeasure_real_singleton, rankParityLaw]
      have odd : Equiv.Perm.sign (Equiv.swap (0 : Fin (n + 4)) 1) = -1 :=
        Equiv.Perm.sign_swap (by simp)
      rw [odd]
      exact ite_eq_right (by decide)
  · -- the clocks can ring in every order
    let x : Fin (n + 4) → ℝ := fun a => n + 5 - (Equiv.swap (0 : Fin (n + 4)) 1 a : ℕ)
    have hx : IsFullSupport x := fun a => by
      have : ((Equiv.swap (0 : Fin (n + 4)) 1 a : ℕ) : ℝ) < (n + 4 : ℕ) := by
        exact_mod_cast (Equiv.swap (0 : Fin (n + 4)) 1 a).isLt
      push_cast at this
      simp only [x]
      linarith
    have open_ : IsOpen (⋂ i : Fin (n + 4), ⋂ j, Sampling.winner (uniform {i, j}) (oddFirst i j)) :=
      isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        Stability.winner_isOpen _ _
    have mem : x ∈ ⋂ i, ⋂ j, Sampling.winner (uniform {i, j}) (oddFirst i j) := by
      refine mem_iInter₂.mpr fun i j => ⟨(pos_pair i j _).mpr ?_, hx _, fun b hb => ?_⟩
      · unfold oddFirst
        split_ifs
        · exact .inl rfl
        · exact .inr rfl
      · have half : 0 < uniform {i, j} (oddFirst i j) := (pos_pair i j _).mpr (by
          unfold oddFirst
          split_ifs
          · exact .inl rfl
          · exact .inr rfl)
        by_cases b_in : b = i ∨ b = j
        · have same : uniform {i, j} b = uniform {i, j} (oddFirst i j) := by
            rw [uniform, uniform, ite_eq_left (uniform_pos_iff.mp ((pos_pair i j b).mpr b_in)),
              ite_eq_left (uniform_pos_iff.mp half)]
          rw [same]
          refine mul_lt_mul_of_pos_left ?_ half
          have lower : Equiv.swap 0 1 b < Equiv.swap (0 : Fin (n + 4)) 1 (oddFirst i j) := by
            refine lt_of_le_of_ne ?_ fun e => hb ((Equiv.swap 0 1).injective e)
            unfold oddFirst
            split_ifs with h <;> rcases b_in with rfl | rfl
            · exact le_rfl
            · exact h
            · exact (not_le.mp h).le
            · exact le_rfl
          have : ((Equiv.swap (0 : Fin (n + 4)) 1 b : ℕ) : ℝ) <
              (Equiv.swap (0 : Fin (n + 4)) 1 (oddFirst i j) : ℕ) := by exact_mod_cast lower
          simp only [x]
          linarith
        · have zero : uniform {i, j} b = 0 :=
            le_antisymm (not_lt.mp fun h => b_in ((pos_pair i j b).mp h)) (uniform_nonneg _ _)
          rw [zero, zero_mul]
          exact mul_pos half (hx b)
    refine (Stability.clocks_open_pos open_ mem hx).trans_le (measure_mono_ae ?_)
    filter_upwards [clocks_positive (V := Fin (n + 4))] with z hz inside i j
    exact draw_respects _ _ _ ((winner_iff_gumbel _ (uniform_nonneg _) _ _ hz).mp
      (mem_iInter₂.mp inside i j))

end WhichStep.Basic.BanInvariance.Examples
