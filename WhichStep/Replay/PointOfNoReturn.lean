module

public import Mathlib.Data.Set.Finite.List
public import WhichStep.Basic.Sensitivity
public import WhichStep.Replay.AskingCost
public import WhichStep.Replay.RevivalDraws

/-! # The point of no return is the last step with a credit

`AskingCost` asks how many reruns find the point of no return of a failed run: the least `t` such
that reruns that keep the first `t` tokens have the expected outcome zero. Steps are counted from
`1` here, so this is the first step after which the run can no longer succeed.

`FairSplit` splits the outcome of a run into credits of its steps. The credit of a step is the
expected outcome after its token minus the expected outcome before it.

* `existsUnique_noReturn`: a failed run that could have succeeded at its start has exactly one such
  step.
* `rerunChance_eq_zero_iff`: the expected outcome of the reruns is zero exactly if every possible
  continuation fails. So reruns that keep at least as many tokens as the point of no return always
  fail (`ae_rerun_fails_iff`), and one possible success proves that the point of no return is later
  (`lt_noReturn_of_success`).

The outcome can be any function that is never negative, and the run has to be possible.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel before rollout tapeLaw traceMass traceMass_nonneg)
open Basic.Sensitivity.Luck (proposerChronologicalCredit)

universe u v

variable {V : Type u} [Fintype V] {K : TokenKernel V} {g : List V → ℝ} {T : ℕ} {s : Fin T → V}

/-- The credit of a step is the expected outcome of reruns that keep its token minus the expected
outcome of reruns that do not. -/
theorem credit_eq_rerunChance_sub (K : TokenKernel V) (g : List V → ℝ) (s : Fin T → V)
    (t : Fin T) :
    proposerChronologicalCredit K g s t = rerunChance K g s (t + 1) - rerunChance K g s t :=
  rfl

/-- **The point of no return is the last step with a credit.** Take a possible run that failed, and
an outcome that is never negative. The step with the index `t`, which is step `t + 1` if steps are
counted from `1`, is the first one after which reruns have the expected outcome zero, exactly if its
credit is not zero and all later credits are zero. -/
theorem isLeast_noReturn_iff (hK : IsRowStochastic K) (nonneg : ∀ h, 0 ≤ g h)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (fail : g (List.ofFn s) = 0) (t : Fin T) :
    IsLeast {m | rerunChance K g s m = 0} (t + 1) ↔
      proposerChronologicalCredit K g s t ≠ 0 ∧
        ∀ r, t < r → proposerChronologicalCredit K g s r = 0 := by
  simp only [credit_eq_rerunChance_sub]
  constructor
  · rintro ⟨lost, least⟩
    refine ⟨?_, fun r hr => ?_⟩
    · have open_before : rerunChance K g s t ≠ 0 := fun zero => by
        have := least zero
        omega
      rw [show rerunChance K g s (t + 1) = 0 from lost, zero_sub]
      exact neg_ne_zero.mpr open_before
    · have hr' : (t : ℕ) + 1 ≤ r := hr
      rw [rerunChance_eq_zero_of_le hK nonneg pos lost (hr'.trans (Nat.le_succ _)),
        rerunChance_eq_zero_of_le hK nonneg pos lost hr', sub_zero]
  · rintro ⟨credit, later⟩
    have tail (m : ℕ) (hm : t + 1 ≤ m) : rerunChance K g s (t + 1) = rerunChance K g s m := by
      induction m, hm using Nat.le_induction with
      | base => rfl
      | succ m hm ih =>
        rw [ih]
        rcases lt_or_ge m T with lt | le
        · exact (sub_eq_zero.mp (later ⟨m, lt⟩ hm)).symm
        · rw [rerunChance_of_le le, rerunChance_of_le (le.trans (Nat.le_succ m))]
    have lost : rerunChance K g s (t + 1) = 0 := by
      rw [tail T t.isLt, rerunChance_of_le le_rfl, fail]
    refine ⟨lost, fun m zero => ?_⟩
    by_contra early
    have le : m ≤ t := by omega
    rw [lost, rerunChance_eq_zero_of_le hK nonneg pos zero le, sub_zero] at credit
    exact credit rfl

/-- **There is exactly one.** A possible run failed, but at its start it had a positive expected
outcome. Then exactly one step is the last step with a nonzero credit, and it is the point of no
return. -/
theorem existsUnique_noReturn (hK : IsRowStochastic K) (nonneg : ∀ h, 0 ≤ g h)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (fail : g (List.ofFn s) = 0)
    (start : rerunChance K g s 0 ≠ 0) :
    ∃! t : Fin T, IsLeast {m | rerunChance K g s m = 0} (t + 1) ∧
      proposerChronologicalCredit K g s t ≠ 0 ∧
        ∀ r, t < r → proposerChronologicalCredit K g s r = 0 := by
  classical
  have ex : ∃ m, rerunChance K g s m = 0 := ⟨T, (rerunChance_of_le le_rfl).trans fail⟩
  have found := Nat.find_spec ex
  have first : Nat.find ex ≠ 0 := fun zero => start (zero ▸ found)
  have last : Nat.find ex ≤ T := Nat.find_min' ex ((rerunChance_of_le le_rfl).trans fail)
  have least : IsLeast {m | rerunChance K g s m = 0} (Nat.find ex - 1 + 1) := by
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr first)]
    exact ⟨found, fun m hm => Nat.find_min' ex hm⟩
  refine ⟨⟨Nat.find ex - 1, by omega⟩, ⟨least,
    (isLeast_noReturn_iff hK nonneg pos fail ⟨Nat.find ex - 1, by omega⟩).mp least⟩, ?_⟩
  rintro t ⟨ht, _⟩
  have same := ht.unique least
  exact Fin.ext (by simpa using same)

/-! ### What reruns show -/

/-- **The run can no longer succeed.** If the outcome is never negative, reruns that keep `m` tokens
have the expected outcome zero exactly if every possible continuation has the outcome zero. -/
theorem rerunChance_eq_zero_iff (hK : IsRowStochastic K) (nonneg : ∀ h, 0 ≤ g h) (m : ℕ) :
    rerunChance K g s m = 0 ↔ ∀ x : Fin (T - m) → V,
      0 < traceMass K ((List.ofFn s).take m) (T - m) x →
        g ((List.ofFn s).take m ++ List.ofFn x) = 0 := by
  have mass := traceMass_nonneg K (fun h => (hK h).nonneg) ((List.ofFn s).take m) (T - m)
  change ∑ x, traceMass K ((List.ofFn s).take m) (T - m) x *
    g ((List.ofFn s).take m ++ List.ofFn x) = 0 ↔ _
  rw [Finset.sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (mass x) (nonneg _)]
  refine ⟨fun zero x hx => (mul_eq_zero.mp (zero x (Finset.mem_univ x))).resolve_left hx.ne',
    fun zero x _ => ?_⟩
  rcases (mass x).eq_or_lt with none | some
  · rw [← none, zero_mul]
  · rw [zero x some, mul_zero]

/-- **One success is a proof.** If a possible rerun that keeps `m` tokens does not have the outcome
zero, then the point of no return is later than `m`. -/
theorem lt_noReturn_of_success (hK : IsRowStochastic K) (nonneg : ∀ h, 0 ≤ g h)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) {t m : ℕ}
    (least : IsLeast {m | rerunChance K g s m = 0} t) {x : Fin (T - m) → V}
    (possible : 0 < traceMass K ((List.ofFn s).take m) (T - m) x)
    (success : g ((List.ofFn s).take m ++ List.ofFn x) ≠ 0) : m < t := by
  by_contra late
  have lost := rerunChance_eq_zero_of_le hK nonneg pos least.1 (not_lt.mp late)
  exact success ((rerunChance_eq_zero_iff hK nonneg m).mp lost x possible)

/-- **Reruns from the point of no return always fail.** Let a sampler draw the reruns. The reruns
that keep `m` tokens have the outcome zero with probability one exactly if their expected outcome is
zero. By `rerunChance_eq_zero_of_le` this is so for every `m` from the point of no return on. -/
theorem ae_rerun_fails_iff {U : Type v} [MeasurableSpace U] {μ : Measure U}
    [IsProbabilityMeasure μ] {f : List V → U → V} (hf : IsSampler K T μ f)
    (hK : IsRowStochastic K) (nonneg : ∀ h, 0 ≤ g h) {m : ℕ} (hm : m ≤ T) :
    (∀ᵐ w ∂tapeLaw μ (T - m), g (rerunFrom f s m w) = 0) ↔ rerunChance K g s m = 0 := by
  have fits : ((List.ofFn s).take m).length + (T - m) ≤ T := by
    simp only [List.length_take, List.length_ofFn]
    omega
  have law := hf.run_law fits
  rw [rerunChance_eq_zero_iff hK nonneg]
  constructor
  · intro sure x hx
    by_contra success
    have none : (tapeLaw μ (T - m)).real
        {w | rollout f ((List.ofFn s).take m) (T - m) w = x} = 0 := by
      rw [measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
      filter_upwards [sure] with w hw path
      apply success
      have path' : rollout f ((List.ofFn s).take m) (T - m) w = x := path
      rw [rerunFrom, path'] at hw
      exact hw
    rw [law] at none
    exact hx.ne' none
  · intro zero
    have never (x : Fin (T - m) → V) (hx : ¬ 0 < traceMass K ((List.ofFn s).take m) (T - m) x) :
        ∀ᵐ w ∂tapeLaw μ (T - m), rollout f ((List.ofFn s).take m) (T - m) w ≠ x := by
      have mass := traceMass_nonneg K (fun h => (hK h).nonneg) ((List.ofFn s).take m) (T - m) x
      have null := law x
      rw [le_antisymm (not_lt.mp hx) mass, measureReal_eq_zero_iff] at null
      exact measure_eq_zero_iff_ae_notMem.mp null
    have all : ∀ᵐ w ∂tapeLaw μ (T - m), ∀ x : Fin (T - m) → V,
        ¬ 0 < traceMass K ((List.ofFn s).take m) (T - m) x →
          rollout f ((List.ofFn s).take m) (T - m) w ≠ x :=
      ae_all_iff.mpr fun x => by
        by_cases hx : 0 < traceMass K ((List.ofFn s).take m) (T - m) x
        · exact .of_forall fun _ h => absurd hx h
        · filter_upwards [never x hx] with w hw _ using hw
    filter_upwards [all] with w hw
    refine zero _ ?_
    by_contra impossible
    exact hw _ impossible rfl

end WhichStep.Replay
