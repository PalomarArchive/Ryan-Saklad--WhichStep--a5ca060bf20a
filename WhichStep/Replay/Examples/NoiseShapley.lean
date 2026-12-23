module

public import WhichStep.Basic.Sensitivity2
public import WhichStep.Replay.FairSplit

/-! # The Shapley value of the noises depends on the sampler

The players are the steps of a run. The worth of a set of steps is the mean outcome when these steps
keep their noise and all other steps draw theirs again (`RealizedKeep.fixedMean`). The Shapley value
of this game is a credit rule, `noiseShapley`.

For runs of at least two steps it has all properties of a fair split but one. It is total, linear
and null, and it does not change when tokens are split into copies. But it is not pairing-free
(`noiseShapley_only_pairingFree_fails`).

The witness is a run of fair bits, each equal to its noise. The outcome is `1` if the first two bits
are `true`. In the run where all bits are `true`, the first two steps share the surprise `1 - 1 / 4`
equally, so the first step gets `3 / 8` (`noiseShapley_first`). The expected outcome changes by
`1 / 2 - 1 / 4 = 1 / 4` at this step. A pairing-free rule with the other four properties has to give
this number (`uniqueFairSplit`).
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open MeasureTheory
open Basic.Decision (expectation_const_of_sum integrable_comp_of_measurableFibres)
open Basic.Probability (fairCoin fairCoin_apply isProbVec_fairCoin toMeasure toMeasure_real_setOf)
open Basic.Sequence (measurableFibres_rollout rollout rollout_apply traceMass_sum)
open Basic.Patching (shapleyValue_add shapleyValue_of_null shapleyValue_smul shapleyValue_sum)
open Basic.Sensitivity.AdaptiveTrees (refresh)
open Basic.Sensitivity.Luck (proposerChronologicalCredit)
open Basic.Sensitivity.Pivotality.RealizedKeep (fixedMean fixedMean_empty fixedMean_indicator_pi
  fixedMean_univ measurable_refresh)
open Basic.Sensitivity.Pivotality.Shapley (integral_mix shapleyValue shapleyValue_prod)

/-- **The Shapley value of the noises.** The players are the steps. The worth of a set of steps is
the mean outcome when these steps keep the noise `u` and all other steps draw new noise. -/
noncomputable def noiseShapley (T : ℕ) : CreditRule T := fun _ μ f g u t =>
  shapleyValue (fixedMean (fun _ => μ) (fun w => g (List.ofFn (rollout f [] T w))) u) t

/-! ### The four properties that hold -/

/-- The Shapley values of the noises add up to the outcome minus its expected value. -/
theorem noiseShapley_total (T : ℕ) : CreditRule.Total (noiseShapley T) := by
  intro V _ _ K U _ μ f u case g
  have _ := case.prob
  simp only [noiseShapley]
  rw [shapleyValue_sum, fixedMean_univ, fixedMean_empty]
  congr 1
  exact integral_rollout_eq_value case.sampler g (h := []) (by simp)

/-- The Shapley value of the noises is linear in the outcome. -/
theorem noiseShapley_linear (T : ℕ) : CreditRule.Linear (noiseShapley T) := by
  intro V _ _ K U _ μ f u case c g g' t
  have _ := case.prob
  have int (e : List V → ℝ) (S : Finset (Fin T)) :
      Integrable (fun w => e (List.ofFn (rollout f [] T (refresh S u w))))
        (Measure.pi fun _ => μ) :=
    integrable_comp_of_measurableFibres (X := fun w => rollout f [] T (refresh S u w))
      (fun x => measurable_refresh S u (measurableFibres_rollout f case.sampler.fibres [] T x))
      fun x => e (List.ofFn x)
  let game (e : List V → ℝ) : Finset (Fin T) → ℝ :=
    fixedMean (fun _ => μ) (fun w => e (List.ofFn (rollout f [] T w))) u
  have split : game (fun h => c * g h + g' h) = (fun S => c * game g S) + game g' := by
    funext S
    simp only [game, fixedMean, Pi.add_apply]
    rw [integral_add ((int g S).const_mul c) (int g' S), integral_const_mul]
  change shapleyValue (game fun h => c * g h + g' h) t =
    c * shapleyValue (game g) t + shapleyValue (game g') t
  rw [split, shapleyValue_add, Pi.add_apply, shapleyValue_smul]

/-- The Shapley value of a noise that the outcome does not depend on is zero. -/
theorem noiseShapley_null (T : ℕ) : CreditRule.Null (noiseShapley T) := by
  intro V _ _ K U _ μ f u _ g t ignores
  refine shapleyValue_of_null _ fun S => ?_
  have same (w : Fin T → U) :
      refresh (insert t S) u w = Function.update (refresh S u w) t (u t) := by
    funext r
    by_cases h : r = t
    · subst h
      simp [refresh]
    · simp [refresh, h]
  simp only [fixedMean, same, ignores]

/-- The Shapley value of the noises does not change when tokens are split into copies. -/
theorem noiseShapley_copies (T : ℕ) : CreditRule.Copies (noiseShapley T) := by
  intro V W _ _ _ _ π K P U _ μ f f' u _ lift _ _ g t
  have run (w : Fin T → U) :
      List.map π (List.ofFn (rollout f' [] T w)) = List.ofFn (rollout f [] T w) := by
    rw [rollout_copies π lift w, List.map_ofFn]
    rfl
  simp only [noiseShapley, run]

/-! ### Fair bits -/

/-- The law of a fair bit. -/
private noncomputable abbrev bitNoise : Measure Bool := toMeasure fairCoin isProbVec_fairCoin

/-- `1` if the first two tokens are `true`, and `0` otherwise. -/
def firstTwoTrue (l : List Bool) : ℝ := if l.take 2 = [true, true] then 1 else 0

private theorem bitsCase (T : ℕ) :
    IsCase (T := T) (fun _ => fairCoin) bitNoise (fun _ z => z) fun _ => true where
  prob := inferInstance
  rows := fun _ => isProbVec_fairCoin
  rational := fun _ _ _ => ⟨1 / 2, by norm_num⟩
  sampler := ⟨fun _ _ => MeasurableSet.of_discrete, fun _ _ a => by
    rw [toMeasure_real_setOf]
    simp⟩
  possible := fun _ => by norm_num

private theorem bitsRun (T : ℕ) (w : Fin T → Bool) :
    rollout (fun _ (z : Bool) => z) [] T w = w := by
  funext r
  rw [rollout_apply]

/-- The worth of a set of steps is a product: each of the first two steps has the factor `1` if it
keeps its noise and `1 / 2` if not, and the later steps have the factor `1`. -/
private theorem bits_game (T : ℕ) (S : Finset (Fin (T + 2))) :
    fixedMean (fun _ => bitNoise)
        (fun w => firstTwoTrue (List.ofFn (rollout (fun _ (z : Bool) => z) [] (T + 2) w)))
        (fun _ => true) S =
      ∏ r, if r ∈ S then 1 else if r ∈ ({0, 1} : Finset (Fin (T + 2))) then 1 / 2 else 1 := by
  have event : (fun w => firstTwoTrue
      (List.ofFn (rollout (fun _ (z : Bool) => z) [] (T + 2) w))) =
      ((({0, 1} : Finset (Fin (T + 2))) : Set (Fin (T + 2))).pi fun _ => {true}).indicator 1 := by
    funext w
    simp [firstTwoTrue, bitsRun, Set.indicator]
  have half : bitNoise.real {true} = 1 / 2 := by simp
  rw [event, fixedMean_indicator_pi _ _ _ fun _ => MeasurableSet.of_discrete,
    ← Finset.prod_subset (Finset.subset_univ ({0, 1} : Finset (Fin (T + 2)))) fun r _ out => by
      rw [ite_eq_right out, ite_self]]
  refine Finset.prod_congr rfl fun r hr => ?_
  simp [hr, half]

/-- **The first of two noises.** In the run `true, true, …` of fair bits that are equal to their
noises, let the outcome be `1` if the first two bits are `true`. Then the noise of the first step
has the Shapley value `3 / 8`. -/
theorem noiseShapley_first (T : ℕ) :
    noiseShapley (T + 2) (fun _ => fairCoin) (toMeasure fairCoin isProbVec_fairCoin)
      (fun _ z => z) firstTwoTrue (fun _ => true) 0 = 3 / 8 := by
  have factors (x : ℝ) : ∏ r ∈ Finset.univ.erase (0 : Fin (T + 2)),
      (x * 1 + (1 - x) * if r ∈ ({0, 1} : Finset (Fin (T + 2))) then 1 / 2 else 1) =
        x * 1 + (1 - x) * (1 / 2) := by
    rw [Finset.prod_eq_single 1]
    · simp
    · intro r hr ne
      have ne' := (Finset.mem_erase.mp hr).1
      simp [ne, ne']
    · intro out
      simp at out
  simp only [noiseShapley]
  rw [funext (bits_game T), shapleyValue_prod]
  simp only [factors, integral_mix]
  norm_num

/-- At the first step of this run the expected outcome changes from `1 / 4` to `1 / 2`. -/
theorem chronological_first (T : ℕ) :
    proposerChronologicalCredit (fun _ => fairCoin) firstTwoTrue
      (fun _ : Fin (T + 2) => true) 0 = 1 / 4 := by
  have settled (b b' : Bool) : value (fun _ => fairCoin) firstTwoTrue T [b, b'] =
      firstTwoTrue [b, b'] := by
    have same (y : Fin T → Bool) : firstTwoTrue ([b, b'] ++ List.ofFn y) = firstTwoTrue [b, b'] :=
      rfl
    rw [value]
    simp only [same]
    exact expectation_const_of_sum (traceMass_sum (fun _ => isProbVec_fairCoin.sum_eq_one) _ _) _
  have next (b : Bool) : value (fun _ => fairCoin) firstTwoTrue (T + 1) [b] =
      if b then 1 / 2 else 0 := by
    rw [value_one_step]
    cases b <;> simp [settled, firstTwoTrue]
  refine (credit_eq_value_sub _ _ _ (0 : Fin (T + 2))).trans ?_
  change value (fun _ => fairCoin) firstTwoTrue (T + 1) [true] -
    value (fun _ => fairCoin) firstTwoTrue (T + 2) [] = _
  rw [next, value_one_step]
  simp only [List.nil_append, next, Fintype.sum_bool, fairCoin_apply]
  norm_num

/-! ### The property that fails -/

/-- **Only the pairing-free property fails.** For runs of at least two steps, the Shapley value of
the noises is total, linear and null, and copies of tokens do not change it. But it depends on the
sampler. -/
theorem noiseShapley_only_pairingFree_fails (T : ℕ) :
    CreditRule.Total (noiseShapley (T + 2)) ∧ CreditRule.Linear (noiseShapley (T + 2)) ∧
      CreditRule.Null (noiseShapley (T + 2)) ∧ ¬ CreditRule.PairingFree (noiseShapley (T + 2)) ∧
      CreditRule.Copies (noiseShapley (T + 2)) := by
  refine ⟨noiseShapley_total _, noiseShapley_linear _, noiseShapley_null _, fun pairingFree => ?_,
    noiseShapley_copies _⟩
  have fair : IsFairSplit (noiseShapley (T + 2)) := ⟨noiseShapley_total _, noiseShapley_linear _,
    noiseShapley_null _, pairingFree, noiseShapley_copies _⟩
  have same := (uniqueFairSplit (T + 2)).2 _ fair (bitsCase (T + 2)) firstTwoTrue 0
  rw [noiseShapley_first, bitsRun] at same
  have clash : (3 : ℝ) / 8 = 1 / 4 := same.trans (chronological_first T)
  norm_num at clash

end WhichStep.Replay.Examples
