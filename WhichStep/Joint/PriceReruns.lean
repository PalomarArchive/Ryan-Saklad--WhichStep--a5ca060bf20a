module

public import WhichStep.Joint.Joint
public import WhichStep.Joint.PriceCauses
public import WhichStep.Replay.Examples.OppositeBlame

/-! # Replays and reruns in the price example

Both engines draw one fair bit per step, so their laws follow by counting. The recorded run fixes
the bit of the unit, and this bit decides the replay after a switch to the live source. The success
rates of fresh reruns are finite sums over the remaining steps.
-/

@[expose] public section

namespace WhichStep.Joint.Price

open MeasureTheory Basic.Sequence Basic.Probability
open Replay

/-! ### The chances -/

/-- The three choices have probability vectors as chances. -/
theorem shop_rows : IsRowStochastic shop := by
  intro h
  match h with
  | [a] =>
    constructor
    · intro b
      change 0 ≤ if b = a then (1 : ℝ) else 0
      split <;> norm_num
    · change ∑ b, (if b = a then (1 : ℝ) else 0) = 1
      simp
  | [] =>
    constructor
    · intro b
      change (0 : ℝ) ≤ 1 / 2
      norm_num
    · change ∑ _ : Bool, (1 / 2 : ℝ) = 1
      norm_num
  | _ :: _ :: _ =>
    constructor
    · intro b
      change (0 : ℝ) ≤ 1 / 2
      norm_num
    · change ∑ _ : Bool, (1 / 2 : ℝ) = 1
      norm_num

/-- The recorded run is possible. -/
theorem shop_observed : Observed shop recorded := by
  intro i
  fin_cases i
  · change (0 : ℝ) < 1 / 2
    norm_num
  · change (0 : ℝ) < if false = false then 1 else 0
    norm_num
  · change (0 : ℝ) < 1 / 2
    norm_num

/-- The chances with the fourth step are probability vectors. -/
theorem review_rows : IsRowStochastic withReview := by
  intro h
  by_cases four : h.length = 3
  · constructor
    · intro b
      rw [withReview, ite_eq_left four]
      norm_num
    · simp only [withReview, ite_eq_left four]
      norm_num
  · have row := shop_rows h
    have eq : withReview h = shop h := funext fun b => ite_eq_right four
    rwa [eq]

/-- The recorded run with four steps is possible. -/
theorem review_observed : Observed withReview (fun _ : Fin 4 => false) := by
  intro i
  fin_cases i
  · change (0 : ℝ) < 1 / 2
    norm_num
  · change (0 : ℝ) < if false = false then 1 else 0
    norm_num
  · change (0 : ℝ) < 1 / 2
    norm_num
  · change (0 : ℝ) < 1 / 2
    norm_num

/-! ### One fair bit per step -/

/-- One fair bit. -/
noncomputable abbrev bit := (uniformPMF Bool).toMeasure

/-- The probability that a function of one fair bit takes a value. -/
theorem bit_real (p : Bool → Bool) (a : Bool) : bit.real {z | p z = a} =
    ((if p true = a then 1 else 0) + if p false = a then 1 else 0) / 2 := by
  rw [measureReal_def, PMF.toMeasure_apply_fintype, Fintype.sum_bool, Set.indicator_apply,
    Set.indicator_apply, uniformPMF_apply, uniformPMF_apply, Fintype.card_bool]
  by_cases one : p true = a <;> by_cases two : p false = a <;>
    simp [one, two, ENNReal.inv_two_add_inv_two]

/-- Both engines have the chances of the three choices. -/
theorem engine_calibrated (second : Bool) :
    Basic.Sampling.IsCalibratedFamily bit (engine second) shop := by
  intro h a
  rw [bit_real]
  match h with
  | [] =>
    change ((if true = a then (1 : ℝ) else 0) + if false = a then 1 else 0) / 2 = 1 / 2
    cases a <;> norm_num
  | [c] =>
    change ((if c = a then (1 : ℝ) else 0) + if c = a then 1 else 0) / 2 = if a = c then 1 else 0
    cases a <;> cases c <;> norm_num
  | [_, b] =>
    change ((if (if second && b then !true else true) = a then (1 : ℝ) else 0) +
      if (if second && b then !false else false) = a then 1 else 0) / 2 = 1 / 2
    cases second <;> cases b <;> cases a <;> norm_num
  | _ :: _ :: _ :: _ =>
    change ((if true = a then (1 : ℝ) else 0) + if false = a then 1 else 0) / 2 = 1 / 2
    cases a <;> norm_num

/-- Both engines are samplers for the same chances. -/
theorem engine_sampler (second : Bool) : IsSampler shop 3 bit (engine second) :=
  ⟨fun _ _ => .of_discrete, fun h _ => engine_calibrated second h⟩

/-- The recorded run fixes the noise of the unit, and with it the replay after a switch to the live
source. -/
theorem engine_tape (second : Bool) (w : Fin 3 → Bool)
    (run : rollout (engine second) [] 3 w = recorded) :
    w 2 = false ∧ rollout (changed (engine second) 0 true) [] 3 w = ![true, true, second] := by
  rw [rollout_eq_iff] at run
  have last : w 2 = false := by
    have := run 2
    cases second <;> exact this
  refine ⟨last, ?_⟩
  rw [rollout_eq_iff]
  intro i
  fin_cases i
  · rfl
  · rfl
  · change (if second && true then !(w 2) else w 2) = second
    rw [last]
    cases second <;> rfl

/-- The recorded noise of either engine gives a table that repeats the record. -/
theorem engine_fits (second : Bool) (w : Fin 3 → Bool)
    (run : rollout (engine second) [] 3 w = recorded) : Fits (response (engine second) w) := by
  have law := (rollout_eq_iff _ _ _ _ _).mp run
  exact ⟨law 0, fun _ => rfl, law 2⟩

/-- The outcome of a replay after a switch to the live source. -/
theorem engine_replay (second : Bool) :
    blame bit (engine second) (fun h => if dollars h then 1 else 0) recorded 0 true =
      if second then 1 else 0 := by
  have pos : tapeLaw bit 3 {w | rollout (engine second) [] 3 w = recorded} ≠ 0 := by
    intro zero
    have law := rollout_law bit (engine second) shop (engine_calibrated second) [] 3 recorded
    rw [measureReal_def, zero, ENNReal.toReal_zero, traceMass_prod] at law
    exact (Finset.prod_pos fun i _ => shop_observed i).ne law
  refine Examples.blame_eq_of_ae (engine_sampler second).fibres pos ?_
  filter_upwards with w run
  rw [show (0 : Fin 3).val = 0 by rfl, (engine_tape second w run).2]
  cases second <;> rfl

end WhichStep.Joint.Price

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence
open Replay Price

/-- The order of the menu decides the replay and the causes. -/
theorem price_engines : PriceEngines := by
  unfold PriceEngines
  intro s r coin
  refine ⟨engine_sampler, fun second w run => ?_, engine_replay false, engine_replay true,
    fun w run a b => ?_, fun w run => ?_⟩
  · obtain ⟨last, replay⟩ := engine_tape second w run
    refine ⟨last, ?_⟩
    rw [replay]
    cases second <;> rfl
  · exact (engine_tape false w run).1
  · have dollar (a b : Bool) : response (engine true) w [a, b] = b := by
      change (if true && b then !(w 2) else w 2) = b
      rw [(engine_tape true w run).1]
      cases b <;> rfl
    exact ⟨dollar, unit_singles (engine_fits true w run) dollar⟩

/-- The probability of the record and the three success rates. -/
theorem price_rates : PriceRates := by
  unfold PriceRates
  intro s r
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [traceMass_prod, Fin.prod_univ_three]
    change (1 / 2 : ℝ) * (if false = false then 1 else 0) * (1 / 2) = 1 / 4
    norm_num
  · change value shop r 2 [true] = _
    simp only [value_one_step, value_at_end, Fintype.sum_bool]
    norm_num [r, shop, dollars]
  · change value shop r 1 [false, true] = _
    simp only [value_one_step, value_at_end, Fintype.sum_bool]
    norm_num [r, shop, dollars]
  · change value shop r 0 [false, false, true] = _
    simp only [value_at_end]
    norm_num [r, dollars]

/-- A review that always repairs the answer makes the last step a certain cause and the most
successful correction. -/
theorem review_step : ReviewStep := by
  unfold ReviewStep
  intro s r
  have fail : reviewed (List.ofFn s) = false := rfl
  refine ⟨fun v => (joint_single review_rows review_observed fail 3 v).1.mpr
    ⟨true, Bool.false_ne_true.symm, rfl⟩, ?_, ?_, ?_, ?_⟩
  · change value withReview r 3 [true] = _
    simp only [value_one_step, value_at_end, Fintype.sum_bool]
    norm_num [r, withReview, shop, reviewed, dollars]
  · change value withReview r 2 [false, true] = _
    simp only [value_one_step, value_at_end, Fintype.sum_bool]
    norm_num [r, withReview, shop, reviewed, dollars]
  · change value withReview r 1 [false, false, true] = _
    simp only [value_one_step, value_at_end, Fintype.sum_bool]
    norm_num [r, withReview, shop, reviewed, dollars]
  · change value withReview r 0 [false, false, false, true] = _
    simp only [value_at_end]
    norm_num [r, reviewed]

end WhichStep.Joint
