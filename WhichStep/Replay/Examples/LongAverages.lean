module

public import WhichStep.Replay.Examples.OppositeBlame
public import WhichStep.Replay.LongAverages
public import WhichStep.Replay.LongAveragesCoins

/-! # Averages over long runs: an agent that loses the track, and an agent that decides for good

An agent is on track (score `1`) or stuck (score `0`). On track it gets stuck with probability
`1 / 10`, and stuck it recovers with probability `3 / 10` (`trackAgent`).

* A long run is on track for `3 / 4` of the time (`track_longAverage`), and the largest mean number
  of steps back to the track is `10 / 3` (`track_largest`).
* Change one step and look at `10000` states in a row after it. For every sampler the blame is
  between `0.70` and `0.80` in at least `97` of `100` runs (`track_blame`). The same holds for the
  average score of the run itself (`track_average`).
* In at least `95` of `100` runs the change costs less than `0.1` (`track_cost`).
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open MeasureTheory Set
open Basic.Probability (IsRowStochastic bernoulliVec eventMass eventMass_compl_eq eventMass_def
  eventMass_mono eventMass_union_le fairCoin isProbVec_bernoulliVec isProbVec_fairCoin pushMass_id
  toMeasure toMeasure_real)
open Basic.Sampling (IsCalibrated)
open Basic.Sequence (isProbVec_traceMass traceMass traceMass_prod)
open Basic.Processes (HasCommonState IsLongAverage IsMeanSteps avoidChance exists_poisson_range
  isLongAverage_of_poisson)

universe v

/-! ### On track or stuck -/

/-- The law of the next state: from the track to the track with probability `9 / 10`, and from being
stuck to the track with probability `3 / 10`. -/
noncomputable def trackLaw : Matrix Bool Bool ℝ :=
  fun z => bernoulliVec (if z then 9 / 10 else 3 / 10)

/-- The agent of the example. The state `true` is on track, and the state `false` is stuck. The
agent starts on track, and its token is the next state. -/
noncomputable def trackAgent : StateAgent Bool Bool where
  start := true
  law _ := trackLaw
  next _ _ b := b
  good z := z

/-- On track the score is `1`, and stuck it is `0`. -/
noncomputable def trackScore (z : Bool) : ℝ := if z then 1 else 0

theorem trackLaw_rows : IsRowStochastic trackLaw := fun z =>
  isProbVec_bernoulliVec (by cases z <;> norm_num) (by cases z <;> norm_num)

theorem trackKernel_rows : IsRowStochastic trackAgent.kernel := fun _ => trackLaw_rows _

/-- The states of the agent move by `trackLaw`. -/
theorem track_hasStepLaw : HasStepLaw trackAgent.kernel trackAgent.state trackLaw := by
  have key := trackAgent.hasStepLaw (law := trackLaw) (next := fun _ b => b) (fun _ => rfl)
    fun _ => rfl
  rwa [show stepLaw trackLaw (fun _ b => b) = trackLaw from funext fun z => pushMass_id _] at key

/-- The track can be reached from both states. -/
theorem track_commonState : HasCommonState trackLaw univ true where
  nonempty := ⟨true, trivial⟩
  closed _ _ _ _ := trivial
  reaches z _ := Relation.ReflTransGen.single (by cases z <;> norm_num [trackLaw, bernoulliVec])

theorem trackScore_mem (z : Bool) : trackScore z ∈ Icc (0 : ℝ) 1 := by
  cases z <;> norm_num [trackScore]

/-- A long run is on track for `3 / 4` of the time. -/
theorem track_longAverage (z : Bool) : IsLongAverage trackLaw trackScore z (3 / 4) := by
  refine isLongAverage_of_poisson trackLaw_rows track_commonState
    (h := fun z => if z then 0 else -5 / 2) (fun z _ => ?_) (mem_univ z)
  cases z <;> norm_num [trackLaw, trackScore, bernoulliVec]

/-- From being stuck, the mean number of steps back to the track is `10 / 3`. -/
theorem track_meanSteps : IsMeanSteps trackLaw true false (10 / 3) := by
  have start (n : ℕ) : avoidChance trackLaw true n true = 0 := by
    cases n <;> simp [avoidChance]
  have chance (n : ℕ) : avoidChance trackLaw true n false = (7 / 10) ^ n := by
    induction n with
    | zero => simp [avoidChance]
    | succ n ih =>
      simp only [avoidChance, Fintype.sum_bool, start, ih, trackLaw]
      norm_num [bernoulliVec]
      ring
  have sum := hasSum_geometric_of_lt_one (r := (7 / 10 : ℝ)) (by norm_num) (by norm_num)
  change HasSum (fun n => avoidChance trackLaw true n false) (10 / 3)
  simp only [chance]
  convert sum using 1
  norm_num

/-- The largest mean number of steps back to the track is `10 / 3`. -/
theorem track_largest : IsGreatest {d | ∃ z ∈ univ, IsMeanSteps trackLaw true z d} (10 / 3) := by
  refine ⟨⟨false, trivial, track_meanSteps⟩, ?_⟩
  rintro d ⟨z, -, hd⟩
  cases z
  · exact (hd.unique track_meanSteps).le
  · have zero : IsMeanSteps trackLaw true true 0 := by
      change HasSum (fun n => avoidChance trackLaw true n true) 0
      convert hasSum_zero using 2 with n
      cases n <;> simp [avoidChance]
    rw [hd.unique zero]
    norm_num

/-- The numbers of the example: the distance `D * (1 + c * √T) / T` for `c = 1.489`. -/
private theorem track_width :
    10 / 3 * (1 + 1489 / 1000 * √((10000 : ℕ) : ℝ)) / ((10000 : ℕ) : ℝ) = 1499 / 30000 := by
  rw [show ((10000 : ℕ) : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- The numbers of the example: the exceptions `2 * exp (-2 * c ^ 2)` for `c = 1.489`. -/
private theorem track_exceptions : 2 * Real.exp (-2 * (1489 / 1000) ^ 2) ≤ 1 / 40 := by
  have four : (54 : ℝ) ≤ Real.exp 4 := by
    have := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4
    rw [← Real.exp_nat_mul] at this
    norm_num at this ⊢
    linarith
  have rest := Real.quadratic_le_exp_of_nonneg (x := 434 / 1000) (by norm_num)
  have large : (80 : ℝ) ≤ Real.exp (2 * (1489 / 1000) ^ 2) := by
    calc (80 : ℝ) ≤ 54 * (1 + 434 / 1000 + (434 / 1000) ^ 2 / 2) := by norm_num
      _ ≤ Real.exp 4 * Real.exp (434 / 1000) :=
        mul_le_mul four rest (by norm_num) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add, Real.exp_le_exp]
        norm_num
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

variable {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
  {f : List Bool → U → Bool} {N : ℕ}

/-- For every sampler the blame is within `0.05` of `3 / 4`, except for `1` of `40` runs. -/
private theorem track_blame_far (hf : IsSampler trackAgent.kernel N μ f) (t : Fin N) (a : Bool)
    {m : ℕ} (low : t < m) (high : m + 10000 ≤ N + 1) :
    eventMass (traceMass trackAgent.kernel [] N) {s | 1499 / 30000 <
      |blame μ f (averageScore trackAgent.state trackScore m 10000) s t a - 3 / 4|} ≤ 1 / 40 := by
  obtain ⟨ρ, D, average, greatest, tail⟩ := longAverages.{0, v} trackAgent.kernel trackAgent.state
    trackLaw trackScore univ true trackKernel_rows trackLaw_rows track_hasStepLaw track_commonState
    fun z _ => trackScore_mem z
  obtain rfl : ρ = 3 / 4 := tendsto_nhds_unique (average true trivial) (track_longAverage true)
  obtain rfl : D = 10 / 3 := greatest.unique track_largest
  have key := (tail μ f hf t a m 10000 (1489 / 1000) low high (by norm_num) (by norm_num)).2
    fun _ _ => trivial
  rw [track_width] at key
  exact key.trans track_exceptions

/-- The average score of the run itself is within `0.05` of `3 / 4`, except for `1` of `40` runs. -/
private theorem track_average_far {m : ℕ} (high : m + 10000 ≤ N + 1) :
    eventMass (traceMass trackAgent.kernel [] N) {s | 1499 / 30000 <
      |averageScore trackAgent.state trackScore m 10000 (List.ofFn s) - 3 / 4|} ≤ 1 / 40 := by
  obtain ⟨ρ, D, φ, average, greatest, hD, poisson, range⟩ := exists_poisson_range trackLaw_rows
    track_commonState (r := trackScore) fun z _ => trackScore_mem z
  obtain rfl : ρ = 3 / 4 := tendsto_nhds_unique (average true trivial) (track_longAverage true)
  obtain rfl : D = 10 / 3 := greatest.unique track_largest
  have key := eventMass_averageScore_lt trackKernel_rows trackLaw_rows track_hasStepLaw
    (fun _ _ _ _ => trivial) hD poisson range (n := N) (h := []) trivial (m := m) (T := 10000)
    (by simp) (by simpa using high) (by norm_num) (c := 1489 / 1000) (by norm_num)
  simp only [List.nil_append, track_width] at key
  exact key.trans track_exceptions

/-- **The blame in the example.** Change any step and look at `10000` states in a row after it. For
every sampler the blame is between `0.70` and `0.80` in at least `97` of `100` runs. -/
theorem track_blame (hf : IsSampler trackAgent.kernel N μ f) (t : Fin N) (a : Bool) {m : ℕ}
    (low : t < m) (high : m + 10000 ≤ N + 1) :
    97 / 100 ≤ eventMass (traceMass trackAgent.kernel [] N)
      {s | blame μ f (averageScore trackAgent.state trackScore m 10000) s t a ∈
        Icc (0.70 : ℝ) 0.80} := by
  have prob := isProbVec_traceMass trackKernel_rows [] N
  have far := track_blame_far hf t a low high
  refine le_trans ?_ (eventMass_mono prob.nonneg (s := {s | 1499 / 30000 <
    |blame μ f (averageScore trackAgent.state trackScore m 10000) s t a - 3 / 4|}ᶜ) fun s hs => ?_)
  · rw [eventMass_compl_eq prob]
    linarith
  · simp only [mem_compl_iff, mem_ofPred_eq, not_lt] at hs
    have near := abs_le.mp hs
    constructor <;> norm_num <;> linarith [near.1, near.2]

/-- **The run in the example.** The average score of `10000` states in a row of the run itself is
between `0.70` and `0.80` in at least `97` of `100` runs. -/
theorem track_average {m : ℕ} (high : m + 10000 ≤ N + 1) :
    97 / 100 ≤ eventMass (traceMass trackAgent.kernel [] N)
      {s | averageScore trackAgent.state trackScore m 10000 (List.ofFn s) ∈
        Icc (0.70 : ℝ) 0.80} := by
  have prob := isProbVec_traceMass trackKernel_rows [] N
  have far := track_average_far high
  refine le_trans ?_ (eventMass_mono prob.nonneg (s := {s | 1499 / 30000 <
    |averageScore trackAgent.state trackScore m 10000 (List.ofFn s) - 3 / 4|}ᶜ) fun s hs => ?_)
  · rw [eventMass_compl_eq prob]
    linarith
  · simp only [mem_compl_iff, mem_ofPred_eq, not_lt] at hs
    have near := abs_le.mp hs
    constructor <;> norm_num <;> linarith [near.1, near.2]

/-- **The price of the change in the example.** For every sampler, in at least `95` of `100` runs
the average score of the run is less than `0.1` above the blame. -/
theorem track_cost (hf : IsSampler trackAgent.kernel N μ f) (t : Fin N) (a : Bool) {m : ℕ}
    (low : t < m) (high : m + 10000 ≤ N + 1) :
    95 / 100 ≤ eventMass (traceMass trackAgent.kernel [] N)
      {s | averageScore trackAgent.state trackScore m 10000 (List.ofFn s) -
        blame μ f (averageScore trackAgent.state trackScore m 10000) s t a < 0.1} := by
  have prob := isProbVec_traceMass trackKernel_rows [] N
  have one := track_blame_far hf t a low high
  have two := track_average_far high
  have both := eventMass_union_le prob.nonneg {s | 1499 / 30000 <
      |blame μ f (averageScore trackAgent.state trackScore m 10000) s t a - 3 / 4|}
    {s | 1499 / 30000 < |averageScore trackAgent.state trackScore m 10000 (List.ofFn s) - 3 / 4|}
  refine le_trans ?_ (eventMass_mono prob.nonneg (s := ({s | 1499 / 30000 <
      |blame μ f (averageScore trackAgent.state trackScore m 10000) s t a - 3 / 4|} ∪
    {s | 1499 / 30000 < |averageScore trackAgent.state trackScore m 10000 (List.ofFn s) -
      3 / 4|})ᶜ) fun s hs => ?_)
  · rw [eventMass_compl_eq prob]
    linarith
  · simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_lt] at hs ⊢
    have := abs_le.mp hs.1
    have := abs_le.mp hs.2
    norm_num
    linarith

/-! ### A step that decides for good -/

/-- The state of an agent that decides once: its first token and its second token. -/
def decisionState (h : List Bool) : Option Bool × Option Bool := (h.head?, h[1]?)

/-- One way of working has the score `1`, and the other one has the score `0`. -/
noncomputable def decisionScore (z : Option Bool × Option Bool) : ℝ :=
  if z.2 = some true then 1 else 0

/-- The average score after the decision is the score of the decision. -/
private theorem averageScore_decision {T : ℕ} (hT : 0 < T) (a : Bool) (y : Fin T → Bool) :
    averageScore decisionState decisionScore 2 T
      (List.ofFn (Fin.cons a y : Fin (T + 1) → Bool)) = if y ⟨0, hT⟩ = true then 1 else 0 := by
  have term (i : ℕ) : decisionScore (decisionState
      ((List.ofFn (Fin.cons a y : Fin (T + 1) → Bool)).take (2 + i))) =
        if y ⟨0, hT⟩ = true then 1 else 0 := by
    have second : ((List.ofFn (Fin.cons a y : Fin (T + 1) → Bool)).take (2 + i))[1]? =
        some (y ⟨0, hT⟩) := by
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_ofFn, dite_eq_left (by omega)]
      rfl
    simp only [decisionScore, decisionState, second, Option.some.injEq]
  rw [averageScore]
  simp only [term]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hT).ne']

private theorem decision_bits {a b w x : Bool}
    (run : (if some a = some false ∧ (b == w) = false then !x else x) = b) :
    (if some (!a) = some false ∧ (b == w) = false then !x else x) = true ↔ w = true := by
  revert run
  cases a <;> cases b <;> cases w <;> cases x <;> simp

/-- **The interval stays wide.** Every token is a fair coin, and the second token decides for good
which score all later states have. Change the first token and look at the average score of the next
`T` states. For every run, however long, some sampler gives the blame `1` and another one gives the
blame `0`. Both use one table at every step. -/
theorem decision_blame {T : ℕ} (hT : 0 < T) (s : Fin (T + 1) → Bool) {v : ℝ}
    (hv : v ∈ ({0, 1} : Set ℝ)) :
    ∃ (U : Type) (_ : MeasurableSpace U) (μ : Measure U) (_ : IsProbabilityMeasure μ)
      (F : Option Bool × Option Bool → U → Bool),
      IsSampler (fun _ => fairCoin) (T + 1) μ (fun h => F (decisionState h)) ∧
        blame μ (fun h => F (decisionState h)) (averageScore decisionState decisionScore 2 T) s 0
          (!s 0) = v := by
  classical
  obtain ⟨w, rfl⟩ : ∃ w : Bool, v = if w = true then 1 else 0 := by
    rcases hv with rfl | rfl
    · exact ⟨false, by simp⟩
    · exact ⟨true, by simp⟩
  let same : Bool := s (Fin.succ ⟨0, hT⟩) == w
  let G (z : Option Bool) (x : Bool) : Bool := if z = some false ∧ same = false then !x else x
  have calibrated (z : Option Bool) :
      IsCalibrated (toMeasure fairCoin isProbVec_fairCoin) (G z) fairCoin := by
    intro b
    have shape : G z = if z = some false ∧ same = false then (fun x => !x) else fun x => x := by
      funext x
      simp only [G]
      split <;> rfl
    rw [toMeasure_real, eventMass_def, Fintype.sum_bool, shape]
    by_cases c : z = some false ∧ same = false
    · rw [ite_eq_left c]
      cases b <;> simp
    · rw [ite_eq_right c]
      cases b <;> simp
  have sampler : IsSampler (fun _ => fairCoin) (T + 1) (toMeasure fairCoin isProbVec_fairCoin)
      (fun h => G (decisionState h).1) :=
    ⟨fun _ _ => MeasurableSet.of_discrete, fun _ _ => calibrated _⟩
  refine ⟨Bool, inferInstance, toMeasure fairCoin isProbVec_fairCoin, inferInstance,
    fun z => G z.1, sampler, blame_eq_of_ae sampler.fibres (fun none => ?_)
      (Filter.Eventually.of_forall fun u hu => ?_)⟩
  · have mass := sampler.run_law (n := T + 1) (h := []) (by simp) s
    rw [measureReal_def, none, ENNReal.toReal_zero, traceMass_prod] at mass
    exact (Finset.prod_pos fun i _ => by simp).ne mass
  · have run := ((rollout_of_first (G := fun _ z => G z) (fun _ => rfl) u s).mp hu).2 ⟨0, hT⟩
    rw [Fin.val_zero, rollout_changed_of_first (G := fun _ z => G z)
      (f := fun h => G (decisionState h).1) (fun _ => rfl), averageScore_decision hT]
    congr 1
    rw [eq_iff_iff]
    exact decision_bits run

end WhichStep.Replay.Examples
