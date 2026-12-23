module

public import WhichStep.Replay.LongRunsNPHardAgent
public import WhichStep.Replay.RescueCoins

/-! # The agent of a graph for long runs: its least rescue probability

`roleTable n E` is the agent of a graph with `k` edges (`LongRunsNPHardStatement.lean`). Suppose
that a best assignment of three colours leaves `b` edges with two ends of one colour. This file
proves that the least chance that the run fails and its replay succeeds is `b / (32 k)`
(`roleRescueMinimum`).

*The bound.* If the claims of the run and of the replay do not fit, then the run tosses its coin at
another step than the replay tosses its two coins. So the chance of a rescue is `1 / 8` for every
sampler (`price_le`). The claims do not fit with probability at least `b / (4 k)`
(`HasRoleSteps.le_pairMean`).

*The sampler.* Its noise is finite: a fair bit, a uniform test and a uniform permutation of the
colours. At every step it reads the number of the step, the state and this noise (`roleAnswer`). At
the first steps it plays a best colouring, and later all coins of a step are the bit in its noise.
So claims that fit cost nothing (`price_roleSteps`).
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open scoped Finset
open Basic.Probability (pushMass_id uniformVec_apply)
open Basic.Sampling (IsCalibrated)
open Basic.Sequence (traceMass_prod)

universe v

variable {n : ℕ} {E : List (ℕ × ℕ)}

/-! ### What claims that do not fit cost -/

/-- The run after its claim that the vertex `v` has the colour `x` at the place `s`. -/
abbrev runClaims (n : ℕ) (E : List (ℕ × ℕ)) (s : Bool) (v : Fin n) (x : Fin 3) :
    List (Fin (roleTable n E).tokens) :=
  [roleName n E (.bit false)] ++ [roleName n E (.bit s)] ++ [roleName n E (.vertex v)] ++
    [roleName n E (.colour x)]

/-- The replay after its claims that the places of the test `i` have the colours `y`. -/
abbrev replayClaims (n : ℕ) (E : List (ℕ × ℕ)) (i : Fin E.length × Bool) (y : Fin 3 × Fin 3) :
    List (Fin (roleTable n E).tokens) :=
  [roleName n E (.bit true)] ++ [roleName n E .blank] ++ [roleName n E (.test i)] ++
    [roleName n E (.colours y)]

section Price

variable (ends : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (s : Bool) (v : Fin n) (x : Fin 3)
  (i : Fin E.length × Bool) (y : Fin 3 × Fin 3)

/-- The step with the coin of the run, counted from the first step that can have a coin. -/
private abbrev runCoins : Finset ℕ := {claimNumber s v x, claimNumber s v x}

/-- The steps with the coins of the replay, counted from the first step that can have a coin. -/
private abbrev replayCoins : Finset ℕ :=
  {claimNumber false (placeVertex (firstEnd ends) (secondEnd ends) i false) y.1,
    claimNumber true (placeVertex (firstEnd ends) (secondEnd ends) i true) y.2}

private theorem runCoins_subset : runCoins s v x ⊆ Finset.range (6 * n) := by
  intro j hj
  rw [runCoins, Finset.pair_eq_singleton, Finset.mem_singleton] at hj
  exact hj ▸ Finset.mem_range.mpr (claimNumber_lt s v x)

private theorem replayCoins_subset : replayCoins ends i y ⊆ Finset.range (6 * n) := by
  intro j hj
  rw [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl <;> exact Finset.mem_range.mpr (claimNumber_lt _ _ _)

/-- With three coins at different steps the replay succeeds after a failed run with probability
`1 / 8`. If the coin of the run is also a coin of the replay, a common coin makes this zero. -/
private theorem coins_value :
    (1 : ℝ) * (1 / 2) ^ #(replayCoins ends i y) -
      1 * 1 * (1 / 2) ^ #(runCoins s v x ∪ replayCoins ends i y) =
        if v = placeVertex (firstEnd ends) (secondEnd ends) i s ∧ x = placeColour y s then 0
        else 1 / 8 := by
  have two : #(replayCoins ends i y) = 2 :=
    Finset.card_pair fun eq => Bool.false_ne_true (claimNumber_inj.mp eq).1
  have union : runCoins s v x ∪ replayCoins ends i y =
      insert (claimNumber s v x) (replayCoins ends i y) := by
    rw [runCoins, Finset.pair_eq_singleton, Finset.singleton_union]
  have mem : claimNumber s v x ∈ replayCoins ends i y ↔
      v = placeVertex (firstEnd ends) (secondEnd ends) i s ∧ x = placeColour y s := by
    rw [Finset.mem_insert, Finset.mem_singleton, claimNumber_inj, claimNumber_inj]
    cases s <;> simp [placeColour]
  rw [union, two]
  by_cases fits : v = placeVertex (firstEnd ends) (secondEnd ends) i s ∧ x = placeColour y s
  · rw [Finset.insert_eq_of_mem (mem.mpr fits), two, ite_eq_left fits]
    norm_num
  · rw [Finset.card_insert_of_notMem fun h => fits (mem.mp h), two, ite_eq_right fits]
    norm_num

private theorem outcome_nonneg (h : List (Fin (roleTable n E).tokens)) :
    0 ≤ (roleTable n E).agent.outcome h := by
  rw [StateAgent.outcome]
  split_ifs <;> norm_num

/-- **Claims that do not fit cost an eighth, for every sampler.** -/
theorem price_le {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
    {f : List (Fin (roleTable n E).tokens) → U → Fin (roleTable n E).tokens}
    (hf : IsSampler (roleTable n E).agent.kernel (6 * n + 4) μ f) :
    (if v = placeVertex (firstEnd ends) (secondEnd ends) i s ∧ x = placeColour y s then 0
      else 1 / 8) ≤ pairMean μ f (rescues (roleTable n E).agent.outcome) (6 * n)
        (runClaims n E s v x) (replayClaims n E i y) := by
  have pos : 0 < E.length := i.1.pos
  have run := (stores_run (E := E) s v x).2.2.2
  have replay := (stores_replay ends i y).2.2.2
  have key := (rescue_coins (good := roleFactor) (p := 1 / 2) (A := runCoins s v x)
    (B := replayCoins ends i y) (m := 6 * n) hf outcome_append outcome_nonneg
    (fun b => by rw [roleFactor]; split_ifs <;> norm_num) (by norm_num) (runCoins_subset s v x)
    (replayCoins_subset ends i y) (by change 4 + 6 * n ≤ 6 * n + 4; omega)
    (by change 4 + 6 * n ≤ 6 * n + 4; omega) (fun t _ => run.coins pos rfl t)
    fun t _ => replay.coins pos rfl t).1
  rw [run.outcome_eq, replay.outcome_eq, ite_eq_right Bool.false_ne_true] at key
  exact (coins_value ends s v x i y).ge.trans key

end Price

/-! ### The sampler -/

section Sampler

variable [Nonempty (Fin E.length)] (ends : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (χ : ℕ → Fin 3)
  (ψ : ∀ i : Fin E.length × Bool, AllowedColours 3 i.2)

/-- The test with the number `w`. -/
def testOf (E : List (ℕ × ℕ)) [Nonempty (Fin E.length)] (w : ℕ) : Fin E.length × Bool :=
  (⟨w / 2 % E.length, Nat.mod_lt _ (Fin.pos_iff_nonempty.mpr inferInstance)⟩, decide (w % 2 = 1))

theorem testOf_number (i : Fin E.length × Bool) : testOf E (2 * i.1 + i.2.toNat) = i := by
  obtain ⟨e, t⟩ := i
  have lt := e.isLt
  have small := t.toNat_le
  refine Prod.ext (Fin.ext ?_) ?_
  · change (2 * (e : ℕ) + t.toNat) / 2 % E.length = e
    rw [show (2 * (e : ℕ) + t.toNat) / 2 = e by omega, Nat.mod_eq_of_lt lt]
  · change decide ((2 * (e : ℕ) + t.toNat) % 2 = 1) = t
    cases t <;> simp [Nat.add_mod]

/-- The answer of the sampler at step `r` after the stored numbers `u` and `w`, for the noise `z`.
The noise is a bit, a test and a permutation of the colours. The run gives every vertex its colour
in `χ`, and the replay gives the places of the tests the colours `ψ`. The permutation moves all
colours together. All coins of one step are the bit in the noise. -/
def roleAnswer (r u w : ℕ) (z : RoleNoise 3 (Fin E.length)) : Fin (roleTable n E).tokens :=
  if r = 0 ∨ r = 1 ∧ u = 0 then roleName n E (.bit z.1)
  else if r = 1 then roleName n E .blank
  else if r = 2 then
    if u = 0 then
      roleName n E (.vertex (placeVertex (firstEnd ends) (secondEnd ends) z.2.1 (decide (w ≠ 0))))
    else roleName n E (.test z.2.1)
  else if r = 3 then
    if u = 0 then roleName n E (.colour (z.2.2 (χ (w / 2))))
    else roleName n E (.colours (z.2.2 (ψ (testOf E w)).1.1, z.2.2 (ψ (testOf E w)).1.2))
  else if r = u + 4 ∨ r = w + 4 then roleCoin n E z.1
  else roleName n E .blank

/-- The sampler reads the number of the step, the state and the noise. -/
noncomputable def roleSteps (h : List (Fin (roleTable n E).tokens)) :
    RoleNoise 3 (Fin E.length) → Fin (roleTable n E).tokens :=
  roleAnswer ends χ ψ h.length (((roleTable n E).agent.state h : ℕ) / 2 / roleSize n E)
    (((roleTable n E).agent.state h : ℕ) / 2 % roleSize n E)

variable {ends χ ψ} {h : List (Fin (roleTable n E).tokens)} {u w : ℕ} {failed : Bool}

theorem Stores.roleSteps_eq (st : Stores h u w failed) :
    roleSteps ends χ ψ h = roleAnswer ends χ ψ h.length u w := by
  rw [roleSteps, st.first, st.second]

theorem readsState_roleSteps : (roleTable n E).agent.ReadsState (roleSteps ends χ ψ) :=
  fun h h' len same => by rw [roleSteps, roleSteps, len, same]

/-- The steps play the colouring `χ`. -/
theorem playsColouring_roleSteps : PlaysColouring (firstEnd ends) (secondEnd ends) (roleName n E)
    [roleName n E (.bit false)] [roleName n E (.bit true)] (fun v : Fin n => χ v) ψ
    (roleSteps ends χ ψ) := by
  obtain ⟨e₀⟩ := ‹Nonempty (Fin E.length)›
  have _ : Nonempty (Fin E.length) := ⟨e₀⟩
  refine ⟨fun z => ?_, fun z => ?_, fun s z => ?_, fun z => ?_, fun s v z => ?_, fun i z => ?_⟩
  · rw [(stores_run false (firstEnd ends e₀) 0).1.roleSteps_eq]
    change roleAnswer ends χ ψ 1 0 0 z = _
    rw [roleAnswer, ite_eq_left (.inr ⟨rfl, rfl⟩)]
  · rw [(stores_replay ends (e₀, false) (0, 0)).1.roleSteps_eq]
    change roleAnswer ends χ ψ 1 1 0 z = _
    rw [roleAnswer, ite_eq_right (by omega), ite_eq_left rfl]
  · rw [(stores_run s (firstEnd ends e₀) 0).2.1.roleSteps_eq]
    change roleAnswer ends χ ψ 2 0 s.toNat z = _
    rw [roleAnswer, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
      ite_eq_left rfl]
    cases s <;> rfl
  · rw [(stores_replay ends (e₀, false) (0, 0)).2.1.roleSteps_eq]
    change roleAnswer ends χ ψ 2 1 0 z = _
    rw [roleAnswer, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
      ite_eq_right one_ne_zero]
  · have half : (2 * (v : ℕ) + s.toNat) / 2 = v := by
      have := s.toNat_le
      omega
    rw [(stores_run s v 0).2.2.1.roleSteps_eq]
    change roleAnswer ends χ ψ 3 0 (2 * v + s.toNat) z = _
    rw [roleAnswer, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left rfl, ite_eq_left rfl, half]
  · rw [(stores_replay ends i (0, 0)).2.2.1.roleSteps_eq]
    change roleAnswer ends χ ψ 3 1 (2 * i.1 + i.2.toNat) z = _
    rw [roleAnswer, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left rfl, ite_eq_right one_ne_zero, testOf_number]

/-- The later answers of the sampler: at a step with a coin its factor is the bit in the noise. -/
theorem Stores.factor_roleSteps (st : Stores h u w failed) (four : h.length = 4)
    (t : List (Fin (roleTable n E).tokens)) (z : RoleNoise 3 (Fin E.length)) :
    roleFactor (roleSteps ends χ ψ (h ++ t) z) =
      if t.length ∈ ({u, w} : Finset ℕ) ∧ z.1 = false then 0 else 1 := by
  obtain ⟨failed', st'⟩ := st.append_late four.ge t
  have len : (h ++ t).length = t.length + 4 := by
    rw [List.length_append, four, add_comm]
  rw [st'.roleSteps_eq, len, roleAnswer, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]
  by_cases mem : t.length ∈ ({u, w} : Finset ℕ)
  · have coin : t.length + 4 = u + 4 ∨ t.length + 4 = w + 4 := by
      simpa using mem
    rw [ite_eq_left coin, roleFactor_coin]
    cases z.1 <;> simp only [mem, true_and, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
  · have none : ¬(t.length + 4 = u + 4 ∨ t.length + 4 = w + 4) := by
      simpa using mem
    rw [ite_eq_right none, ite_eq_right fun both => mem both.1, roleFactor_name]

variable [MeasurableSpace (RoleNoise 3 (Fin E.length))]
  [MeasurableSingletonClass (RoleNoise 3 (Fin E.length))]

/-- After every step and all stored numbers the answer has the law in the row of the table. -/
theorem isCalibrated_roleAnswer (r u w : ℕ) :
    IsCalibrated (roleLaw 3 (Fin E.length)) (roleAnswer ends χ ψ r u w) (roleRow n E r u w) := by
  have pos : 0 < E.length := Fin.pos_iff_nonempty.mpr inferInstance
  unfold roleAnswer
  split_ifs with bit blank two run three run' coin
  · rw [row_bit pos bit]
    exact isCalibrated_noiseBit fun s => roleName n E (.bit s)
  · subst blank
    rw [row_blank pos fun hu => bit (.inr ⟨rfl, hu⟩)]
    exact isCalibrated_const _ _
  · subst two run
    rw [row_vertex pos ends w]
    exact isCalibrated_noiseTest fun i => roleName n E
      (.vertex (placeVertex (firstEnd ends) (secondEnd ends) i (decide (w ≠ 0))))
  · subst two
    rw [row_test pos run]
    exact isCalibrated_noiseTest fun i => roleName n E (.test i)
  · subst three run'
    rw [row_colour pos w]
    exact isCalibrated_noiseColour (χ (w / 2)) fun x => roleName n E (.colour x)
  · subst three
    rw [row_colours pos run' (testOf E w).2 (by simp [testOf])]
    exact isCalibrated_noiseColours (ψ (testOf E w)) fun y => roleName n E (.colours y)
  · rw [row_coin pos coin]
    exact isCalibrated_noiseBit (roleCoin n E)
  · rw [row_rest pos (by omega) coin]
    exact isCalibrated_const _ _

/-- The steps are a sampler for the agent. -/
theorem isSampler_roleSteps (T : ℕ) : IsSampler (roleTable n E).agent.kernel T
    (roleLaw 3 (Fin E.length)) (roleSteps ends χ ψ) := by
  refine ⟨fun h => measurableFibres_noise _, fun h _ => ?_⟩
  obtain ⟨u, w, failed, st⟩ := exists_stores h
  rw [st.kernel_eq, st.roleSteps_eq]
  exact isCalibrated_roleAnswer h.length u w

/-- **Claims that fit cost nothing for this sampler,** and claims that do not fit cost an eighth. -/
theorem price_roleSteps (s : Bool) (v : Fin n) (x : Fin 3) (i : Fin E.length × Bool)
    (y : Fin 3 × Fin 3) :
    pairMean (roleLaw 3 (Fin E.length)) (roleSteps ends χ ψ)
      (rescues (roleTable n E).agent.outcome) (6 * n) (runClaims n E s v x)
      (replayClaims n E i y) =
        if v = placeVertex (firstEnd ends) (secondEnd ends) i s ∧ x = placeColour y s then 0
        else 1 / 8 := by
  have run := (stores_run (E := E) s v x).2.2.2
  have replay := (stores_replay ends i y).2.2.2
  have law : (roleLaw 3 (Fin E.length)).real {z | z.1 = true} = 1 / 2 := by
    have key := isCalibrated_noiseBit (c := 3) (E := Fin E.length) id true
    rw [pushMass_id, uniformVec_apply, Fintype.card_bool, Nat.cast_ofNat] at key
    exact key
  have key := rescue_common_coin (f := roleSteps ends χ ψ) (good := roleFactor) (p := 1 / 2)
    (A := runCoins s v x) (B := replayCoins ends i y) (m := 6 * n)
    (fun h => measurableFibres_noise _) outcome_append outcome_nonneg (runCoins_subset s v x)
    (replayCoins_subset ends i y) (β := fun z => z.1) (measurableFibres_noise _) law
    (fun t _ z => run.factor_roleSteps rfl t z) fun t _ z => replay.factor_roleSteps rfl t z
  rw [run.outcome_eq, replay.outcome_eq, ite_eq_right Bool.false_ne_true] at key
  exact key.trans (coins_value ends s v x i y)

end Sampler

/-! ### The least chance -/

/-- The question about the agent of a graph with at least one edge is well-posed. -/
theorem isOneChange_roleTable (ne : E ≠ []) (ends : ∀ e ∈ E, e.1 < n ∧ e.2 < n) :
    (roleTable n E).IsOneChange (6 * n + 3) (fun _ : Fin (0 + 1) => recordedToken n E)
      (newToken n E) := by
  have pos : 0 < E.length := List.length_pos_iff.mpr ne
  have _ : Nonempty (Fin E.length) := ⟨⟨0, pos⟩⟩
  let _ : MeasurableSpace (RoleNoise 3 (Fin E.length)) := ⊤
  have _ : MeasurableSingletonClass (RoleNoise 3 (Fin E.length)) := ⟨fun _ => trivial⟩
  obtain ⟨ψ, -⟩ := exists_testColours (Nat.le_succ 2) (firstEnd ends) (secondEnd ends) fun _ => 0
  refine ⟨fun r _ x => ?_, ?_, ?_, fun eq => ?_⟩
  · exact (isCalibrated_roleAnswer (ends := ends) (χ := fun _ => 0) (ψ := ψ) r
      ((x : ℕ) / 2 / roleSize n E) ((x : ℕ) / 2 % roleSize n E)).isProbVec
        (measurableFibres_noise _)
  · change 6 * n + 4 = 0 + 1 + (6 * n + 3)
    omega
  · rw [traceMass_prod]
    refine Finset.prod_pos fun i _ => ?_
    obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    change 0 < (roleTable n E).agent.kernel [] (recordedToken n E)
    rw [stores_nil.kernel_eq]
    change 0 < ((3 * E.length : ℕ) : ℝ) / (6 * E.length : ℕ)
    have : (0 : ℝ) < E.length := by exact_mod_cast pos
    push_cast
    positivity
  · have := congrArg Fin.val eq
    simp [newToken, recordedToken] at this

/-- **The exact least rescue probability of the agent of a graph.** -/
theorem roleRescueMinimum : RoleRescueMinimum.{v} := by
  intro n E ne ends
  have pos : 0 < E.length := List.length_pos_iff.mpr ne
  have _ : Nonempty (Fin E.length) := ⟨⟨0, pos⟩⟩
  refine ⟨isOneChange_roleTable ne ends, ?_⟩
  obtain ⟨b, ⟨χ, hχ⟩, least⟩ : ∃ b, IsLeast (Set.range fun χ : ℕ → Fin 3 =>
      E.countP fun e => χ e.1 = χ e.2) b :=
    ⟨_, Nat.sInf_mem (Set.range_nonempty _), fun _ mem => Nat.sInf_le mem⟩
  have count (χ : ℕ → Fin 3) : badEdges (firstEnd ends) (secondEnd ends) (fun v : Fin n => χ v) =
      E.countP fun e => χ e.1 = χ e.2 :=
    (countP_eq_card_places E fun e => χ e.1 = χ e.2).symm
  refine ⟨b, ⟨⟨χ, hχ⟩, least⟩, ?_, ?_⟩
  · let _ : MeasurableSpace (RoleNoise 3 (Fin E.length)) := ⊤
    have _ : MeasurableSingletonClass (RoleNoise 3 (Fin E.length)) := ⟨fun _ => trivial⟩
    obtain ⟨ψ, hψ⟩ := exists_testColours (Nat.le_succ 2) (firstEnd ends) (secondEnd ends)
      fun v : Fin n => χ v
    refine ⟨RoleNoise 3 (Fin E.length), inferInstance, roleLaw 3 (Fin E.length),
      roleSteps ends χ ψ, inferInstance, inferInstance, isSampler_roleSteps _,
      readsState_roleSteps, ?_⟩
    have key := (playsColouring_roleSteps (ends := ends) (χ := χ) (ψ := ψ)).pairMean_eq hψ
      (q := rescues (roleTable n E).agent.outcome) (m := 6 * n) (r := 1 / 8)
      fun s v x i y _ => price_roleSteps s v x i y
    rw [count, Fintype.card_fin] at key
    refine key.trans ?_
    rw [show (E.countP fun e => χ e.1 = χ e.2) = b from hχ]
    ring
  · intro U _ μ _ f hf
    have key := (hasRoleSteps_roleTable pos ends).le_pairMean hf
      (q := rescues (roleTable n E).agent.outcome) (m := 6 * n) (r := 1 / 8)
      (by change 1 + 3 ≤ 6 * n + 4; omega) (by change 1 + 3 ≤ 6 * n + 4; omega) (by norm_num)
      (fun s v x i y _ => price_le ends s v x i y hf) (b := b) fun χ' => by
        let χ₀ : ℕ → Fin 3 := fun v => if hv : v < n then χ' ⟨v, hv⟩ else 0
        have agrees : (fun v : Fin n => χ₀ v) = χ' := funext fun v => dite_eq_left v.isLt
        exact (least (Set.mem_range_self χ₀)).trans_eq (agrees ▸ (count χ₀).symm)
    rw [Fintype.card_fin] at key
    exact le_trans (le_of_eq (by ring)) key

end WhichStep.Replay
