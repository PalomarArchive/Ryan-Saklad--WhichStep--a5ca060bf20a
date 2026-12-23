module

public import WhichStep.Joint.LinkedPathsClear
public import WhichStep.Joint.NessRate
public import WhichStep.Joint.RowLawStatement

/-! # A half becomes zero

An agent writes three bits `A`, `B` and `C`. All bits are fair, except that `B` is `1` with
probability `3 / 4` after `A = 1`. The system accepts if `A = B = 1`, and the recorded run is
`000`. Editing step `A` saves the run exactly if the reply `B_1` after `A = 1` is `1`.

* With independent steps the run tells something about `B_1` only through `B_0 = 0`. The chance of
  `B_1 = 1` given the run is every number from `1 / 2` to `1`.
* With linked steps it is every number from `0` to `1`. Let `A`, `B_0` and the four bits `C_ab` be
  independent and fair, and let `B_1 = 0` exactly if `B_0 = C_00 = 0`. No single run, with or
  without overwritten tokens, sees `B_0`, `B_1` and `C_00` together. Given `000` the reply `B_1` is
  `0` for sure.

So the least chance of blaming step `A` over samplers and refinements falls from `1 / 2` to `0`.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Replay Structural Linked

namespace Linked

/-! ### The agent -/

/-- The law of the next bit. After `1` the second bit is `1` with probability `3 / 4`, and all other
bits are fair. -/
noncomputable def coin : TokenKernel Bool := fun h b =>
  if h = [true] then (if b then 3 / 4 else 1 / 4) else 1 / 2

/-- The recorded run `000`. -/
def zeros : Fin 3 → Bool := fun _ => false

/-- The system accepts if the first two bits are `1`. -/
def accept (h : List Bool) : Bool := h.getD 0 false && h.getD 1 false

/-- The group of the first step alone. -/
abbrev stepA : Finset (Fin 3) := {0}

/-- Six bits `A`, `B_0`, `C_00`, `C_01`, `C_10`, `C_11`. -/
abbrev Bits : Type := Bool × Bool × Bool × Bool × Bool × Bool

/-- The answers read off six bits. The reply `B_1` after `1` is `0` exactly if `B_0 = C_00 = 0`. -/
def reply : List Bool → Bits → Bool
  | [], (a, _) => a
  | [false], (_, b, _) => b
  | [true], (_, b, c, _) => b || c
  | [false, false], (_, _, c, _) => c
  | [false, true], (_, _, _, c, _) => c
  | [true, false], (_, _, _, _, c, _) => c
  | [true, true], (_, _, _, _, _, c) => c
  | _, _ => false

theorem isProbVec_bits : IsProbVec fun _ : Bits => (1 / 64 : ℝ) := by
  refine ⟨fun _ => by norm_num, ?_⟩
  rw [Finset.sum_const, Finset.card_univ, show Fintype.card Bits = 64 from rfl]
  norm_num

/-- Six independent fair bits. Every step reads the same six bits. -/
noncomputable def sixBits : Measure (Fin 3 → Bits) :=
  (toMeasure (fun _ : Bits => (1 / 64 : ℝ)) isProbVec_bits).map fun w _ => w

/-! ### The statement -/

/-- The probabilities of a verdict given the recorded run, over all samplers with independent steps
and all refinements of the agent model. -/
def independentRefinedValues {V : Type} [Inhabited V] {T : ℕ} (K : TokenKernel V)
    (s : Fin T → V) (g : List V → Bool) (E : Verdict V T) : Set ℝ :=
  {p | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (f : List V → Ω → V)
      (ν : Type) (W : ν → Type)
      (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
    IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧
      Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧ onRun μ f s (E N) = p}

end Linked

/-- **A half becomes zero.** Changing `A` succeeds in `3 / 4` of fresh reruns. Step `A` passes
exactly if the reply after `1` is `1`. For independent steps the chance of this given the run `000`
takes all values from `1 / 2` to `1`, and for linked steps all values from `0` to `1`. The six fair
bits give a linked sampler with the value `0`. So the two marks are `0` and `1 / 8`, the
probability of the run. The least chance of blaming step `A`, over samplers and refinements and
under each definition, is `1 / 2` for independent steps and `0` for linked steps. -/
def LinkedHalf : Prop :=
  rerunBlame coin (fun h => if accept h then 1 else 0) zeros 0 true = 3 / 4 ∧
  (∀ u, Legal coin zeros u → (Pass accept stepA u ↔ u [true] = true)) ∧
  attainable coin zeros (Pass accept stepA) = Set.Icc (1 / 2) 1 ∧
  linkedValues coin zeros (Pass accept stepA) = Set.Icc 0 1 ∧
  (IsProbabilityMeasure sixBits ∧ LooksRight coin 0 sixBits reply ∧
    onLinkedRun sixBits reply zeros (Pass accept stepA) = 0) ∧
  (lower coin zeros (Repairs zeros accept stepA) 3 [] [] = 0 ∧
    upper coin zeros (Repairs zeros accept stepA) 3 [] [] = 1 / 8 ∧
    recordMass coin zeros [] = 1 / 8) ∧
  ∀ v : Version,
    IsLeast (independentRefinedValues coin zeros accept fun N u => 0 ∈ members N v u) (1 / 2) ∧
    IsLeast (refinedValues coin zeros accept fun N u => 0 ∈ members N v u) 0

namespace Linked

/-! ### The agent and the pass test -/

/-- Every bit has positive probability at every history. -/
theorem coin_pos (h : List Bool) (b : Bool) : 0 < coin h b := by
  unfold coin
  split_ifs <;> norm_num

/-- The probabilities of the two bits add up to one. -/
theorem coin_stochastic : IsRowStochastic coin := fun h =>
  ⟨fun b => (coin_pos h b).le, by unfold coin; split_ifs <;> norm_num⟩

/-- The run `000` has positive probability. -/
theorem zeros_observed : Observed coin zeros := fun _ => coin_pos _ _

theorem before_one (x : Fin 3 → Bool) : before [] x 1 = [x 0] := by
  simp [before, List.ofFn_succ]

theorem before_two (x : Fin 3 → Bool) : before [] x 2 = [x 0, x 1] := by
  simp [before, List.ofFn_succ]

theorem before_nil_zero (x : Fin 3 → Bool) : before [] x 0 = [] := before_zero [] x

/-- The run `000` has probability `1 / 8`. -/
theorem recordMass_zeros : recordMass coin zeros [] = 1 / 8 := by
  rw [recordMass_nil, Fin.prod_univ_three, before_nil_zero, before_one, before_two]
  norm_num [coin, zeros]

/-- Editing step `A` saves the run exactly if the reply after `1` is `1`. -/
theorem pass_accept_iff {u : List Bool → Bool} (fact : Factual zeros u) :
    Pass accept stepA u ↔ u [true] = true := by
  rw [pass_iff_somePath rfl fact]
  constructor
  · rintro ⟨x, win, inside⟩
    have both : x 0 = true ∧ x 1 = true := by simpa [accept] using win
    by_contra no
    have edited : (1 : Fin 3) ∈ edits zeros x (answers u x) := by
      refine ⟨by simp [both.2, zeros], ?_⟩
      rw [answers, before_one, both.1, both.2]
      exact fun e => no e.symm
    simpa using inside edited
  · intro yes
    refine ⟨![true, true, u [true, true]], by simp [accept], fun i edited => ?_⟩
    fin_cases i
    · simp
    · exact (edited.2 (by simp [answers, before_one, yes])).elim
    · exact (edited.2 (by simp [answers, before_two])).elim

/-- Changing `A` succeeds in `3 / 4` of fresh reruns. -/
theorem rerun_accept :
    rerunBlame coin (fun h => if accept h then 1 else 0) zeros 0 true = 3 / 4 := by
  change value coin _ 2 [true] = 3 / 4
  rw [value_one_step, Fintype.sum_bool, value_one_step, value_one_step]
  simp [value, Basic.Decision.expectation, coin, accept]

/-! ### Six fair bits -/

/-- Four times the law of the next bit. -/
def weight (h : List Bool) (b : Bool) : ℕ := if h = [true] then (if b then 3 else 1) else 2

/-- The law of the next bit in quarters. -/
theorem coin_eq_weight (h : List Bool) (b : Bool) : coin h b = weight h b / 4 := by
  unfold coin weight
  split_ifs <;> norm_num

/-- Along every path the six bits give each triple of answers as often as the kernel asks. -/
theorem reply_count : ∀ a b y₀ y₁ y₂ : Bool,
    (Finset.univ.filter fun w : Bits =>
      reply [] w = y₀ ∧ reply [a] w = y₁ ∧ reply [a, b] w = y₂).card =
        weight [] y₀ * weight [a] y₁ * weight [a, b] y₂ := by
  decide

/-- The probability of an event counts the values of the six bits that give it. -/
theorem sixBits_real (S : Set (Fin 3 → Bits)) :
    sixBits.real S = eventMass (fun _ : Bits => (1 / 64 : ℝ)) {w | (fun _ => w) ∈ S} := by
  rw [sixBits, map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete,
    toMeasure_real]
  rfl

theorem isProbabilityMeasure_sixBits : IsProbabilityMeasure sixBits :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

/-- The six bits look right: every single run has the law of the kernel, also if some of its tokens
are overwritten. -/
theorem sixBits_looksRight : LooksRight coin 0 sixBits reply where
  fibres _ _ := MeasurableSet.of_discrete
  law h hh x y := by
    classical
    obtain rfl : h = [] := List.length_eq_zero_iff.mp hh
    have same : {w : Bits | (fun _ => w) ∈
        {u : Fin 3 → Bits | ∀ r, reply (before [] x r) (u r) = y r}} =
          {w | reply [] w = y 0 ∧ reply [x 0] w = y 1 ∧ reply [x 0, x 1] w = y 2} := by
      ext w
      simp [Fin.forall_fin_succ, before_nil_zero, before_one, before_two]
    have count := congrArg (Nat.cast (R := ℝ)) (reply_count (x 0) (x 1) (y 0) (y 1) (y 2))
    push_cast at count
    rw [sixBits_real, same, eventMass_def]
    simp only [Set.mem_ofPred_eq]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Fin.prod_univ_three,
      before_nil_zero, before_one, before_two, coin_eq_weight, coin_eq_weight, coin_eq_weight]
    rw [show ((Finset.univ.filter fun w : Bits =>
      reply [] w = y 0 ∧ reply [x 0] w = y 1 ∧ reply [x 0, x 1] w = y 2).card : ℝ) = _ by
        convert count]
    ring

/-- Given `000`, the reply after `1` is `0` for sure. -/
theorem sixBits_never : onLinkedRun sixBits reply zeros (Pass accept stepA) = 0 := by
  have _ := isProbabilityMeasure_sixBits
  rw [onLinkedRun_congr sixBits_looksRight.fibres fun u hu => pass_accept_iff hu, onLinkedRun,
    measureReal_cond_eq_div _ MeasurableSet.of_discrete, sixBits_real]
  have never : {w : Bits | (fun _ => w) ∈ {u : Fin 3 → Bits | rollout reply [] 3 u = zeros} ∩
      {u | response reply u [true] = true}} = ∅ := by
    ext w
    refine iff_of_false ?_ id
    rintro ⟨run, yes⟩
    have all := (rollout_eq_iff _ _ _ _ _).mp run
    have second := all 1
    have third := all 2
    rw [before_one] at second
    rw [before_two] at third
    simp_all [response, zeros, reply]
  rw [never, eventMass_empty, zero_div]

/-! ### Independent steps -/

section Independent

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : List Bool → Ω → Bool}

/-- For independent steps only the two replies of the second step matter. -/
theorem onRun_accept (hf : IsSampler coin 3 μ f) : onRun μ f zeros (Pass accept stepA) =
    2 * μ.real {z | f [false] z = false ∧ f [true] z = true} := by
  rw [onRun_eq_onLinkedRun, onLinkedRun_congr hf.fibres fun u hu => pass_accept_iff hu,
    onLinkedRun, measureReal_cond_eq_div _ (measurableFibres_rollout f hf.fibres [] 3 zeros),
    run_probability hf]
  let B : Fin 3 → Set Ω := ![{z | f [] z = false},
    {z | f [false] z = false ∧ f [true] z = true}, {z | f [false, false] z = false}]
  have box : {w : Fin 3 → Ω | rollout f [] 3 w = zeros} ∩ {w | response f w [true] = true} =
      Set.univ.pi B := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, rollout_eq_iff, Set.mem_pi, Set.mem_univ,
      true_implies, Fin.forall_fin_succ, before_nil_zero, Fin.succ_zero_eq_one, before_one,
      Fin.succ_one_eq_two, before_two, B]
    simp [zeros, response]
    tauto
  have one : μ.real {z | f [] z = false} = 1 / 2 := by
    rw [hf.law [] (by simp) false]
    simp [coin]
  have three : μ.real {z | f [false, false] z = false} = 1 / 2 := by
    rw [hf.law [false, false] (by simp) false]
    simp [coin]
  rw [box, tape_box, Fin.prod_univ_three, Fin.prod_univ_three, before_nil_zero, before_one,
    before_two]
  change μ.real {z | f [] z = false} * μ.real {z | f [false] z = false ∧ f [true] z = true} *
    μ.real {z | f [false, false] z = false} / _ = _
  rw [one, three]
  norm_num [coin, zeros]
  ring

/-- The two replies of the second step have fixed laws, so their joint law leaves only this room. -/
theorem second_step_range (hf : IsSampler coin 3 μ f) :
    μ.real {z | f [false] z = false ∧ f [true] z = true} ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := by
  have zero : μ.real {z | f [false] z = false} = 1 / 2 := by
    rw [hf.law [false] (by simp) false]
    simp [coin]
  have other : μ.real {z | f [true] z = false} = 1 / 4 := by
    rw [hf.law [true] (by simp) false]
    simp [coin]
  constructor
  · have cover : {z | f [false] z = false} ⊆
        {z | f [false] z = false ∧ f [true] z = true} ∪ {z | f [true] z = false} := by
      intro z hz
      by_cases h : f [true] z = true
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr (by simpa using h)
    have le := (measureReal_mono (μ := μ) cover).trans (measureReal_union_le _ _)
    rw [zero, other] at le
    linarith
  · rw [← zero]
    exact measureReal_mono fun z hz => hz.1

end Independent

/-- The histories of the second step. -/
abbrev Second : Type := List.Vector Bool (1 : Fin 3)

/-- The history of the second step after the bit `b`. -/
def after (b : Bool) : Second := ⟨[b], rfl⟩

/-- The second step has exactly these two histories. -/
theorem after_bijective : Function.Bijective after := by
  refine ⟨fun a b e => ?_, fun h => ?_⟩
  · simpa [after] using congrArg (fun h : Second => h.1) e
  · obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp h.2
    exact ⟨b, Subtype.ext hb.symm⟩

/-- Every value in this room occurs for a sampler with independent steps. -/
theorem exists_second_step {t : ℝ} (ht : t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (f : List Bool → Ω → Bool),
      IsProbabilityMeasure μ ∧ IsSampler coin 3 μ f ∧
        μ.real {z | f [false] z = false ∧ f [true] z = true} = t := by
  classical
  let B (h : Second) : Set Bool := {b | b = h.1.headD false}
  have mass (b : Bool) :
      eventMass (coin (after b).1) (B (after b)) = if b then 3 / 4 else 1 / 2 := by
    cases b <;> simp [B, after, eventMass_def, coin]
  have _ : Nonempty Second := ⟨after false⟩
  obtain ⟨J, hJ, joint⟩ := exists_coupling_between (p := fun h : Second => coin h.1)
    (fun h => coin_stochastic h.1) B (t := t)
    (by
      rw [← (Equiv.ofBijective after after_bijective).sum_comp, Fintype.sum_bool]
      simp only [Equiv.ofBijective_apply, mass]
      norm_num
      linarith [ht.1])
    (le_ciInf fun h => by
      obtain ⟨b, rfl⟩ := after_bijective.2 h
      rw [mass]
      split_ifs <;> linarith [ht.2])
  let m : (r : Fin 3) → (List.Vector Bool r → Bool) → ℝ :=
    Function.update (fun r row => ∏ h, coin h.1 (row h)) 1 J
  have hm (r : Fin 3) : m r ∈ Basic.Compatibility.tablePolytope
      fun h : List.Vector Bool r => coin h.1 := by
    by_cases one : r = 1
    · subst one
      rw [show m 1 = J from Function.update_self _ _ _]
      exact hJ
    · rw [show m r = _ from Function.update_of_ne one _ _]
      exact Basic.Compatibility.independent_mem_tablePolytope
        (fun h : List.Vector Bool r => coin h.1) fun h => coin_stochastic h.1
  obtain ⟨Ω, inst, μ, f, prob, hf, masses⟩ := exists_sampler_of_tables coin_stochastic 3 m hm
  refine ⟨Ω, inst, μ, f, prob, hf, ?_⟩
  have same : {z | f [false] z = false ∧ f [true] z = true} =
      {z | ∀ h : Second, f h.1 z ∈ B h} := by
    ext z
    constructor
    · rintro ⟨zero, one⟩ h
      obtain ⟨b, rfl⟩ := after_bijective.2 h
      cases b
      · exact zero
      · exact one
    · intro all
      exact ⟨all (after false), all (after true)⟩
  have key := masses 1 fun row => ∀ h, row h ∈ B h
  rw [show m 1 = J from Function.update_self _ _ _] at key
  rw [same, ← joint, eventMass_def]
  exact key

/-- For independent steps the chance takes exactly the values from `1 / 2` to `1`. -/
theorem attainable_accept :
    attainable coin zeros (Pass accept stepA) = Set.Icc (1 / 2) 1 := by
  ext p
  constructor
  · rintro ⟨Ω, _, μ, f, _, hf, rfl⟩
    rw [onRun_accept hf]
    have range := second_step_range hf
    exact ⟨by linarith [range.1], by linarith [range.2]⟩
  · rintro ⟨low, high⟩
    obtain ⟨Ω, inst, μ, f, prob, hf, eq⟩ :=
      exists_second_step (t := p / 2) ⟨by linarith, by linarith⟩
    refine ⟨Ω, inst, μ, f, prob, hf, ?_⟩
    rw [onRun_accept hf, eq]
    ring

/-! ### Linked steps -/

/-- The chance for linked steps takes exactly the values between the two marks, divided by the
probability of the run. -/
theorem linkedValues_accept :
    linkedValues coin zeros (Pass accept stepA) =
      Set.Icc (lower coin zeros (Repairs zeros accept stepA) 3 [] [] / recordMass coin zeros [])
        (upper coin zeros (Repairs zeros accept stepA) 3 [] [] / recordMass coin zeros []) :=
  (linkedValues_congr fun _ hu => pass_iff_somePath rfl hu stepA).trans
    (linked_paths coin_stochastic zeros_observed _)

/-- The six fair bits attain the value `0`. -/
theorem zero_mem_linkedValues : (0 : ℝ) ∈ linkedValues coin zeros (Pass accept stepA) :=
  ⟨Bits, inferInstance, sixBits, reply, isProbabilityMeasure_sixBits, sixBits_looksRight,
    sixBits_never⟩

/-- Independent steps already attain the value `1`. -/
theorem one_mem_linkedValues : (1 : ℝ) ∈ linkedValues coin zeros (Pass accept stepA) := by
  have one : (1 : ℝ) ∈ attainable coin zeros (Pass accept stepA) := by
    rw [attainable_accept]
    norm_num
  obtain ⟨Ω, inst, μ, f, prob, hf, eq⟩ := one
  exact ⟨Ω, inst, tapeLaw μ 3, f, inferInstance, IsSampler.looksRight (n := 0) hf, eq⟩

/-- For linked steps the chance takes all values from `0` to `1`. -/
theorem linkedValues_accept_eq :
    linkedValues coin zeros (Pass accept stepA) = Set.Icc 0 1 := by
  apply Set.Subset.antisymm
  · rintro p ⟨Ω, inst, P, f, prob, hP, rfl⟩
    have _ := isProbabilityMeasure_onRun hP zeros_observed
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  · have low := zero_mem_linkedValues
    have high := one_mem_linkedValues
    rw [linkedValues_accept] at low high ⊢
    exact Set.Icc_subset_Icc low.1 high.2

/-- The two marks of the example. -/
theorem marks_accept : lower coin zeros (Repairs zeros accept stepA) 3 [] [] = 0 ∧
    upper coin zeros (Repairs zeros accept stepA) 3 [] [] = 1 / 8 := by
  have range := linkedValues_accept.symm.trans linkedValues_accept_eq
  have le := div_le_div_of_nonneg_right
    (lower_le_upper coin_stochastic zeros (Repairs zeros accept stepA))
    (recordMass_pos zeros_observed []).le
  obtain ⟨low, high⟩ := (Set.Icc_eq_Icc_iff le).mp range
  rw [recordMass_zeros] at low high
  constructor <;> linarith

end Linked

/-- **A half becomes zero.** -/
theorem linked_half : LinkedHalf := by
  refine ⟨rerun_accept, fun u legal => pass_accept_iff ⟨legal.factual, legal.2⟩,
    attainable_accept, linkedValues_accept_eq,
    ⟨isProbabilityMeasure_sixBits, sixBits_looksRight, sixBits_never⟩,
    ⟨marks_accept.1, marks_accept.2, recordMass_zeros⟩, fun v => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · have half : (1 / 2 : ℝ) ∈ attainable coin zeros (Pass accept stepA) := by
      rw [attainable_accept]
      norm_num
    obtain ⟨Ω, inst, μ, f, prob, hf, eq⟩ := half
    obtain ⟨ν, W, N, ref, only⟩ := exists_clearing accept stepA
    refine ⟨Ω, inst, μ, f, ν, W, N, prob, hf, ref, ?_⟩
    rw [← eq, onRun_eq_onLinkedRun, onRun_eq_onLinkedRun]
    refine onLinkedRun_congr hf.fibres fun u _ => ⟨fun blamed => ?_, fun pass => ?_⟩
    · exact only v u ⟨0, Finset.mem_singleton_self 0, blamed⟩
    · simpa using blamed_of_pass ref v pass
  · rintro p ⟨Ω, inst, μ, f, ν, W, N, prob, hf, ref, rfl⟩
    have low : onRun μ f zeros (Pass accept stepA) ∈ Set.Icc (1 / 2 : ℝ) 1 := by
      rw [← attainable_accept]
      exact ⟨Ω, inst, μ, f, prob, hf, rfl⟩
    refine low.1.trans ?_
    rw [onRun_eq_onLinkedRun, onRun_eq_onLinkedRun]
    exact onLinkedRun_mono hf.fibres fun u _ pass => by simpa using blamed_of_pass ref v pass
  · have least := ((linked_clear coin_stochastic zeros_observed (g := accept) rfl).1 v).1 stepA
    rw [marks_accept.1, zero_div] at least
    simpa only [Finset.mem_singleton, exists_eq_left] using least

end WhichStep.Joint
