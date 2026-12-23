module

public import WhichStep.Joint.Countable
public import WhichStep.Joint.ToolReplay

/-! # Endlessly many edits, none of them certain

The recorded run is `0, 0`, and success requires the token `1` at step 2. The first token can be
changed to any `n ≥ 2`. The second step then gives `1` with probability `1 - 1 / n` and `0`
otherwise.

* `EndlessEdits`: no changed first token is certain to help, so the finite test fails. Given the
  run, the chance that every edit fails is at most `1 / n` divided by the probability of the run,
  for every `n`. So it is zero, and the first step is almost surely a cause.
* `ChanceIsNoPosterior`: the value of the auxiliary experiment is not the probability of a
  passing subset given the run. For two fair bits it is one half, and a sampler exists for which
  this probability is zero.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Replay

namespace Endless

/-- The first token has the law `q`. After the token `n ≥ 2` the second token is `1` with
probability `1 - 1 / n` and `0` otherwise. After any other history the next token is `0`. -/
noncomputable def kernel (q : ℕ → ℝ) : TokenKernel ℕ
  | [], b => q b
  | [n], b =>
    if 2 ≤ n then if b = 1 then 1 - 1 / n else if b = 0 then 1 / n else 0
    else if b = 0 then 1 else 0
  | _, b => if b = 0 then 1 else 0

/-- The recorded run `0, 0`. -/
def zeros : Fin 2 → ℕ := fun _ => 0

/-- Success requires the token `1` at step 2. -/
def success : List ℕ → Bool
  | [_, b] => b == 1
  | _ => false

end Endless

open Endless

/-- **Certainty without a certain edit.** The finite test finds no changed first token. For every
sampler that satisfies the chain condition, the chance given the run that all edits of the first
token fail is at most `1 / n` divided by the probability of the run, for every `n ≥ 2`. So it is
zero, the first step is a modified cause almost surely, and the value is one. Here
`response f w [a]` is the token that the second step gives after the first token `a`. -/
def EndlessEdits : Prop :=
  ∀ {q : ℕ → ℝ}, (∀ a, 0 ≤ q a) → HasSum q 1 → 0 < q 0 →
    CountableRows (kernel q) ∧ Observed (kernel q) zeros ∧ success (List.ofFn zeros) = false ∧
    ¬ Alternative (fun h P => ∀ a, Allowed (kernel q) zeros h a → P a) zeros success 0 ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure (Fin 2 → Ω)} [IsProbabilityMeasure P]
      {f : List ℕ → Ω → ℕ}, LooksRight (kernel q) 0 P f →
      (∀ n : ℕ, 2 ≤ n →
        (ProbabilityTheory.cond P {w | rollout f [] 2 w = zeros}).real
            {w | ∀ a ≠ 0, success [a, response f w [a]] = false} ≤
          1 / n / P.real {w | rollout f [] 2 w = zeros}) ∧
      ProbabilityTheory.cond P {w | rollout f [] 2 w = zeros}
        {w | ∀ a ≠ 0, success [a, response f w [a]] = false} = 0) ∧
    Sure (kernel q) zeros (SingleCause success (0 : Fin 2)) ∧
    ChainSure (kernel q) zeros (SingleCause success (0 : Fin 2)) ∧
    bestChance (kernel q) zeros success {0} 2 [] 1 = 1

/-- **The value is not a posterior probability.** Two fair bits are recorded as `0, 0`, and
success requires a `1` at step 2. One edit of the first step has the value one half. A sampler
with independent steps has no passing subset at all given this run. -/
def ChanceIsNoPosterior : Prop :=
  bestChance Tool.kernel (fun _ : Fin 2 => false) (fun h => h.getD 1 false) {0} 2 [] 1 = 1 / 2 ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (f : List Bool → Ω → Bool),
      IsProbabilityMeasure μ ∧ IsSampler Tool.kernel 2 μ f ∧
        onRun μ f (fun _ : Fin 2 => false)
          (Within (fun h => h.getD 1 false) {(0 : Fin 2)} 1) = 0

namespace Endless

variable {q : ℕ → ℝ}

/-- The law of the second token after an edit to `n`. -/
theorem kernel_edit {n : ℕ} (hn : 2 ≤ n) (b : ℕ) :
    kernel q [n] b = if b = 1 then 1 - 1 / (n : ℝ) else if b = 0 then 1 / (n : ℝ) else 0 :=
  ite_eq_left hn

/-- Every row of the example is a law. -/
theorem rows (nonneg : ∀ a, 0 ≤ q a) (total : HasSum q 1) : CountableRows (kernel q) := by
  have zero : HasSum (fun b : ℕ => if b = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 0 1
  have zero_nonneg (b : ℕ) : (0 : ℝ) ≤ if b = 0 then 1 else 0 := by split_ifs <;> norm_num
  have split (h : List ℕ) : (∀ b, 0 ≤ kernel q h b) ∧ HasSum (kernel q h) 1 := by
    match h with
    | [] => exact ⟨nonneg, total⟩
    | [n] =>
      by_cases hn : 2 ≤ n
      · have pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have le : 1 / (n : ℝ) ≤ 1 := (div_le_one pos).mpr (by exact_mod_cast (by omega : 1 ≤ n))
        refine ⟨fun b => ?_, ?_⟩
        · rw [kernel_edit hn]
          split_ifs
          exacts [sub_nonneg.mpr le, (div_pos one_pos pos).le, le_rfl]
        · have both := (hasSum_ite_eq 1 (1 - 1 / (n : ℝ))).add (hasSum_ite_eq 0 (1 / (n : ℝ)))
          rw [sub_add_cancel] at both
          refine both.congr_fun fun b => ?_
          rw [kernel_edit hn]
          by_cases one : b = 1
          · simp [one]
          · simp [one]
      · have eq : kernel q [n] = fun b => if b = 0 then 1 else 0 :=
          funext fun b => ite_eq_right hn
        exact eq ▸ ⟨zero_nonneg, zero⟩
    | _ :: _ :: _ => exact ⟨zero_nonneg, zero⟩
  exact ⟨fun h => (split h).1, fun h => (split h).2⟩

/-- The recorded run has positive probability. -/
theorem observed (pos : 0 < q 0) : Observed (kernel q) zeros := by
  intro i
  fin_cases i
  · exact pos
  · change 0 < kernel q [0] 0
    norm_num [kernel]

/-- The finite test finds no changed first token. -/
theorem no_certain_edit :
    ¬ Alternative (fun h P => ∀ a, Allowed (kernel q) zeros h a → P a) zeros success 0 := by
  rintro ⟨a, -, i, hi, hold | ⟨-, paid, -⟩ | natural⟩
  · -- holding the recorded second token fails
    obtain rfl : i = 1 := Fin.ext hi.symm
    exact Bool.false_ne_true (show success [a, 0] = true from hold)
  · exact absurd paid (lt_irrefl 0)
  · -- the natural second token can be zero
    have pos : 0 < kernel q [a] 0 := by
      by_cases ha : 2 ≤ a
      · rw [kernel_edit ha]
        have : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
        simpa using this
      · norm_num [kernel, ha]
    refine Bool.false_ne_true (show success [a, 0] = true from natural 0 ⟨pos, fun _ _ => rfl⟩)

section Samplers

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure (Fin 2 → Ω)} [IsProbabilityMeasure P]
  {f : List ℕ → Ω → ℕ}

/-- Given the run, all edits fail with chance at most `1 / n` divided by the chance of the run,
because the edit to `n` fails with probability `1 / n`. -/
theorem all_fail_le (hK : CountableRows (kernel q)) (hP : LooksRight (kernel q) 0 P f) {n : ℕ}
    (hn : 2 ≤ n) :
    (ProbabilityTheory.cond P {w | rollout f [] 2 w = zeros}).real
        {w | ∀ a ≠ 0, success [a, response f w [a]] = false} ≤
      1 / n / P.real {w | rollout f [] 2 w = zeros} := by
  rw [measureReal_cond_eq_div _ (measurableFibres_rollout f hP.fibres [] 2 zeros)]
  refine div_le_div_of_nonneg_right ?_ measureReal_nonneg
  have sub : {w | rollout f [] 2 w = zeros} ∩
      {w | ∀ a ≠ 0, success [a, response f w [a]] = false} ⊆ {w | response f w [n] = 1}ᶜ := by
    rintro w ⟨-, fails⟩ one
    have lost := fails n (by omega)
    rw [show response f w [n] = 1 from one] at lost
    exact Bool.false_ne_true lost.symm
  refine (measureReal_mono sub).trans (le_of_eq ?_)
  rw [probReal_compl_eq_one_sub (measurableSet_answer hP.fibres [n] 1),
    answer_law hK hP (by simp) 1, kernel_edit hn, ite_eq_left rfl, sub_sub_cancel]

/-- Given the run, some edit works almost surely. -/
theorem all_fail_zero (hK : CountableRows (kernel q)) (hP : LooksRight (kernel q) 0 P f) :
    ProbabilityTheory.cond P {w | rollout f [] 2 w = zeros}
      {w | ∀ a ≠ 0, success [a, response f w [a]] = false} = 0 := by
  refine (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm ?_ measureReal_nonneg)
  have limit := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).div_const
    (P.real {w | rollout f [] 2 w = zeros})
  rw [zero_div] at limit
  exact ge_of_tendsto limit (Filter.eventually_atTop.mpr ⟨2, fun n hn => all_fail_le hK hP hn⟩)

/-- Given the run, the first step is almost surely a cause. -/
theorem cause_ae (hK : CountableRows (kernel q)) (hP : LooksRight (kernel q) 0 P f) :
    ∀ᵐ w ∂ProbabilityTheory.cond P {w | rollout f [] 2 w = zeros},
      SingleCause success (0 : Fin 2) (response f w) := by
  have works : ∀ᵐ w ∂ProbabilityTheory.cond P {w | rollout f [] 2 w = zeros},
      ¬ ∀ a ≠ 0, success [a, response f w [a]] = false := by
    rw [ae_iff]
    simpa only [not_not] using all_fail_zero hK hP
  filter_upwards [works, ProbabilityTheory.ae_cond_mem
    (measurableFibres_rollout f hP.fibres [] 2 zeros)] with w some run
  push Not at some
  obtain ⟨a, -, win⟩ := some
  refine (single_iff success 0 _).mpr ((pass_iff (legal_of_run run) rfl {0}).mpr
    ⟨![a, response f w [a]], by simpa using win, fun i => ?_⟩)
  fin_cases i
  · exact Or.inl (Finset.mem_singleton_self _)
  · exact Or.inr (Or.inr rfl)

end Samplers

end Endless

/-- **Certainty without a certain edit.** -/
theorem endless_edits : EndlessEdits := by
  intro q nonneg total pos
  have hK := rows nonneg total
  have chain : ChainSure (kernel q) zeros (SingleCause success (0 : Fin 2)) :=
    fun hP => cause_ae hK hP
  have sure : Sure (kernel q) zeros (SingleCause success (0 : Fin 2)) :=
    fun hf => chain (looksRight_of_sampler hf)
  refine ⟨hK, observed pos, rfl, no_certain_edit,
    fun hP => ⟨fun n hn => all_fail_le hK hP hn, all_fail_zero hK hP⟩, sure, chain, ?_⟩
  have within : SingleCause success (0 : Fin 2) = Within success {(0 : Fin 2)} 1 := by
    funext u
    apply propext
    simpa using (single_iff success 0 u).trans (within_all success {0} u).symm
  exact one_of_sure hK (observed pos) rfl (within ▸ sure)

/-- **The value is not a posterior probability.** -/
theorem chance_is_no_posterior : ChanceIsNoPosterior := by
  classical
  let s : Fin 2 → Bool := fun _ => false
  let g : List Bool → Bool := fun h => h.getD 1 false
  have leaf (a b : Bool) (k : ℕ) :
      bestChance Tool.kernel s g {0} 0 ([a] ++ [b]) k = if b then 1 else 0 := rfl
  have second (a : Bool) (k : ℕ) :
      bestChance Tool.kernel s g {0} 1 [a] k = if a then 1 / 2 else 0 := by
    rw [bestChance_succ (i := 1) rfl, ite_eq_right (by simp)]
    cases a
    · rw [tsum_pinnedRow_fact (show [false] = before [] s 1 from rfl)]
      simp only [leaf]
      simp [s]
    · rw [pinnedRow_of_ne (by decide)]
      simp only [leaf]
      norm_num [Tool.kernel, tsum_fintype, s]
  have value : bestChance Tool.kernel s g {0} 2 [] 1 = 1 / 2 := by
    have sup : ⨆ a : Bool, bestChance Tool.kernel s g {0} 1 ([] ++ [a]) (1 - 1) = 1 / 2 := by
      simp only [List.nil_append, second]
      refine le_antisymm (ciSup_le fun a => ?_) (le_ciSup_of_le (Set.finite_range _).bddAbove
        true le_rfl)
      split_ifs <;> norm_num
    rw [bestChance_succ (i := 0) rfl, ite_eq_left ⟨Finset.mem_singleton_self _, one_pos⟩, sup,
      tsum_pinnedRow_fact (show [] = before [] s 0 from rfl)]
    simp only [List.nil_append, second]
    norm_num [s]
  refine ⟨value, Bool, inferInstance, Tool.coin, Tool.sample false, inferInstance,
    ⟨(Tool.sampler false).fibres, fun h lt => (Tool.sampler false).law h (lt.trans (by norm_num))⟩,
    ?_⟩
  have run := measurableFibres_rollout (Tool.sample false) (Tool.sampler false).fibres [] 2 s
  rw [onRun, measureReal_cond_eq_div _ run]
  suffices none : {w | rollout (Tool.sample false) [] 2 w = s} ∩
      {w | Within g {(0 : Fin 2)} 1 (response (Tool.sample false) w)} = ∅ by
    rw [none, measureReal_empty, zero_div]
  refine Set.eq_empty_of_forall_notMem ?_
  rintro w ⟨record, C, sub, -, pass⟩
  obtain ⟨x, win, path⟩ := (pass_iff (legal_of_run record) rfl C).mp pass
  have last : x 1 = true := by simpa [g] using win
  have zero : w 1 = false := (rollout_eq_iff _ _ _ _ _).mp record 1
  rcases path 1 with mem | hold | natural
  · exact absurd (Finset.mem_singleton.mp (sub mem)) (by decide)
  · exact Bool.false_ne_true (hold.symm.trans last)
  · rw [response_at, last] at natural
    exact Bool.false_ne_true (zero.symm.trans natural.symm)

end WhichStep.Joint
