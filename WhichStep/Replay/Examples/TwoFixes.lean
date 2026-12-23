module

public import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
public import WhichStep.Replay.OppositeEnds
public import WhichStep.Replay.QuickBound

/-! # Two fixes for a failed run

A failed run can be fixed at two steps. No later token of the run had a probability above one half.
Reruns after the second fix succeed half of the time. How often must reruns after the first fix
succeed until the first fix is the better one for every sampler?

* With the success chance `4/5` it is not the better one for every sampler. One sampler gives the
  first fix a blame of at most `16/25` and at the same time the second one a blame of at least
  `3/4`.
* The square of the success chance has to be at least `3/4`. So `86.6%` are needed.
* Between this value and `100%` it depends on the agent. `fixes` is an agent whose later steps are
  stages. After the first fix one step does nothing, and then the run is saved if it passes all
  stages. After the second fix the run fails if it passes all stages. With many stages every sampler
  blames the first fix more. At `87%` 24 stages are enough. With one stage some sampler blames the
  second fix more.

`twoFixes` proves this.
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open MeasureTheory Set Filter Topology
open Basic.Probability (IsRowStochastic bernoulliVec bernoulliVec_apply_true isProbVec_bernoulliVec)
open Basic.Sequence (TokenKernel before)

universe u v

/-! ### The agent -/

/-- The kernel of the agent. The run is `true, true, …`, and all its tokens are fair. After the
first fix `false` one token is fair, and then stage `i` is passed with probability `p i`. After the
second fix `true, false` stage `i` is passed with probability `q i`. -/
private noncomputable def fixKernel (p q : ℕ → ℝ) : TokenKernel Bool
  | false :: _ :: h => bernoulliVec (p h.length)
  | true :: false :: h => bernoulliVec (q h.length)
  | _ => bernoulliVec (1 / 2)

/-- The outcome of the agent. After the first fix the run is saved if it passes all stages, and
after the second fix it is saved unless it passes all stages. -/
private def fixOutcome : List Bool → ℝ
  | false :: _ :: h => if h.all id then 1 else 0
  | true :: false :: h => if h.all id then 0 else 1
  | _ => 0

/-- **The agent with two fixes.** For all numbers `p i` and `q i` in `[0, 1]` and every `n` there is
an agent with two tokens and a failed run of `n + 2` steps whose tokens all had probability `1/2`.
Reruns after a change of step `0` succeed with probability `∏ p i`, and the lower end is the
product of `max 0 (2 * p i - 1)`. Reruns after a change of step `1` succeed with probability
`1 - ∏ q i`, and the upper end is one minus the product of `max 0 (2 * q i - 1)`. -/
theorem fixes (n : ℕ) {p q : ℕ → ℝ} (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) :
    ∃ (K : TokenKernel Bool) (g : List Bool → ℝ) (s : Fin (n + 2) → Bool),
      IsRowStochastic K ∧ (∀ h, g h = 0 ∨ g h = 1) ∧ g (List.ofFn s) = 0 ∧
      (∀ r, K (before [] s r) (s r) = 1 / 2) ∧
      rerunBlame K g s 0 (!s 0) = ∏ i ∈ Finset.range n, p i ∧
      worstBlame K g s 0 (!s 0) = ∏ i ∈ Finset.range n, max 0 (2 * p i - 1) ∧
      rerunBlame K g s 1 (!s 1) = 1 - ∏ i ∈ Finset.range n, q i ∧
      bestBlame K g s 1 (!s 1) = 1 - ∏ i ∈ Finset.range n, max 0 (2 * q i - 1) := by
  let K := fixKernel p q
  let g := fixOutcome
  let s : Fin (n + 2) → Bool := fun _ => true
  have hK : IsRowStochastic K := by
    intro h
    unfold K fixKernel
    split
    · exact isProbVec_bernoulliVec (hp _).1 (hp _).2
    · exact isProbVec_bernoulliVec (hq _).1 (hq _).2
    · exact isProbVec_bernoulliVec (by norm_num) (by norm_num)
  have hg (h : List Bool) : g h = 0 ∨ g h = 1 := by
    unfold g fixOutcome
    split
    · split <;> simp
    · split <;> simp
    · simp
  have half (r : Fin (n + 2)) : K (before [] s r) (s r) = 1 / 2 := by
    have history : before [] s r = List.replicate r true := by
      rw [before, List.nil_append, List.ofFn_const, List.take_replicate, min_eq_left r.is_lt.le]
    rw [history]
    obtain ⟨r, hr⟩ := r
    rcases r with _ | _ | r <;>
      simp [K, fixKernel, s, List.replicate_succ, bernoulliVec_apply_true]
  have pos (r : Fin (n + 2)) : 0 < K (before [] s r) (s r) := by rw [half]; norm_num
  have level {r : ℕ} (hr : r < n + 2) : taken K s r = 1 / 2 := by
    rw [taken, dite_eq_left hr, half]
  have h0 := taken_pos (K := K) pos
  have h1 := taken_le_one hK s
  have tail (x : ℝ) : 1 - (1 - x) / (1 / 2) = 2 * x - 1 := by ring
  -- the stages after the first fix
  have first (b : Bool) := pass_of_stages (K := K) (α := taken K s) (g := g) (h := [false, b])
    (n := n) (fun r => ⟨h0 r, h1 r⟩) hp (fun w _ => rfl) fun w _ => rfl
  -- the stages after the second fix
  have second := pass_of_stages (K := K) (α := taken K s) (g := fun h => 1 - g h)
    (h := [true, false]) (n := n) (fun r => ⟨h0 r, h1 r⟩) hq (fun w _ => rfl) fun w _ => by
      change 1 - (if w.all id then (0 : ℝ) else 1) = _
      split <;> simp
  have low (h : List Bool) (hh : h.length = 2) (c : ℕ → ℝ) :
      ∏ i ∈ Finset.range n, max 0 (1 - (1 - c i) / taken K s (h.length + i)) =
        ∏ i ∈ Finset.range n, max 0 (2 * c i - 1) :=
    Finset.prod_congr rfl fun i hi => by
      rw [level (by rw [hh]; have := Finset.mem_range.mp hi; omega), tail]
  have fixed : before [] s 1 ++ [!s 1] = [true, false] := by simp [before, s, List.ofFn_succ]
  have left : n + 2 - ((1 : Fin (n + 2)).val + 1) = n := by simp
  refine ⟨K, g, s, hK, hg, ?_, half, ?_, ?_, ?_, ?_⟩
  · simp [g, fixOutcome, s, List.ofFn_succ]
  · change value K g (n + 1) [false] = _
    rw [value_one_step, Fintype.sum_bool]
    have a := (first true).1
    have b := (first false).1
    simp only [List.cons_append, List.nil_append, a, b]
    rw [← add_mul, ← Fintype.sum_bool, hK.sum_eq_one, one_mul]
  · change worst K (taken K s) g (n + 1) [false] = _
    exact worst_of_flat hK h0 h1 fun b _ => (first b).2.1.trans (low _ rfl _)
  · rw [rerunBlame, fixed, left, ← second.1, value_const_sub hK, sub_sub_cancel]
  · rw [bestBlame, fixed, left, best_eq_sub_worst hK h0 h1 g 1, second.2.1, low _ rfl]

/-! ### The statement about two fixes -/

/-- The success chances of the stages: all but the last one are `x`, and the last one makes the
product `c`. -/
private noncomputable def stages (x c : ℝ) (m : ℕ) (i : ℕ) : ℝ := if i < m then x else c / x ^ m

/-- The success chances of the stages lie in `[0, 1]`. -/
private theorem stages_mem {x c : ℝ} {m : ℕ} (hx : x ∈ Ioc (0 : ℝ) 1) (hc : 0 ≤ c)
    (le : c ≤ x ^ m) (i : ℕ) : stages x c m i ∈ Icc (0 : ℝ) 1 := by
  have pow := pow_pos hx.1 m
  unfold stages
  split
  · exact Ioc_subset_Icc_self hx
  · exact ⟨div_nonneg hc pow.le, (div_le_one pow).mpr le⟩

/-- A product over the stages of a function of the success chance. -/
private theorem prod_stages (F : ℝ → ℝ) (x c : ℝ) (m : ℕ) :
    ∏ i ∈ Finset.range (m + 1), F (stages x c m i) = F x ^ m * F (c / x ^ m) := by
  rw [Finset.prod_range_succ, Finset.prod_congr rfl fun i hi => by
    rw [stages, ite_eq_left (Finset.mem_range.mp hi)]]
  simp [stages]

/-- Take `n` stages that are passed with probability `v ^ (1 / n)` each, so that all of them are
passed with probability `v`. If the run took tokens of probability `1/2`, the lower end tends to
`v ^ 2`. -/
private theorem tendsto_stages {v : ℝ} (pos : 0 < v) :
    Tendsto (fun n : ℕ => max 0 (2 * v ^ (n⁻¹ : ℝ) - 1) ^ n) atTop (𝓝 (v ^ 2)) := by
  have root : Tendsto (fun n : ℕ => (n : ℝ) * (2 * (v ^ (n⁻¹ : ℝ) - 1))) atTop
      (𝓝 (Real.log v * (2 : ℕ))) := by
    refine (((tendsto_rpow_sub_one_log pos).comp
      (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop)).mul_const _).congr
      fun n => ?_
    simp only [Function.comp_apply, inv_inv, Nat.cast_ofNat]
    ring
  have limit := Real.tendsto_one_add_pow_exp_of_tendsto root
  rw [← Real.rpow_def_of_pos pos, Real.rpow_natCast] at limit
  have one : Tendsto (fun n : ℕ => 2 * v ^ (n⁻¹ : ℝ) - 1) atTop (𝓝 1) := by
    have := (((Real.continuousAt_const_rpow pos.ne').tendsto.comp
      tendsto_inv_atTop_nhds_zero_nat).const_mul 2).sub_const 1
    rwa [Real.rpow_zero, mul_one, show (2 : ℝ) - 1 = 1 by norm_num] at this
  refine limit.congr' ?_
  filter_upwards [one.eventually (lt_mem_nhds one_pos)] with n hn
  rw [max_eq_right hn.le]
  congr 1
  ring

/-- Stages for the two agents. The products are the success chances of reruns, and the order of the
two ends is the one that `twoFixes` asks for. -/
private theorem exists_stages {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (square : 3 / 4 < v ^ 2)
    (ranked : Bool) :
    ∃ (n : ℕ) (p q : ℕ → ℝ), (∀ i, p i ∈ Icc (0 : ℝ) 1) ∧ (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧
      (if ranked then v = 87 / 100 → n = 24 else n = 1) ∧
      ∏ i ∈ Finset.range n, p i = v ∧ ∏ i ∈ Finset.range n, q i = 1 / 2 ∧
      if ranked then
        1 - ∏ i ∈ Finset.range n, max 0 (2 * q i - 1) < ∏ i ∈ Finset.range n, max 0 (2 * p i - 1)
      else
        ∏ i ∈ Finset.range n, max 0 (2 * p i - 1) <
          1 - ∏ i ∈ Finset.range n, max 0 (2 * q i - 1) := by
  cases ranked
  · refine ⟨1, fun _ => v, fun _ => 1 / 2, fun _ => Ioo_subset_Icc_self hv,
      fun _ => by norm_num, by simp, by simp, by simp, ?_⟩
    simp only [Bool.false_eq_true, ite_false, Finset.prod_const, Finset.card_range, pow_one]
    norm_num
    linarith [hv.2]
  · by_cases special : v = 87 / 100
    · subst special
      refine ⟨24, stages (4971 / 5000) (87 / 100) 23, stages (1943 / 2000) (1 / 2) 23,
        stages_mem (by norm_num) (by norm_num) (by norm_num),
        stages_mem (by norm_num) (by norm_num) (by norm_num), by simp, ?_, ?_, ?_⟩
      · rw [prod_stages fun x => x]
        norm_num
      · rw [prod_stages fun x => x]
        norm_num
      · simp only [ite_true]
        rw [prod_stages fun x => max 0 (2 * x - 1), prod_stages fun x => max 0 (2 * x - 1)]
        norm_num
    · have both := (tendsto_stages hv.1).add (tendsto_stages (v := 1 / 2) (by norm_num))
      obtain ⟨n, order, hn⟩ := ((both.eventually (lt_mem_nhds
        (show (1 : ℝ) < v ^ 2 + (1 / 2) ^ 2 by linarith))).and (eventually_gt_atTop 0)).exists
      have root {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : x ^ (n⁻¹ : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨Real.rpow_nonneg hx.1 _, Real.rpow_le_one hx.1 hx.2 (by positivity)⟩
      refine ⟨n, fun _ => v ^ (n⁻¹ : ℝ), fun _ => (1 / 2) ^ (n⁻¹ : ℝ),
        fun _ => root (Ioo_subset_Icc_self hv), fun _ => root (by norm_num),
        by simp [special], ?_, ?_, ?_⟩
      · rw [Finset.prod_const, Finset.card_range, Real.rpow_inv_natCast_pow hv.1.le hn.ne']
      · rw [Finset.prod_const, Finset.card_range, Real.rpow_inv_natCast_pow (by norm_num) hn.ne']
      · simp only [ite_true, Finset.prod_const, Finset.card_range]
        linarith

/-- **Two fixes.** A failed run is fixed at step `t` with the token `a` or at step `t'` with the
token `a'`. No token that the run took after either step had a probability above one half. Reruns
after the second fix succeed with probability `1/2`.

* If reruns after the first fix succeed with probability `4/5`, then one sampler gives the first
  fix a blame of at most `16/25` and at the same time the second one a blame of at least `3/4`.
* If every sampler blames the first fix at least as much as the second one, then the square of the
  success chance after the first fix is at least `3/4`. So this chance is at least `866/1000`.
* Between this value and one it depends on the agent. There are an agent for which every sampler
  blames the first fix more, and an agent with one step after the later fix for which some sampler
  blames the second fix more. At `87/100` the first agent needs no more than 24 such steps. -/
theorem twoFixes : TwoFixes.{u, v} := by
  refine ⟨fun {V} _ _ K hK g hg T s pos t t' a a' ha ha' ne small half => ⟨fun v => ?_, ?_⟩, ?_⟩
  · obtain ⟨U, _, μ, f, prob, hf, low, high⟩ := oppositeEndsAtOnce hK hg s pos ha ha' ne two_pos
      two_pos (fun r hr => by exact_mod_cast small r (.inl hr))
      fun r hr => by exact_mod_cast small r (.inr hr)
    rw [v] at low
    rw [half] at high
    exact ⟨U, _, μ, f, prob, hf, low.trans_eq (by norm_num), (by norm_num : (3 / 4 : ℝ) =
      1 - (1 - 1 / 2) ^ 2).trans_le high⟩
  · intro ranked
    have square : 3 / 4 ≤ rerunBlame K g s t a ^ 2 := by
      by_contra! less
      obtain ⟨U, _, μ, f, _, hf, lt⟩ := exists_blame_lt hK g pos ha ha' ne
        (worstBlame_lt_bestBlame (k := 2) (k' := 2) hK hg pos two_pos two_pos
          (fun r hr => by exact_mod_cast small r (.inl hr))
          (fun r hr => by exact_mod_cast small r (.inr hr)) (by rw [half]; linarith))
      exact lt.not_ge (ranked hf)
    have nonneg : 0 ≤ rerunBlame K g s t a :=
      (le_worst hK (taken_pos pos) (taken_le_one hK s)
        (fun h => by rcases hg h with e | e <;> simp [e]) _ _).trans (rerunBlame_mem hK g pos t a).1
    exact ⟨square, by nlinarith⟩
  · intro v hv square ranked
    obtain ⟨n, p, q, hp, hq, count, first, second, order⟩ := exists_stages hv square ranked
    obtain ⟨K, g, s, hK, hg, fails, chance, rerun, low, rerun', high⟩ := fixes n hp hq
    have pos (r : Fin (n + 2)) : 0 < K (before [] s r) (s r) := by rw [chance]; norm_num
    refine ⟨n, K, g, s, count, hK, hg, pos, fails, fun r _ => (chance r).le, rerun.trans first,
      by rw [rerun', second]; norm_num, ?_⟩
    cases ranked
    · simp only [Bool.false_eq_true, ite_false] at order ⊢
      refine exists_blame_lt hK g pos (by simp) (by simp) (by simp) ?_
      rwa [low, high]
    · simp only [ite_true] at order ⊢
      intro U _ μ _ f hf
      refine (blameRange hK g s pos hf 1 _ (by simp)).2.trans_lt
        (lt_of_lt_of_le ?_ (blameRange hK g s pos hf 0 _ (by simp)).1)
      rwa [low, high]

end WhichStep.Replay.Examples
