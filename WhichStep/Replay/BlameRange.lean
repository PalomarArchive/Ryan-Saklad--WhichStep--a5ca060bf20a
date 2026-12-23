module

public import WhichStep.Replay.ReplayKernel

/-! # The range of the blame of a step

After the change of a step, each later token of the replay has a law that is part of the law of
the kernel: at step `r` it is at most the law of the kernel divided by the probability that the
run gave to its own token (`rowEnvelope (K h) (taken K s r)`).

* `value_mem_Icc`: for every choice of such laws, the expected outcome lies between the worst case
  and the best case of the backward pass (`worst`, `best`).
* `exists_rows_of_mem_Icc`: every number between the two ends is the expected outcome for some
  choice of such laws.
* `blame_mem_Icc`, `blameRange`: so every sampler with the given kernel puts the blame between the
  two ends.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Bounds (envelopeTree envelopeTree_pathMass_eq_traceMass envelope_compact
  nested_lower_succ nested_range_iff nested_upper_succ rowEnvelope terminal_eq_append)
open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel before)

universe u v

variable {V : Type u} [Fintype V]

private theorem tail_mean_continuous (z : V → ℝ) : Continuous fun r : V → ℝ => ∑ a, r a * z a := by
  fun_prop

/-- **Every choice of rows stays between the two ends.** Suppose that at every incomplete history
that starts with `h` the row of `c` is a law that is at most the row of `K` divided by `α r`, where
`r` is the length of the history. Then the expected outcome under `c` lies between the worst case
and the best case. -/
theorem value_mem_Icc {K c : TokenKernel V} {α : ℕ → ℝ} (g : List V → ℝ) (n : ℕ) (h : List V)
    (rows : ∀ h', h <+: h' → h'.length < h.length + n →
      c h' ∈ rowEnvelope (K h') (α h'.length)) :
    value c g n h ∈ Icc (worst K α g n h) (best K α g n h) := by
  induction n generalizing h with
  | zero => simp [worst, best, value_at_end]
  | succ n ih =>
    have row := rows h (List.prefix_refl h) (by omega)
    have next (b : V) := ih (h ++ [b]) fun h' hp hl =>
      rows h' ((List.prefix_append h [b]).trans hp) (by
        simp only [List.length_append, List.length_singleton] at hl
        omega)
    rw [value_one_step]
    constructor
    · refine (csInf_le ((envelope_compact (K h) (α h.length)).image
        (tail_mean_continuous _)).bddBelow ⟨c h, row, rfl⟩).trans ?_
      exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (next b).1 (row.1 b).1
    · refine le_trans ?_ (le_csSup ((envelope_compact (K h) (α h.length)).image
        (tail_mean_continuous _)).bddAbove ⟨c h, row, rfl⟩)
      exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (next b).2 (row.1 b).1

/-- **Every number between the two ends occurs.** Let every `α r` be in `(0, 1]`. Then each number
between the worst case and the best case is the expected outcome under some `c` whose row at every
history is a law that is at most the row of `K` divided by `α r`, where `r` is the length of the
history. -/
theorem exists_rows_of_mem_Icc {K : TokenKernel V} (hK : IsRowStochastic K) {α : ℕ → ℝ}
    (pos : ∀ r, 0 < α r) (le_one : ∀ r, α r ≤ 1) (g : List V → ℝ) (n : ℕ) (h : List V) {v : ℝ}
    (hv : v ∈ Icc (worst K α g n h) (best K α g n h)) :
    ∃ c : TokenKernel V, (∀ h', c h' ∈ rowEnvelope (K h') (α h'.length)) ∧ value c g n h = v := by
  let Q : Basic.Coupling.HardEdit.Kernels V := ⟨K, hK.nonneg, hK.sum_eq_one⟩
  have low (k : ℕ) (h : List V) :
      (envelopeTree Q α pos le_one).bellman g k h = worst K α g k h := by
    induction k generalizing h with
    | zero => rfl
    | succ k ih => rw [nested_lower_succ, funext fun a => ih (h ++ [a])]; rfl
  have high (k : ℕ) (h : List V) :
      -(envelopeTree Q α pos le_one).bellman (fun h' => -g h') k h = best K α g k h := by
    induction k generalizing h with
    | zero => exact neg_neg (g h)
    | succ k ih => rw [nested_upper_succ, funext fun a => ih (h ++ [a])]; rfl
  rw [← low, ← high] at hv
  obtain ⟨J, policy, rfl⟩ := (nested_range_iff Q α pos le_one g n h v).mpr hv
  refine ⟨fun h' => J (h.length + n - (h'.length + 1)) h', fun h' => policy _ h', ?_⟩
  rw [(envelopeTree Q α pos le_one).expected_eq_path_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [envelopeTree_pathMass_eq_traceMass, terminal_eq_append]

/-- **The blame of one sampler.** For a run of positive probability, every sampler for the kernel
puts the blame of every step against every token between `worstBlame` and `bestBlame`. The token
may be the token of the run. -/
theorem blame_mem_Icc {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
    {f : List V → U → V} {K : TokenKernel V} (hK : IsRowStochastic K) {T : ℕ}
    (hf : IsSampler K T μ f) {s : Fin T → V} (pos : ∀ r, 0 < K (before [] s r) (s r))
    (g : List V → ℝ) (t : Fin T) (a : V) :
    blame μ f g s t a ∈ Icc (worstBlame K g s t a) (bestBlame K g s t a) := by
  rw [blame_eq_value hf pos]
  refine value_mem_Icc g _ _ fun h' _ hl => posteriorKernel_mem_rowEnvelope hK hf pos ?_
  have := t.isLt
  simp only [List.length_append, List.length_singleton, length_before_nil] at hl
  omega

/-- **Range.** For a run of positive probability, every sampler for the kernel puts the blame of
every step against every other token between `worstBlame` and `bestBlame`. -/
theorem blameRange : BlameRange.{u, v} :=
  fun hK g _ _ pos _ _ _ _ _ hf t a _ => blame_mem_Icc hK hf pos g t a

end WhichStep.Replay
