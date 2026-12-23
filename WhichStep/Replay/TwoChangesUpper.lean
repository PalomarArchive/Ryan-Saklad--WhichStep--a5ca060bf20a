module

public import WhichStep.Replay.Revival
public import WhichStep.Replay.TwoChangesPadded
public import WhichStep.Replay.TwoChangesUpperStatement

/-! # Two changes in one run: the upper end is as hard as the lower end

Take a run and two changes of it. The outcome gets the opposite meaning on all transcripts that
start as the first replay does. Then the chance that the first replay fails and the second succeeds
is turned around: for every sampler the old and the new chance add up to the chance that the second
replay succeeds (`pairBlame_rescues_add_opposite`).

For the kernel that `TwoChangesBlocks.lean` builds from a matrix, this last chance is the same for
every sampler (`blame_firstFive`). Given the run, the second replay draws a column from a law that
depends on the sampler, but every column leads to the same chance of success. So the largest
possible chance is attained by some sampler if and only if the matrix has a large block of zeros
(`twoChangesUpperEncodesBlocks`).
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open scoped Finset
open Basic.Bounds (rowEnvelope)
open Basic.Decision (integrable_comp_of_measurableFibres)
open Basic.Probability (IsRowStochastic bernoulliVec pushMass pushMass_integral uniformVec
  uniformVec_apply)
open Basic.Sampling (IsCalibrated MeasurableFibres)
open Basic.Sequence (before measurableFibres_rollout rollout tapeLaw)

universe u v

/-! ### The opposite outcome on one of two replays -/

section Opposite

variable {V : Type u} {U : Type v} [MeasurableSpace U] {μ : Measure U} {f : List V → U → V}
  {T : ℕ} {s : Fin T → V} {g g' : List V → ℝ} {t t' : Fin T} {a a' : V}

/-- **The opposite outcome after the first change.** Take two changes of the run `s`: the token `a`
at step `t`, and the token `a'` at step `t'`. Let the outcome `g'` be `1 - g` on all transcripts
that start as the first replay does, and let it agree with `g` on all transcripts that start as the
second replay does. Take the chance that the first replay fails and the second succeeds, given the
run, for `g` and for `g'`. The two chances add up to the chance that the second replay succeeds. -/
theorem pairBlame_rescues_add_opposite [Fintype V] (fibres : ∀ h, MeasurableFibres (f h))
    (opposite : ∀ w, g' (before [] s t ++ [a] ++ w) = 1 - g (before [] s t ++ [a] ++ w))
    (same : ∀ w, g' (before [] s t' ++ [a'] ++ w) = g (before [] s t' ++ [a'] ++ w)) :
    pairBlame μ f (rescues g) s t a t' a' + pairBlame μ f (rescues g') s t a t' a' =
      blame μ f g s t' a' := by
  have changes (t : Fin T) (a : V) (h : List V) : MeasurableFibres (changed f t a h) := by
    intro b
    by_cases e : h.length = t
    · simp only [changed, e, ite_true]
      exact MeasurableSet.const _
    · simp only [changed, e, ite_false]
      exact fibres h b
  have both : MeasurableFibres fun u : Fin T → U =>
      (rollout (changed f t a) [] T u, rollout (changed f t' a') [] T u) :=
    MeasurableFibres.prodMk (measurableFibres_rollout _ (changes t a) [] T)
      (measurableFibres_rollout _ (changes t' a') [] T)
  have able (c : List V → List V → ℝ) :
      Integrable (fun u => c (List.ofFn (rollout (changed f t a) [] T u))
        (List.ofFn (rollout (changed f t' a') [] T u)))
          (ProbabilityTheory.cond (tapeLaw μ T) {u | rollout f [] T u = s}) :=
    integrable_comp_of_measurableFibres both fun x => c (List.ofFn x.1) (List.ofFn x.2)
  rw [pairBlame, pairBlame, blame, ← integral_add (able _) (able _)]
  refine integral_congr_ae ?_
  filter_upwards [ProbabilityTheory.ae_cond_mem
    (measurableFibres_rollout f fibres [] T s)] with u hu
  rw [ofFn_rollout_changed hu t a, ofFn_rollout_changed hu t' a', rescues, rescues, opposite, same]
  ring

/-- The chance that the first replay fails and the second succeeds is not negative. -/
theorem pairBlame_rescues_nonneg (unit : ∀ h, g h ∈ Icc (0 : ℝ) 1) :
    0 ≤ pairBlame μ f (rescues g) s t a t' a' :=
  integral_nonneg fun _ => mul_nonneg (sub_nonneg.mpr (unit _).2) (unit _).1

end Opposite

/-! ### The kernel built from a matrix -/

section Construction

open BlockToken

variable {n : ℕ} {R : Type*} [Zero R] [DecidableEq R] {M : Matrix (Fin n) (Fin n) R} {k : ℕ}

/-- The outcome that reads the first five tokens, with the opposite meaning after the first change.
A transcript that starts with the bit `1` succeeds if its fifth token is not the bit `1`. Every
other transcript succeeds if its fifth token is the bit `1`. -/
noncomputable def oppositeFirstFive (h : List (BlockToken n)) : ℝ :=
  if h.head? = some (bit true) then 1 - firstFive h else firstFive h

/-- The outcome has the values `0` and `1`. -/
theorem firstFive_eq_zero_or_one (h : List (BlockToken n)) :
    firstFive h = 0 ∨ firstFive h = 1 := by
  unfold firstFive lastIs
  split_ifs <;> simp

/-- The outcome has the values `0` and `1`. -/
theorem oppositeFirstFive_eq_zero_or_one (h : List (BlockToken n)) :
    oppositeFirstFive h = 0 ∨ oppositeFirstFive h = 1 := by
  unfold oppositeFirstFive
  rcases firstFive_eq_zero_or_one h with e | e <;> split_ifs <;> simp [e]

/-- The first five tokens of the longer run are those of the short run. -/
private theorem before_paddedRun {r : ℕ} (hr : r < 5) :
    before [] (paddedRun n k) ⟨r, by omega⟩ = before [] (blockRun n) ⟨r, hr⟩ := by
  apply List.ext_getElem
  · simp only [before, List.nil_append, List.length_take, List.length_ofFn]
    omega
  · intro i hi _
    have : i < 5 := by
      simp only [before, List.nil_append, List.length_take, List.length_ofFn] at hi
      omega
    simp only [before, List.nil_append, List.getElem_take, List.getElem_ofFn, paddedRun,
      dite_eq_left this]

private theorem taken_paddedRun {r : ℕ} (hr : r < 5) :
    taken (blockKernel M) (paddedRun n k) r = taken (blockKernel M) (blockRun n) r := by
  rw [taken, taken, dite_eq_left (show r < k + 5 by omega), dite_eq_left hr, before_paddedRun hr]
  congr 1
  exact dite_eq_left hr

/-- After a column the two steps that count succeed with the same chance, whatever the column. -/
private theorem value_column (pos : 0 < n) (j : Fin n) :
    value (blockKernel M) (lastIs (bit true)) 2 [bit false, bit true, col j] =
      ((n * (n - 1) / 2 + 1) / n ^ 2 : ℝ) := by
  have hn : (n : ℝ) ≠ 0 := by positivity
  have last (u : Fin n) : value (blockKernel M) (lastIs (bit true)) 1
      ([bit false, bit true, col j] ++ [col u]) = (u + if u = j then 1 else 0) / n := by
    rw [value_lastIs]
    change pushMass bit (bernoulliVec ((u + (blockMark M (bit true) (col j) u).toNat) / n))
      (bit true) = _
    by_cases h : u = j <;> simp [pushMass, bernoulliVec, blockMark, h]
  have total : ∑ u : Fin n, ((u : ℕ) : ℝ) = n * (n - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range fun i => (i : ℝ), ← Nat.cast_sum]
    have := Finset.sum_range_id_mul_two n
    have cast : ((∑ i ∈ Finset.range n, i : ℕ) : ℝ) * 2 = n * (n - 1) := by
      rw [← Nat.cast_pred pos]
      exact_mod_cast this
    linarith
  rw [value_one_step]
  change ∑ b, pushMass col (uniformVec (Fin n)) b *
    value (blockKernel M) (lastIs (bit true)) 1 ([bit false, bit true, col j] ++ [b]) = _
  rw [pushMass_integral]
  simp only [last, uniformVec_apply, Fintype.card_fin]
  rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, total, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ j)]
  field_simp

variable {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
  {f : List (BlockToken n) → U → BlockToken n}

/-- **The second replay succeeds with the same chance for every sampler.** Given the run, the replay
with the bit `1` at step `1` succeeds with probability `(n (n - 1) / 2 + 1) / n ^ 2`. -/
theorem blame_firstFive (pos : 0 < n) (hf : IsSampler (blockKernel M) (k + 5) μ f) :
    blame μ f firstFive (paddedRun n k) 1 (bit true) = (n * (n - 1) / 2 + 1) / n ^ 2 := by
  have _ : Nonempty (Fin n) := ⟨⟨0, pos⟩⟩
  have hK := isRowStochastic_blockKernel (M := M)
  obtain ⟨-, -, t₂, t₃, t₄⟩ := taken_blockRun (n := n) (M := M)
  let c := posteriorKernel μ f (paddedRun n k) f
  have hc : IsRowStochastic c := fun h => by
    have := isProbabilityMeasure_noiseGiven hf (paddedRun_pos k) h.length
    exact IsCalibrated.isProbVec (hf.fibres h) fun _ => rfl
  have rows {h : List (BlockToken n)} (hh : h.length < 5) :
      c h ∈ rowEnvelope (blockKernel M h) (taken (blockKernel M) (blockRun n) h.length) := by
    rw [← taken_paddedRun (k := k) hh]
    exact posteriorKernel_mem_rowEnvelope hK hf (paddedRun_pos k) (by omega)
  -- after the column the rows are those of the kernel
  have later (j : Fin n) : value c (lastIs (bit true)) 2 [bit false, bit true, col j] =
      value (blockKernel M) (lastIs (bit true)) 2 [bit false, bit true, col j] := by
    refine value_congr _ _ _ fun h hp hl => ?_
    have low := hp.length_le
    simp only [List.length_cons, List.length_nil] at low hl
    have full : taken (blockKernel M) (blockRun n) h.length = 1 := by
      obtain len | len : h.length = 3 ∨ h.length = 4 := by omega
      · rw [len, t₃]
      · rw [len, t₄]
    have mem := rows (h := h) (by omega)
    rw [full] at mem
    exact eq_of_mem_one (hK h) mem
  -- the second replay draws a column
  have column (b : BlockToken n) : c [bit false, bit true] b *
      value c (lastIs (bit true)) 2 ([bit false, bit true] ++ [b]) =
        c [bit false, bit true] b * ((n * (n - 1) / 2 + 1) / n ^ 2 : ℝ) := by
    by_cases h : ∃ j, b = col j
    · obtain ⟨j, rfl⟩ := h
      rw [← value_column (M := M) pos j, ← later j]
      rfl
    · have zero : blockKernel M [bit false, bit true] b = 0 := by
        change pushMass col (uniformVec (Fin n)) b = 0
        exact Finset.sum_eq_zero fun j _ => ite_eq_right fun e => h ⟨j, e.symm⟩
      have mem := (rows (h := [bit false, bit true]) (by simp)).1 b
      rw [zero, zero_div] at mem
      rw [le_antisymm mem.2 mem.1, zero_mul, zero_mul]
  have start : before [] (paddedRun n k) 1 = [bit false] := by
    have key := before_paddedRun (n := n) (k := k) (r := 1) (by omega)
    exact key.trans (by simp [before, blockRun])
  have steps : k + 5 - (((1 : Fin (k + 5)) : ℕ) + 1) = 3 + k := by
    rw [Fin.val_one]
    omega
  rw [blame_eq_value hf (paddedRun_pos k), steps, start,
    value_add_of_reads hc (g' := lastIs (bit true)) (fun w x hw => by
      rw [firstFive, List.take_left' (by simpa using hw)]) k, value_one_step]
  change ∑ b, c [bit false, bit true] b * value c (lastIs (bit true)) 2
    ([bit false, bit true] ++ [b]) = _
  rw [Finset.sum_congr rfl fun b _ => column b, ← Finset.sum_mul, (hc _).sum_eq_one, one_mul]

/-- **The two ends together.** For every sampler with the kernel of `M` the chances for the two
outcomes add up to the chance that the second replay succeeds. -/
theorem pairBlame_firstFive_add_opposite (pos : 0 < n)
    (hf : IsSampler (blockKernel M) (k + 5) μ f) :
    pairBlame μ f (rescues firstFive) (paddedRun n k) 0 (bit true) 1 (bit true) +
        pairBlame μ f (rescues oppositeFirstFive) (paddedRun n k) 0 (bit true) 1 (bit true) =
          (n * (n - 1) / 2 + 1) / n ^ 2 ∧
      blame μ f oppositeFirstFive (paddedRun n k) 1 (bit true) =
        (n * (n - 1) / 2 + 1) / n ^ 2 := by
  have first : before [] (paddedRun n k) 0 = [] := by simp [before]
  have second : before [] (paddedRun n k) 1 = [bit false] := by
    have key := before_paddedRun (n := n) (k := k) (r := 1) (by omega)
    exact key.trans (by simp [before, blockRun])
  have sum := pairBlame_rescues_add_opposite (μ := μ) hf.fibres (s := paddedRun n k) (t := 0)
    (t' := 1) (a := bit true) (a' := bit true) (g := firstFive) (g' := oppositeFirstFive)
    (fun w => by simp [first, oppositeFirstFive]) fun w => by simp [second, oppositeFirstFive]
  have sum' := pairBlame_rescues_add_opposite (μ := μ) hf.fibres (s := paddedRun n k) (t := 0)
    (t' := 1) (a := bit true) (a' := bit true) (g := oppositeFirstFive) (g' := firstFive)
    (fun w => by simp [first, oppositeFirstFive]) fun w => by simp [second, oppositeFirstFive]
  rw [blame_firstFive pos hf] at sum
  exact ⟨sum, by rw [← sum', add_comm, sum]⟩

end Construction

/-- **Two changes in one run: the largest chance, from four later steps on.** The kernel is
`blockKernel M`, the run is `paddedRun n k`, and the outcome is `oppositeFirstFive`. -/
theorem twoChangesUpperEncodesBlocks : TwoChangesUpperEncodesBlocks := by
  intro k n pos even
  have _ : Nonempty (Fin n) := ⟨⟨0, pos⟩⟩
  have zero : paddedRun n k 0 = .bit false := by simp [paddedRun, blockRun]
  have one : paddedRun n k 1 = .bit false := by simp [paddedRun, blockRun]
  have unit (h : List (BlockToken n)) : firstFive h ∈ Icc (0 : ℝ) 1 := by
    rcases firstFive_eq_zero_or_one h with e | e <;> simp [e]
  refine ⟨BlockToken n, inferInstance, inferInstance, fun M => blockKernel (R := Fin 2) M,
    oppositeFirstFive, paddedRun n k, .bit true, card_blockToken n,
    oppositeFirstFive_eq_zero_or_one, ?_, ?_, ?_, fun M =>
      ⟨isRowStochastic_blockKernel, paddedRun_pos k, blockKernel_entry pos M⟩, fun h => ?_,
    fun M => ⟨fun {U} _ {μ} _ {f} hf => ?_, ?_⟩⟩
  · have first : (List.ofFn (paddedRun n k)).take 5 = List.ofFn (blockRun n) := by
      apply List.ext_getElem
      · simp
      · intro i hi _
        have : i < 5 := by
          simp only [List.length_take, List.length_ofFn] at hi
          omega
        simp only [List.getElem_take, List.getElem_ofFn, paddedRun, dite_eq_left this]
    have head : (List.ofFn (paddedRun n k)).head? = some (.bit false) := by
      rw [List.ofFn_succ, List.head?_cons]
      exact congrArg some zero
    rw [oppositeFirstFive, head, ite_eq_right (by simp), firstFive, first]
    simp [lastIs, blockRun]
  · simp [zero]
  · simp [one]
  · obtain ⟨i, j, same⟩ := blockKernel_reads_one_entry (R := Fin 2) pos h
    exact ⟨i, j, fun M M' eq => same M M' (by rw [eq])⟩
  · obtain ⟨sum, second⟩ := pairBlame_firstFive_add_opposite (k := k) pos hf
    refine ⟨second, ?_⟩
    have nonneg := pairBlame_rescues_nonneg (μ := μ) (f := f) (s := paddedRun n k) (t := 0)
      (t' := 1) (a := .bit true) (a' := .bit true) unit
    linarith
  · rw [← exists_sampler_iff_half_zero_block_padded pos even M k]
    refine exists_congr fun U => exists_congr fun _ => exists_congr fun μ => exists_congr fun f =>
      and_congr_right fun _ => and_congr_right fun hf => ?_
    obtain ⟨sum, -⟩ := pairBlame_firstFive_add_opposite (k := k) pos hf
    constructor <;> intro h <;> linarith

end WhichStep.Replay
