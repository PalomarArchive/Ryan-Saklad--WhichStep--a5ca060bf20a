module

public import WhichStep.Replay.BlankSteps
public import WhichStep.Replay.RunsThatDifferStatement
public import WhichStep.Replay.TwoChangesBlocks

/-! # Two changes in one run: blocks of zeros for every number of later steps from four on

`TwoChangesBlocks.lean` builds a kernel from a square matrix `M`, for a run of five tokens. Two
changes are made in the run, at its first and at its second step. Some sampler with this kernel has
the chance zero that the first replay fails and the second succeeds if and only if `M` vanishes on
some half of its rows and some half of its columns. Here the same holds for every longer run
(`exists_sampler_iff_half_zero_block_padded`). After the fifth token the kernel writes blank tokens
only, and the outcome reads the first five tokens (`firstFive`), so the later steps do not matter
(`pairBlame_castAdd`).

The instance is small. For a matrix with `n` rows and `n` columns there are `2 n + 3` tokens
(`card_blockToken`), all probabilities are multiples of `1 / (2 n)` (`blockKernel_entry`), and each
row of the kernel depends on one entry of the matrix (`blockKernel_reads_one_entry`). So for a fixed
number of steps the size of the tables of the kernel and of the outcome is bounded by a polynomial
in `n`. The theorem `twoChangesEncodeBlocks` collects these facts.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open scoped Finset
open Basic.Probability (bernoulliVec_apply_false bernoulliVec_apply_true fairCoin fairCoin_apply
  pushMass uniformVec uniformVec_apply)
open Basic.Sequence (before rollout rollout_congr)

universe u v

/-! ### Samplers that agree on short histories -/

section Agree

variable {V : Type u} {U : Type v} [MeasurableSpace U] {μ : Measure U}

/-- Given the run, a question about two replays reads the sampler only at incomplete histories. -/
theorem pairBlame_congr {f f' : List V → U → V} {T : ℕ}
    (same : ∀ h : List V, h.length < T → f h = f' h) (c : List V → List V → ℝ) (s : Fin T → V)
    (t t' : Fin T) (a a' : V) :
    pairBlame μ f c s t a t' a' = pairBlame μ f' c s t a t' a' := by
  have agree (e e' : List V → U → V) (same : ∀ h : List V, h.length < T → e h = e' h)
      (w : Fin T → U) : rollout e [] T w = rollout e' [] T w :=
    rollout_congr _ _ _ fun i => by rw [same _ (by rw [length_before_nil]; exact i.isLt)]
  have replays (t : Fin T) (a : V) (w : Fin T → U) :
      rollout (changed f t a) [] T w = rollout (changed f' t a) [] T w :=
    agree _ _ (fun h hh => by funext z; simp only [changed, same h hh]) w
  simp only [pairBlame, agree f f' same, replays]

/-- The number of steps of the run may be written in another way. -/
private theorem pairBlame_cast {f : List V → U → V} {T T' : ℕ} (e : T = T')
    (c : List V → List V → ℝ) (s : Fin T' → V) (t t' : Fin T) (a a' : V) :
    pairBlame μ f c s (Fin.cast e t) a (Fin.cast e t') a' =
      pairBlame μ f c (fun r => s (Fin.cast e r)) t a t' a' := by
  subst e
  rfl

end Agree

section Construction

open BlockToken

variable {n : ℕ} {R : Type*} [Zero R] [DecidableEq R]

/-! ### The size of the instance -/

/-- There are `2 n + 3` tokens: a blank token, two bits, `n` rows and `n` columns. -/
theorem card_blockToken (n : ℕ) : Fintype.card (BlockToken n) = 2 * n + 3 := by
  let e : BlockToken n ≃ Unit ⊕ Bool ⊕ Fin n ⊕ Fin n :=
    { toFun := fun
        | blank => .inl ()
        | bit b => .inr (.inl b)
        | row i => .inr (.inr (.inl i))
        | col j => .inr (.inr (.inr j))
      invFun := fun
        | .inl _ => blank
        | .inr (.inl b) => bit b
        | .inr (.inr (.inl i)) => row i
        | .inr (.inr (.inr j)) => col j
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with _ | _ | _ | _ <;> rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_bool, Fintype.card_fin]
  omega

/-- A law on some of the tokens has the entries of the law on their names, and otherwise zeros. -/
private theorem entry_pushMass {A : Type*} [Fintype A] {e : A → BlockToken n}
    (inj : Function.Injective e) {p : A → ℝ}
    (hp : ∀ x, ∃ k : ℕ, k ≤ 2 * n ∧ p x = k / (2 * n)) (a : BlockToken n) :
    ∃ k : ℕ, k ≤ 2 * n ∧ pushMass e p a = k / (2 * n) := by
  by_cases mem : ∃ x, e x = a
  · obtain ⟨x, rfl⟩ := mem
    obtain ⟨k, hk, eq⟩ := hp x
    refine ⟨k, hk, ?_⟩
    rw [pushMass, Finset.sum_eq_single x (fun y _ ne => ite_eq_right fun h => ne (inj h)) (by simp),
      ite_eq_left rfl, eq]
  · refine ⟨0, Nat.zero_le _, ?_⟩
    rw [pushMass, Finset.sum_eq_zero fun x _ => ite_eq_right fun h => mem ⟨x, h⟩]
    simp

/-- All probabilities of the kernel are multiples of `1 / (2 n)`. -/
theorem blockKernel_entry (pos : 0 < n) (M : Matrix (Fin n) (Fin n) R) (h : List (BlockToken n))
    (a : BlockToken n) : ∃ k : ℕ, k ≤ 2 * n ∧ blockKernel M h a = k / (2 * n) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  have bits : Function.Injective (bit (n := n)) := fun _ _ h => by injection h
  have rows : Function.Injective (row (n := n)) := fun _ _ h => by injection h
  have cols : Function.Injective (col (n := n)) := fun _ _ h => by injection h
  have fair (b : Bool) : ∃ k : ℕ, k ≤ 2 * n ∧ fairCoin b = k / (2 * n) :=
    ⟨n, by omega, by rw [fairCoin_apply]; field_simp⟩
  have uniform (i : Fin n) : ∃ k : ℕ, k ≤ 2 * n ∧ uniformVec (Fin n) i = k / (2 * n) :=
    ⟨2, by omega, by rw [uniformVec_apply, Fintype.card_fin]; push_cast; field_simp⟩
  have certain : ∃ k : ℕ, k ≤ 2 * n ∧ (Pi.single blank 1 : BlockToken n → ℝ) a = k / (2 * n) := by
    by_cases eq : a = blank
    · exact ⟨2 * n, le_rfl, by rw [eq, Pi.single_eq_same]; push_cast; field_simp⟩
    · exact ⟨0, Nat.zero_le _, by rw [Pi.single_eq_of_ne eq]; simp⟩
  unfold blockKernel
  split
  · exact entry_pushMass bits fair a
  · exact entry_pushMass bits fair a
  · exact entry_pushMass rows uniform a
  · exact entry_pushMass bits fair a
  · exact entry_pushMass cols uniform a
  · exact certain
  · exact entry_pushMass cols uniform a
  · rename_i x b b' w
    refine entry_pushMass bits (fun y => ?_) a
    obtain ⟨v, le, eq⟩ : ∃ v : ℕ, v ≤ n ∧ (w + (blockMark M b b' w).toNat : ℝ) = v := by
      refine ⟨w + (blockMark M b b' w).toNat, ?_, by push_cast; rfl⟩
      have := (blockMark M b b' w).toNat_le
      omega
    rw [eq]
    cases y
    · refine ⟨2 * (n - v), by omega, ?_⟩
      rw [bernoulliVec_apply_false]
      push_cast [Nat.cast_sub le]
      field_simp
    · refine ⟨2 * v, by omega, ?_⟩
      rw [bernoulliVec_apply_true]
      push_cast
      field_simp
  · exact certain

/-- Each row of the kernel depends on one entry of the matrix, and only on whether it is zero. -/
theorem blockKernel_reads_one_entry (pos : 0 < n) (h : List (BlockToken n)) :
    ∃ i j, ∀ M M' : Matrix (Fin n) (Fin n) R, (M i j = 0 ↔ M' i j = 0) →
      blockKernel M h = blockKernel M' h := by
  by_cases mark : ∃ x i w, h = [x, row i, blank, col w]
  · obtain ⟨x, i, w, rfl⟩ := mark
    refine ⟨i, w, fun M M' same => ?_⟩
    simp only [blockKernel, blockMark, same]
  · refine ⟨⟨0, pos⟩, ⟨0, pos⟩, fun M M' _ => ?_⟩
    unfold blockKernel
    split <;> try rfl
    rename_i x b b' w
    have same : blockMark M b b' w = blockMark M' b b' w := by
      unfold blockMark
      split
      · exact (mark ⟨_, _, _, rfl⟩).elim
      · rfl
      · rfl
    rw [same]

/-! ### More steps -/

/-- The run with `k` more blank tokens at the end. -/
def paddedRun (n k : ℕ) : Fin (k + 5) → BlockToken n :=
  fun r => if h : r.val < 5 then blockRun n ⟨r, h⟩ else blank

/-- The outcome that reads the first five tokens. It is `1` if the fifth token is the bit `1`. -/
noncomputable def firstFive (h : List (BlockToken n)) : ℝ := lastIs (bit true) (h.take 5)

variable {M : Matrix (Fin n) (Fin n) R}

/-- After five tokens the kernel writes blank tokens only. -/
theorem blockKernel_of_le {h : List (BlockToken n)} (long : 5 ≤ h.length) :
    blockKernel M h = Pi.single blank 1 := by
  match h, long with
  | _ :: _ :: _ :: _ :: _ :: _, _ => simp [blockKernel]

/-- The longer run has positive probability. -/
theorem paddedRun_pos (k : ℕ) (r : Fin (k + 5)) :
    0 < blockKernel M (before [] (paddedRun n k) r) (paddedRun n k r) := by
  by_cases hr : r.val < 5
  · have same : before [] (paddedRun n k) r = before [] (blockRun n) ⟨r, hr⟩ := by
      apply List.ext_getElem
      · simp only [before, List.nil_append, List.length_take, List.length_ofFn]
        omega
      · intro i hi _
        have : i < 5 := by
          simp only [before, List.nil_append, List.length_take, List.length_ofFn] at hi
          omega
        simp only [before, List.nil_append, List.getElem_take, List.getElem_ofFn, paddedRun,
          dite_eq_left this]
    have here : paddedRun n k r = blockRun n ⟨r, hr⟩ := dite_eq_left hr
    rw [same, here]
    exact blockRun_pos _
  · have here : paddedRun n k r = blank := dite_eq_right hr
    rw [blockKernel_of_le (by rw [length_before_nil]; omega), here, Pi.single_eq_same]
    exact one_pos

/-- **More later steps.** Let `n` be positive and even, and let `k` be any number. Take the kernel
of `M`, the run with `k` more blank tokens and the outcome that reads the first five tokens. The
first change puts the bit `1` at step `0`, and the second puts it at step `1`. The chance that the
first replay fails and the second succeeds, given the run, is zero for some sampler if and only if
`M` vanishes on some half of the rows and some half of the columns. -/
theorem exists_sampler_iff_half_zero_block_padded (pos : 0 < n) (even : Even n)
    (M : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    (∃ (U : Type) (_ : MeasurableSpace U) (μ : Measure U)
        (f : List (BlockToken n) → U → BlockToken n),
      IsProbabilityMeasure μ ∧ IsSampler (blockKernel M) (k + 5) μ f ∧
        pairBlame μ f (rescues firstFive) (paddedRun n k) 0 (bit true) 1 (bit true) = 0) ↔
      ∃ A B : Finset (Fin n), #A = n / 2 ∧ #B = n / 2 ∧ ∀ i ∈ A, ∀ j ∈ B, M i j = 0 := by
  have reads : ReadsFirst (rescues (firstFive (n := n))) (rescues (lastIs (bit true))) 5 5 :=
    readsFirst_rescues (fun w x hw => by rw [firstFive, List.take_left' hw])
      fun w x hw => by rw [firstFive, List.take_left' hw]
  -- the last `k` steps can be left out
  have short {U : Type} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
      {f : List (BlockToken n) → U → BlockToken n} (hf : IsSampler (blockKernel M) (k + 5) μ f) :
      pairBlame μ f (rescues firstFive) (paddedRun n k) 0 (bit true) 1 (bit true) =
        pairBlame μ f (rescues (lastIs (bit true))) (blockRun n) 0 (bit true) 1 (bit true) := by
    have e : 5 + k = k + 5 := Nat.add_comm 5 k
    have hf' : IsSampler (blockKernel M) (5 + k) μ f := by rwa [e]
    have cut := pairBlame_castAdd (T := 5) (j := k) hf' (s := fun r => paddedRun n k (Fin.cast e r))
      (fun r => by
        have := paddedRun_pos (M := M) k (Fin.cast e r)
        have same : before [] (fun r => paddedRun n k (Fin.cast e r)) r =
            before [] (paddedRun n k) (Fin.cast e r) := by
          apply List.ext_getElem
          · simp only [before, List.nil_append, List.length_take, List.length_ofFn, Fin.val_cast]
            omega
          · intro i _ _
            simp only [before, List.nil_append, List.getElem_take, List.getElem_ofFn, Fin.cast_mk]
        rw [same]
        exact this) reads 0 1 (bit true) (bit true)
    rw [← pairBlame_cast e] at cut
    have zero : Fin.cast e (Fin.castAdd k (0 : Fin 5)) = 0 := Fin.ext (by simp)
    have one : Fin.cast e (Fin.castAdd k (1 : Fin 5)) = 1 := Fin.ext (by simp)
    have run : (fun r => paddedRun n k (Fin.cast e (Fin.castAdd k r))) = blockRun n :=
      funext fun r => dite_eq_left r.isLt
    rw [zero, one, run] at cut
    exact cut
  rw [← exists_sampler_iff_half_zero_block pos even M]
  constructor
  · rintro ⟨U, _, μ, f, _, hf, zero⟩
    exact ⟨U, _, μ, f, inferInstance, hf.mono (by omega), (short hf).symm.trans zero⟩
  · rintro ⟨U, _, μ, f, _, hf, zero⟩
    let f' (h : List (BlockToken n)) (z : U) : BlockToken n := if h.length < 5 then f h z else blank
    have early (h : List (BlockToken n)) (hh : h.length < 5) : f' h = f h :=
      funext fun z => ite_eq_left hh
    have late (h : List (BlockToken n)) (hh : ¬ h.length < 5) : f' h = fun _ => blank :=
      funext fun z => ite_eq_right hh
    have hf' : IsSampler (blockKernel M) (k + 5) μ f' := by
      refine ⟨fun h => ?_, fun h _ => ?_⟩
      · by_cases hh : h.length < 5
        · rw [early h hh]
          exact hf.fibres h
        · rw [late h hh]
          exact fun _ => MeasurableSet.const _
      · by_cases hh : h.length < 5
        · rw [early h hh]
          exact hf.law h hh
        · rw [late h hh, blockKernel_of_le (by omega)]
          intro b
          by_cases eq : blank = b
          · subst eq
            simp
          · simp [eq, Ne.symm eq]
    exact ⟨U, _, μ, f', inferInstance, hf',
      (short hf').trans ((pairBlame_congr early _ _ _ _ _ _).trans zero)⟩

end Construction

/-- **Two changes in one run, from four later steps on.** For every even `n > 0` and every number of
later steps from four on there are `2 n + 3` tokens, a failed run, two changes of it at its first
two steps, an outcome with the values `0` and `1`, and for every `n × n` matrix `M` of zeros and
ones a kernel with probabilities that are multiples of `1 / (2 n)`, for which the following holds.
Some sampler with the kernel of `M` has the chance zero that, given the run, the first replay fails
and the second succeeds, if and only if `M` vanishes on some half of the rows and some half of the
columns. -/
theorem twoChangesEncodeBlocks : TwoChangesEncodeBlocks := by
  intro k n pos even
  have _ : Nonempty (Fin n) := ⟨⟨0, pos⟩⟩
  have zero : paddedRun n k 0 = .bit false := by simp [paddedRun, blockRun]
  have one : paddedRun n k 1 = .bit false := by simp [paddedRun, blockRun]
  refine ⟨BlockToken n, inferInstance, inferInstance, fun M => blockKernel (R := Fin 2) M,
    firstFive, paddedRun n k, .bit true, card_blockToken n, fun h => ?_, ?_, ?_, ?_, fun M =>
      ⟨isRowStochastic_blockKernel, paddedRun_pos k, blockKernel_entry pos M⟩, fun h => ?_,
    fun M => exists_sampler_iff_half_zero_block_padded pos even M k⟩
  · unfold firstFive lastIs
    split
    · exact .inr rfl
    · exact .inl rfl
  · have first : (List.ofFn (paddedRun n k)).take 5 = List.ofFn (blockRun n) := by
      apply List.ext_getElem
      · simp
      · intro i hi _
        have : i < 5 := by
          simp only [List.length_take, List.length_ofFn] at hi
          omega
        simp only [List.getElem_take, List.getElem_ofFn, paddedRun, dite_eq_left this]
    rw [firstFive, first]
    simp [lastIs, blockRun]
  · simp [zero]
  · simp [one]
  · obtain ⟨i, j, same⟩ := blockKernel_reads_one_entry (R := Fin 2) pos h
    exact ⟨i, j, fun M M' eq => same M M' (by rw [eq])⟩

end WhichStep.Replay
