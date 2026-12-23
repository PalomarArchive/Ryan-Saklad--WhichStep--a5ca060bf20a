module

public import WhichStep.Replay.TwoWorldsShort
public import WhichStep.Replay.UnlikelyTokensStatement

/-! # Later steps do not change a question about the first tokens

Suppose that a question about two transcripts reads only their first tokens (`ReadsFirst`). Then the
steps that come after these tokens do not matter, whatever the kernel does there. In particular one
can add steps with one certain token. So a construction for a fixed number of steps also works for
every larger number of steps.

* `pairMean_add_of_readsFirst`: the mean under one sampler does not change.
* `pairValues_add_of_readsFirst`: the set of the values under all samplers for one kernel does not
  change.
* `value_add_of_reads`: the chance of success does not change.
* `pairBlame_castAdd`: given the run, the mean of a question about two replays does not change.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Probability (IsCoupling IsProbVec IsRowStochastic isCoupling_mul)
open Basic.Sampling (IsCalibrated MeasurableFibres isCoupling_sharedNoiseTable)
open Basic.Sequence (JointPolicy TokenKernel before coupledTrace coupledTrace_prod)

universe u v

variable {V : Type u}

/-- The question `c` reads only the first `n` tokens of the first transcript and the first `n'`
tokens of the second. Its answer is what `c'` says about these first tokens. -/
def ReadsFirst (c c' : List V → List V → ℝ) (n n' : ℕ) : Prop :=
  ∀ ⦃w w' : List V⦄, w.length = n → w'.length = n' → ∀ x x', c (w ++ x) (w' ++ x') = c' w w'

/-- If an outcome reads only the first tokens, then so does the question whether the first run fails
and the second succeeds. -/
theorem readsFirst_rescues {g g' : List V → ℝ} {n n' : ℕ}
    (first : ∀ w x : List V, w.length = n → g (w ++ x) = g' w)
    (second : ∀ w x : List V, w.length = n' → g (w ++ x) = g' w) :
    ReadsFirst (rescues g) (rescues g') n n' := by
  intro w w' hw hw' x x'
  rw [rescues, rescues, first w x hw, second w' x' hw']

variable {c c' : List V → List V → ℝ} {m : ℕ} {h h' : List V}

private theorem ReadsFirst.cons (reads : ReadsFirst c c' (h.length + (m + 1)) (h'.length + (m + 1)))
    (b b' : V) : ReadsFirst c c' ((h ++ [b]).length + m) ((h' ++ [b']).length + m) := by
  intro w w' hw hw' x x'
  refine reads ?_ ?_ x x' <;>
    simp only [List.length_append, List.length_singleton] at hw hw' <;> omega

/-! ### Two runs drawn step by step -/

section Trace

variable [Fintype V] {J : JointPolicy V}

/-- If the pair of next tokens has total mass one at every pair of histories that can occur, then
the pair of the next `j` tokens has total mass one. -/
private theorem coupledTrace_mass (j : ℕ) {h h' : List V}
    (mass : ∀ g g' : List V, h.length ≤ g.length → g.length < h.length + j →
      g.length + h'.length = g'.length + h.length → ∑ b, ∑ b', J g g' b b' = 1) :
    ∑ x, ∑ y, coupledTrace J h h' j x y = 1 := by
  induction j generalizing h h' with
  | zero => simp
  | succ j ih =>
    have step := coupledTrace_mean_succ J (fun _ _ => 1) j h h'
    simp only [mul_one] at step
    rw [step, ← mass h h' le_rfl (by omega) (by omega)]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [ih fun g g' low high len => mass g g' ?_ ?_ ?_, mul_one] <;>
      simp only [List.length_append, List.length_singleton] at low high len <;> omega

/-- **Later steps of a pair of runs do not matter.** Let the question read only the first `m` later
tokens of the two runs. If all later pairs of tokens have total mass one, then the mean of the
question with `m + j` later tokens is its mean with `m` later tokens. -/
theorem coupledTrace_mean_add_of_readsFirst (j : ℕ)
    (reads : ReadsFirst c c' (h.length + m) (h'.length + m))
    (mass : ∀ g g' : List V, h.length + m ≤ g.length → g.length < h.length + (m + j) →
      g.length + h'.length = g'.length + h.length → ∑ b, ∑ b', J g g' b b' = 1) :
    ∑ x, ∑ y, coupledTrace J h h' (m + j) x y * c (h ++ List.ofFn x) (h' ++ List.ofFn y) =
      ∑ x, ∑ y, coupledTrace J h h' m x y * c' (h ++ List.ofFn x) (h' ++ List.ofFn y) := by
  induction m generalizing h h' with
  | zero =>
    rw [Nat.zero_add]
    simp_rw [reads (Nat.add_zero _).symm (Nat.add_zero _).symm, ← Finset.sum_mul]
    rw [coupledTrace_mass j fun g g' low high len => mass g g' low (by omega) len]
    simp
  | succ m ih =>
    rw [Nat.add_right_comm, coupledTrace_mean_succ, coupledTrace_mean_succ]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [ih (reads.cons b b') fun g g' low high len => mass g g' ?_ ?_ ?_] <;>
      simp only [List.length_append, List.length_singleton] at low high len <;> omega

/-- A joint law of two laws has total mass one. -/
private theorem sum_coupling {p q : V → ℝ} {J : V → V → ℝ} (hJ : IsCoupling p q J)
    (hp : IsProbVec p) : ∑ b, ∑ b', J b b' = 1 := by
  simp_rw [hJ.row, hp.sum_eq_one]

end Trace

/-! ### One sampler -/

section Sampler

variable {U : Type v} [MeasurableSpace U] {μ : Measure U} {f : List V → U → V} {K : TokenKernel V}

/-- A sampler of `T` steps is a sampler of fewer steps. -/
theorem IsSampler.mono {T T' : ℕ} (hf : IsSampler K T μ f) (le : T' ≤ T) : IsSampler K T' μ f :=
  ⟨hf.fibres, fun h hh => hf.law h (hh.trans_le le)⟩

variable [Fintype V]

/-- **Later steps do not change the mean.** Let the question read only the first `m` later tokens of
the two runs. Then its mean with `m + j` later steps is its mean with `m` later steps. -/
theorem pairMean_add_of_readsFirst [IsProbabilityMeasure μ] (fibres : ∀ h, MeasurableFibres (f h))
    (reads : ReadsFirst c c' (h.length + m) (h'.length + m)) (j : ℕ) :
    pairMean μ f c (m + j) h h' = pairMean μ f c' m h h' := by
  rw [pairMean_eq_coupledTrace_mean fibres, pairMean_eq_coupledTrace_mean fibres]
  exact coupledTrace_mean_add_of_readsFirst j reads fun g g' _ _ _ =>
    sum_coupling (isCoupling_sharedNoiseTable (fibres g) (fibres g'))
      (IsCalibrated.isProbVec (fibres g) fun _ => rfl)

private theorem value_eq_of_const (hK : IsRowStochastic K) {g : List V → ℝ} {y : ℝ} (j : ℕ)
    {h : List V} (const : ∀ x, g (h ++ x) = y) : value K g j h = y := by
  induction j generalizing h with
  | zero => simpa [value_at_end] using const []
  | succ j ih =>
    have next (b : V) : value K g j (h ++ [b]) = y :=
      ih fun x => by rw [List.append_assoc]; exact const _
    simp_rw [value_one_step, next, ← Finset.sum_mul, (hK h).sum_eq_one, one_mul]

/-- **Later steps do not change the chance of success.** Let the outcome read only the first `m`
later tokens. Then its mean with `m + j` later tokens is its mean with `m` later tokens. -/
theorem value_add_of_reads (hK : IsRowStochastic K) {g g' : List V → ℝ} {m : ℕ} {h : List V}
    (reads : ∀ w x : List V, w.length = h.length + m → g (w ++ x) = g' w) (j : ℕ) :
    value K g (m + j) h = value K g' m h := by
  induction m generalizing h with
  | zero => rw [Nat.zero_add, value_at_end, value_eq_of_const hK j fun x => reads h x rfl]
  | succ m ih =>
    rw [Nat.add_right_comm, value_one_step, value_one_step]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ih fun w x hw => reads w x ?_]
    simp only [List.length_append, List.length_singleton] at hw
    omega

/-- The mean under tables does not change either. -/
theorem tableMean_add_of_readsFirst [DecidableEq V] (hK : IsRowStochastic K) {M : AnswerTables V}
    (hM : HasKernel K M) (len : h.length = h'.length)
    (reads : ReadsFirst c c' (h.length + m) (h'.length + m)) (j : ℕ) :
    tableMean M c (m + j) h h' = tableMean M c' m h h' :=
  coupledTrace_mean_add_of_readsFirst j reads fun g _ _ _ hl =>
    sum_coupling (hM.isCoupling (by omega)) (hK g)

end Sampler

/-! ### All samplers for one kernel -/

/-- **Later steps do not change the values that occur.** Let the question read only the first `m`
later tokens of two runs that start from histories of equal length. Then with `m + j` later steps
the samplers for the kernel give it the same values as with `m` later steps. -/
theorem pairValues_add_of_readsFirst [Fintype V] [DecidableEq V] {K : TokenKernel V}
    (hK : IsRowStochastic K) (len : h.length = h'.length)
    (reads : ReadsFirst c c' (h.length + m) (h'.length + m)) (j : ℕ) :
    pairValues K c (m + j) h h' = pairValues K c' m h h' := by
  ext r
  constructor
  · rintro ⟨U, _, μ, f, _, hf, rfl⟩
    exact ⟨U, _, μ, f, inferInstance, hf.mono (by omega),
      (pairMean_add_of_readsFirst hf.fibres reads j).symm⟩
  · rintro ⟨U, _, μ, f, _, hf, rfl⟩
    obtain ⟨M, hM, mean⟩ := exists_tables_of_sampler hK hf
    obtain ⟨U', _, μ', f', _, hf', mean'⟩ :=
      exists_sampler_of_tableMean hK hM (h.length + (m + j))
    refine ⟨U', _, μ', f', inferInstance, hf', ?_⟩
    rw [mean' c (m + j) len le_rfl, tableMean_add_of_readsFirst hK hM len reads,
      mean c' m len le_rfl]

/-! ### The two ends of the recursion -/

section Recursion

variable [Fintype V] {Q Q' : List V → Set (V → ℝ)}

private theorem pairLow_eq_of_const {y : ℝ} (j : ℕ) {h h' : List V}
    (prob : ∀ g : List V, h.length ≤ g.length → (Q g).Nonempty ∧ ∀ p ∈ Q g, IsProbVec p)
    (prob' : ∀ g : List V, h'.length ≤ g.length → (Q' g).Nonempty ∧ ∀ p ∈ Q' g, IsProbVec p)
    (const : ∀ x x', c (h ++ x) (h' ++ x') = y) : pairLow Q Q' c j h h' = y := by
  induction j generalizing h h' with
  | zero => simpa [pairLow] using const [] []
  | succ j ih =>
    have next (b b' : V) : pairLow Q Q' c j (h ++ [b]) (h' ++ [b']) = y :=
      ih (fun g hg => prob g ((by simp : h.length ≤ (h ++ [b]).length).trans hg))
        (fun g hg => prob' g ((by simp : h'.length ≤ (h' ++ [b']).length).trans hg))
        fun x x' => by rw [List.append_assoc, List.append_assoc]; exact const _ _
    obtain ⟨⟨p, hp⟩, laws⟩ := prob h le_rfl
    obtain ⟨⟨q, hq⟩, laws'⟩ := prob' h' le_rfl
    rw [pairLow]
    simp_rw [next, ← Finset.sum_mul]
    refine (congrArg sInf (Set.ext fun r => ?_)).trans (csInf_singleton y)
    rw [mem_singleton_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨p, hp, q, -, J, hJ, rfl⟩
      rw [sum_coupling hJ (laws p hp), one_mul]
    · rintro rfl
      exact ⟨p, hp, q, hq, _, isCoupling_mul (laws p hp) (laws' q hq), by
        rw [sum_coupling (isCoupling_mul (laws p hp) (laws' q hq)) (laws p hp), one_mul]⟩

/-- **Later steps do not change the lower end of the recursion.** Let the question read only the
first `m` later tokens of the two runs. Let the allowed laws of the later steps be nonempty sets of
probability vectors. Then the lower end with `m + j` later steps is the lower end with `m` later
steps. -/
theorem pairLow_add_of_readsFirst
    (prob : ∀ g : List V, h.length + m ≤ g.length → (Q g).Nonempty ∧ ∀ p ∈ Q g, IsProbVec p)
    (prob' : ∀ g : List V, h'.length + m ≤ g.length → (Q' g).Nonempty ∧ ∀ p ∈ Q' g, IsProbVec p)
    (reads : ReadsFirst c c' (h.length + m) (h'.length + m)) (j : ℕ) :
    pairLow Q Q' c (m + j) h h' = pairLow Q Q' c' m h h' := by
  induction m generalizing h h' with
  | zero =>
    rw [Nat.zero_add]
    exact pairLow_eq_of_const j prob prob' fun x x' => reads rfl rfl x x'
  | succ m ih =>
    have next (b b' : V) : pairLow Q Q' c (m + j) (h ++ [b]) (h' ++ [b']) =
        pairLow Q Q' c' m (h ++ [b]) (h' ++ [b']) := by
      refine ih (fun g hg => prob g ?_) (fun g hg => prob' g ?_) (reads.cons b b') <;>
        simp only [List.length_append, List.length_singleton] at hg <;> omega
    rw [Nat.add_right_comm, pairLow, pairLow]
    simp_rw [next]

end Recursion

/-! ### Two changes in one run -/

section TwoChanges

variable [Fintype V] {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
  {f : List V → U → V} {K : TokenKernel V} {T j : ℕ}

omit [Fintype V] in
private theorem before_castAdd (s : Fin (T + j) → V) (r : Fin T) :
    before [] s (Fin.castAdd j r) = before [] (fun i => s (Fin.castAdd j i)) r := by
  apply List.ext_getElem
  · have := r.isLt
    simp only [before, List.nil_append, List.length_take, List.length_ofFn, Fin.val_castAdd]
    omega
  · intro i hi hi'
    simp [before]

/-- **Later steps of the run do not change a question about two replays.** The run `s` has positive
probability, and both changes are among its first `T` steps. The question reads only the first `T`
tokens of the two replays. Then the last `j` steps of the run can be left out. -/
theorem pairBlame_castAdd (hf : IsSampler K (T + j) μ f) {s : Fin (T + j) → V}
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (reads : ReadsFirst c c' T T) (t t' : Fin T)
    (a a' : V) :
    pairBlame μ f c s (Fin.castAdd j t) a (Fin.castAdd j t') a' =
      pairBlame μ f c' (fun r => s (Fin.castAdd j r)) t a t' a' := by
  classical
  rw [pairBlame_eq_sum μ hf.fibres, pairBlame_eq_sum μ hf.fibres]
  have prob (r : ℕ) := isProbabilityMeasure_noiseGiven hf pos r
  have fibres (t : Fin (T + j)) (a : V) (h : List V) :=
    measurableFibres_replayed hf.fibres s t a h
  have key := coupledTrace_mean_add_of_readsFirst (V := V) (m := T) (h := []) (h' := []) j
    (c := c) (c' := c')
    (J := posteriorPair μ f s (replayed f s (Fin.castAdd j t) a)
      (replayed f s (Fin.castAdd j t') a')) (by simpa using reads) fun g g' _ _ hl => by
        have := prob g.length
        exact sum_coupling (isCoupling_posteriorPair μ f s (fibres _ _ _) (fibres _ _ _)
          (by simpa using hl)) (IsCalibrated.isProbVec (fibres _ _ _) fun _ => rfl)
  simp only [List.nil_append] at key
  rw [key]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1
  rw [coupledTrace_prod, coupledTrace_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have len (z : Fin T → V) : (before [] z i).length = i := length_before_nil z i
  have noise : noiseGiven μ f s i.1 = noiseGiven μ f (fun r => s (Fin.castAdd j r)) i.1 := by
    unfold noiseGiven
    rw [dite_eq_left (show i.1 < T + j by omega), dite_eq_left i.isLt]
    have same := before_castAdd s i
    rw [← same]
    rfl
  have answers (t : Fin T) (a : V) : replayed f s (Fin.castAdd j t) a =
      replayed f (fun r => s (Fin.castAdd j r)) t a := rfl
  rw [posteriorPair, posteriorPair, len, noise, answers, answers]

end TwoChanges

end WhichStep.Replay
