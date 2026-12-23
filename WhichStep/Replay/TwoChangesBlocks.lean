module

public import WhichStep.Replay.LastTwoSteps

/-! # Two changes in one run: four later steps encode a block of zeros

Take a run of positive probability and two changes of it, the second one step after the first. Both
replays keep the noise of the run. How likely is it that the first replay fails and the second
succeeds? The chance depends on the sampler. If at most three tokens follow the first change, a
recursion computes the least chance over all samplers with a given kernel
(`TwoChangesAttained.lean`). If four tokens follow, the question whether the chance is zero for some
sampler can encode a question about a square matrix: does it vanish on some half of its rows and
some half of its columns (`exists_sampler_iff_half_zero_block`)?

Let `M` be a matrix with `n` rows and `n` columns, both numbered from `0` to `n - 1`. The table
shows the run and what the kernel draws in its two replays.

| step | the run | the first change | the second change |
|---|---|---|---|
| 0 | the bit `0` | the bit `1` | the bit `0` |
| 1 | the bit `0` | a uniform row `i` | the bit `1` |
| 2 | the bit `0` | a blank token | a uniform column `j` |
| 3 | a blank token | a uniform column `u` | a uniform column `u` |
| 4 | a blank token | success with chance `(u + φ) / n` | success with chance `(u + φ') / n` |

The mark `φ` is `1` if `M i u = 0`, and `0` otherwise. The mark `φ'` is `1` if `u = j`, and `0`
otherwise. The first three tokens of the run have probability one half each, and its last two are
certain.

*Proof.* Under every joint law of the last two steps, each `u` with `φ = 0` and `φ' = 1` adds at
least `1 / n ^ 2` to the chance (`card_div_sq_le_lastTwo`). There is such a `u` exactly when
`M i j ≠ 0`, and then it is `j`. The token of the run at step 1 has probability one half. So, given
the run, no row has a probability above `2 / n`, and at least half of the rows have positive
probability. The same holds for the columns at step 2, and the row and the column are independent.
If the chance is zero, `M` vanishes on all these rows and columns. Conversely, for a block of zeros
let the run get its bit `0` at step 1 only from noises that give a row of the block, and at step 2
only from noises that give a column of the block (`blockSampler`).
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open scoped Finset
open Basic.Bounds (rowEnvelope)
open Basic.Probability (IsCoupling IsProbVec IsRowStochastic bernoulliVec fairCoin fairCoin_apply
  isProbVec_bernoulliVec isProbVec_fairCoin isProbVec_pushMass isProbVec_uniformVec pushMass
  pushMass_comp pushMass_fst_uniformVec pushMass_integral pushMass_snd_uniformVec
  pushMass_uniformVec_apply toMeasure uniformVec uniformVec_apply)
open Basic.Sampling (IsCalibrated)
open Basic.Sequence (JointPolicy TokenKernel before coupledTrace coupledTrace_nonneg
  measurableFibres_rollout rollout rollout_eq_iff)

universe u v

/-! ### Parts of a law -/

section Tools

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- If the second token is certain, then the joint law is the law of the first token. -/
private theorem apply_of_single_right {p : V → ℝ} {b' : V} {J : V → V → ℝ}
    (hJ : IsCoupling p (Pi.single b' 1) J) (b : V) : J b b' = p b := by
  rw [← hJ.row b]
  symm
  refine Finset.sum_eq_single b' (fun y _ ne => ?_) fun h => (h (Finset.mem_univ b')).elim
  exact hJ.eq_zero_of_right_eq_zero (Pi.single_eq_of_ne ne 1) b

/-- If the first token is certain, then the joint law is the law of the second token. -/
private theorem apply_of_single_left {q : V → ℝ} {b : V} {J : V → V → ℝ}
    (hJ : IsCoupling (Pi.single b 1) q J) (b' : V) : J b b' = q b' := by
  rw [← hJ.col b']
  symm
  refine Finset.sum_eq_single b (fun y _ ne => ?_) fun h => (h (Finset.mem_univ b)).elim
  exact hJ.eq_zero_of_left_eq_zero (Pi.single_eq_of_ne ne 1) b'

/-- Every part of a law that is certain of `b` is certain of `b`. -/
private theorem eq_single_of_mem {b : V} {α : ℝ} {r : V → ℝ}
    (hr : r ∈ rowEnvelope (Pi.single b 1) α) : r = Pi.single b 1 := by
  have other (a : V) (ne : a ≠ b) : r a = 0 := by
    refine le_antisymm ?_ (hr.1 a).1
    simpa [Pi.single_eq_of_ne ne] using (hr.1 a).2
  funext a
  by_cases eq : a = b
  · subst eq
    rw [Pi.single_eq_same, ← hr.2]
    exact (Finset.sum_eq_single a (fun y _ ne => other y ne) (by simp)).symm
  · rw [other a eq, Pi.single_eq_of_ne eq]

omit [DecidableEq V] in
/-- The only part of a law with all of its mass is the law. -/
theorem eq_of_mem_one {q r : V → ℝ} (hq : IsProbVec q) (hr : r ∈ rowEnvelope q 1) :
    r = q := by
  have le (a : V) : r a ≤ q a := by simpa using (hr.1 a).2
  funext a
  exact (Finset.sum_eq_sum_iff_of_le fun a _ => le a).mp (hr.2.trans hq.sum_eq_one.symm) a
    (Finset.mem_univ a)

/-- A part of mass `α` of a uniform draw from `n` tokens gives positive probability to at least
`α n` of them. -/
private theorem le_card_support {n : ℕ} {e : Fin n → V} {α : ℝ} (pos : 0 < α) {r : V → ℝ}
    (hr : r ∈ rowEnvelope (pushMass e (uniformVec (Fin n))) α) :
    α * n ≤ #{i | r (e i) ≠ 0} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have sum : (1 : ℝ) ≤
      ∑ a, pushMass e (uniformVec (Fin n)) a * (if r a ≠ 0 then 1 / α else 0) := by
    refine hr.2.symm.trans_le (Finset.sum_le_sum fun a _ => ?_)
    by_cases h : r a = 0
    · simp [h]
    · simpa [h, div_eq_mul_inv] using (hr.1 a).2
  have eq : ∑ i, uniformVec (Fin n) i * (if r (e i) ≠ 0 then 1 / α else 0) =
      #{i | r (e i) ≠ 0} / (α * n) := by
    rw [Finset.card_filter]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [uniformVec_apply, Fintype.card_fin]
    split_ifs
    · field_simp
    · simp
  rwa [pushMass_integral, eq, le_div_iff₀ (by positivity), one_mul] at sum

end Tools

/-! ### The kernel built from a matrix -/

/-- The tokens of the construction: a token without information, a bit, a row, or a column. -/
inductive BlockToken (n : ℕ)
  | blank
  | bit (b : Bool)
  | row (i : Fin n)
  | col (j : Fin n)
  deriving DecidableEq, Fintype

open BlockToken

section Construction

variable {n : ℕ} {R : Type*} [Zero R] [DecidableEq R]

/-- The mark of the column `u` after the later steps with the tokens `a` and `b`.

* After a row `i` the columns `u` with `M i u = 0` have the mark `1`, and the others the mark `0`.
* After a column `j` this column has the mark `1`, and the others have the mark `0`. -/
def blockMark (M : Matrix (Fin n) (Fin n) R) : BlockToken n → BlockToken n → Fin n → Bool
  | row i, blank, u => decide (M i u = 0)
  | bit true, col j, u => decide (u = j)
  | _, _, _ => false

/-- The kernel of the construction. The first token is a fair bit.

* After the bit `1` come a uniform row and a blank token.
* After the bit `0` comes a second fair bit. If it is `1`, a uniform column follows. If it is `0`, a
  third fair bit and two blank tokens follow.

In the first case, and in the second case after the second bit `1`, a uniform column `u` comes next.
Then the last token is the bit `1` with probability `(u + φ) / n`, where `φ` is the mark of `u`
(`blockMark`), and otherwise the bit `0`. -/
noncomputable def blockKernel (M : Matrix (Fin n) (Fin n) R) : TokenKernel (BlockToken n)
  | [] => pushMass bit fairCoin
  | [bit false] => pushMass bit fairCoin
  | [bit true] => pushMass row (uniformVec (Fin n))
  | [bit false, bit false] => pushMass bit fairCoin
  | [bit false, bit true] => pushMass col (uniformVec (Fin n))
  | [bit false, bit false, _] => Pi.single blank 1
  | [_, _, _] => pushMass col (uniformVec (Fin n))
  | [_, a, b, col u] => pushMass bit (bernoulliVec ((u + (blockMark M a b u).toNat) / n))
  | _ => Pi.single blank 1

/-- The run: three times the bit `0`, and then two blank tokens. -/
def blockRun (n : ℕ) : Fin 5 → BlockToken n :=
  ![bit false, bit false, bit false, blank, blank]

variable {M : Matrix (Fin n) (Fin n) R}

/-- The kernel gives a probability vector after every history. -/
theorem isRowStochastic_blockKernel [Nonempty (Fin n)] : IsRowStochastic (blockKernel M) := by
  intro h
  unfold blockKernel
  split
  · exact isProbVec_pushMass _ isProbVec_fairCoin
  · exact isProbVec_pushMass _ isProbVec_fairCoin
  · exact isProbVec_pushMass _ isProbVec_uniformVec
  · exact isProbVec_pushMass _ isProbVec_fairCoin
  · exact isProbVec_pushMass _ isProbVec_uniformVec
  · exact Basic.Decision.isProbVec_single _
  · exact isProbVec_pushMass _ isProbVec_uniformVec
  · rename_i x a b u
    refine isProbVec_pushMass _ (isProbVec_bernoulliVec (by positivity) ?_)
    have le : (u : ℕ) + (blockMark M a b u).toNat ≤ n := by
      have := (blockMark M a b u).toNat_le
      omega
    exact div_le_one_of_le₀ (by exact_mod_cast le) (Nat.cast_nonneg n)
  · exact Basic.Decision.isProbVec_single _

private theorem pushMass_bit_fairCoin (b : Bool) :
    pushMass (bit (n := n)) fairCoin (bit b) = 1 / 2 := by
  cases b <;> simp [pushMass, fairCoin_apply]

private theorem pushMass_bit_true (p : ℝ) :
    pushMass (bit (n := n)) (bernoulliVec p) (bit true) = p := by
  simp [pushMass, bernoulliVec]

/-- The probabilities that the steps gave to the tokens of the run: one half for the first three
steps, and one for the last two. -/
theorem taken_blockRun :
    taken (blockKernel M) (blockRun n) 0 = 1 / 2 ∧ taken (blockKernel M) (blockRun n) 1 = 1 / 2 ∧
      taken (blockKernel M) (blockRun n) 2 = 1 / 2 ∧ taken (blockKernel M) (blockRun n) 3 = 1 ∧
        taken (blockKernel M) (blockRun n) 4 = 1 :=
  have certain := Pi.single_eq_same (M := fun _ => ℝ) (blank : BlockToken n) 1
  ⟨pushMass_bit_fairCoin false, pushMass_bit_fairCoin false, pushMass_bit_fairCoin false,
    certain, certain⟩

/-- The run has positive probability. Its first three tokens have probability one half each, and
its last two are certain. -/
theorem blockRun_pos (r : Fin 5) :
    0 < blockKernel M (before [] (blockRun n) r) (blockRun n r) := by
  have eq : taken (blockKernel M) (blockRun n) r =
      blockKernel M (before [] (blockRun n) r) (blockRun n r) := dite_eq_left r.isLt
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := taken_blockRun (n := n) (M := M)
  rw [← eq]
  fin_cases r <;> simp [h₀, h₁, h₂, h₃, h₄]

/-! ### Every sampler -/

section Sampler

variable {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
  {f : List (BlockToken n) → U → BlockToken n}

/-- If the chance is zero, the pairs of next tokens that occur also have chance zero. -/
private theorem mean_eq_zero {V : Type*} [Fintype V] {J : JointPolicy V}
    (nonneg : ∀ h h' b b', 0 ≤ J h h' b b') {c : List V → List V → ℝ} (hc : ∀ h h', 0 ≤ c h h')
    {m : ℕ} {h h' : List V}
    (zero : ∑ x, ∑ y, coupledTrace J h h' (m + 1) x y *
      c (h ++ List.ofFn x) (h' ++ List.ofFn y) = 0) {b b' : V} (occurs : J h h' b b' ≠ 0) :
    ∑ x, ∑ y, coupledTrace J (h ++ [b]) (h' ++ [b']) m x y *
      c (h ++ [b] ++ List.ofFn x) (h' ++ [b'] ++ List.ofFn y) = 0 := by
  have mean_nonneg (g g' : List V) : 0 ≤ ∑ x, ∑ y, coupledTrace J g g' m x y *
      c (g ++ List.ofFn x) (g' ++ List.ofFn y) :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (coupledTrace_nonneg nonneg _ _ _ _ _) (hc _ _)
  rw [coupledTrace_mean_succ] at zero
  have terms (b b' : V) := mul_nonneg (nonneg h h' b b') (mean_nonneg (h ++ [b]) (h' ++ [b']))
  have row := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
    Finset.sum_nonneg fun b' _ => terms b b').mp zero b (Finset.mem_univ b)
  have entry := (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => terms b b').mp row b'
    (Finset.mem_univ b')
  exact (mul_eq_zero.mp entry).resolve_left occurs

/-- After the change, the replay may draw from any part of its law of the mass that the token of the
run has. -/
private theorem replayRows_of_lt {t : Fin 5} {a : BlockToken n} {h : List (BlockToken n)}
    (lt : t.val < h.length) : replayRows (blockKernel M) (blockRun n) t a h =
      rowEnvelope (blockKernel M h) (taken (blockKernel M) (blockRun n) h.length) := by
  rw [replayRows, dite_eq_right (by omega), ite_eq_right (by omega)]

/-- At least half of a set of `n` tokens contains a subset with exactly `(n + 1) / 2` of them. -/
private theorem exists_half {P : Fin n → Prop} [DecidablePred P]
    (half : 1 / 2 * (n : ℝ) ≤ #{i | P i}) :
    ∃ A : Finset (Fin n), #A = (n + 1) / 2 ∧ ∀ i ∈ A, P i := by
  have le : (n : ℝ) ≤ (2 * #{i | P i} : ℕ) := by push_cast; linarith
  have le' : n ≤ 2 * #{i | P i} := by exact_mod_cast le
  obtain ⟨A, hA, card⟩ := Finset.exists_subset_card_eq (show (n + 1) / 2 ≤ #{i | P i} by omega)
  exact ⟨A, card, fun i hi => (Finset.mem_filter.mp (hA hi)).2⟩

/-- **Every sampler.** If for some sampler with this kernel the chance is zero, then `M` vanishes on
some `(n + 1) / 2` rows and `(n + 1) / 2` columns. -/
theorem exists_zero_block (hf : IsSampler (blockKernel M) 5 μ f)
    (zero : pairBlame μ f (rescues (lastIs (bit true))) (blockRun n) 0 (bit true) 1 (bit true) =
      0) :
    ∃ A B : Finset (Fin n), #A = (n + 1) / 2 ∧ #B = (n + 1) / 2 ∧
      ∀ i ∈ A, ∀ j ∈ B, M i j = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨∅, ∅, rfl, rfl, by simp⟩
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hK := isRowStochastic_blockKernel (M := M)
  obtain ⟨-, t₁, t₂, t₃, t₄⟩ := taken_blockRun (n := n) (M := M)
  let p := posteriorKernel μ f (blockRun n) (replayed f (blockRun n) 0 (bit true))
  let q := posteriorKernel μ f (blockRun n) (replayed f (blockRun n) 1 (bit true))
  let J := posteriorPair μ f (blockRun n) (replayed f (blockRun n) 0 (bit true))
    (replayed f (blockRun n) 1 (bit true))
  have couple (h h' : List (BlockToken n)) (len : h.length = h'.length) :
      IsCoupling (p h) (q h') (J h h') :=
    isCoupling_posteriorPair μ f _ (measurableFibres_replayed hf.fibres _ _ _ _)
      (measurableFibres_replayed hf.fibres _ _ _ _) len
  have hp {h : List (BlockToken n)} (hh : h.length < 5) :
      p h ∈ replayRows (blockKernel M) (blockRun n) 0 (bit true) h :=
    posteriorKernel_mem_replayRows hK hf blockRun_pos 0 (bit true) hh
  have hq {h : List (BlockToken n)} (hh : h.length < 5) :
      q h ∈ replayRows (blockKernel M) (blockRun n) 1 (bit true) h :=
    posteriorKernel_mem_replayRows hK hf blockRun_pos 1 (bit true) hh
  have nonneg (h h' : List (BlockToken n)) (b b' : BlockToken n) : 0 ≤ J h h' b b' :=
    measureReal_nonneg
  have nonneg' (h h' : List (BlockToken n)) : 0 ≤ rescues (lastIs (bit true)) h h' :=
    mul_nonneg (sub_nonneg.mpr (lastIs_mem_Icc _ h).2) (lastIs_mem_Icc _ h').1
  -- the two rows that are parts of uniform laws
  have rows : p [bit true] ∈ rowEnvelope (pushMass row (uniformVec (Fin n))) (1 / 2) := by
    have mem := hp (h := [bit true]) (by simp)
    rw [replayRows_of_lt (by simp)] at mem
    rw [← t₁]
    exact mem
  have cols : q [bit false, bit true] ∈
      rowEnvelope (pushMass col (uniformVec (Fin n))) (1 / 2) := by
    have mem := hq (h := [bit false, bit true]) (by simp)
    rw [replayRows_of_lt (by simp)] at mem
    rw [← t₂]
    exact mem
  -- the first three later steps
  rw [pairBlame_eq_sum μ hf.fibres] at zero
  have p₀ : p [] = Pi.single (bit true) 1 := hp (h := []) (by simp)
  have q₀ : q [] = Pi.single (bit false) 1 := hq (h := []) (by simp)
  have q₁ : q [bit false] = Pi.single (bit true) 1 := hq (h := [bit false]) (by simp)
  have zero₁ := mean_eq_zero (h := []) (h' := []) nonneg nonneg' zero (b := bit true)
    (b' := bit false) (by
      have c := couple [] [] rfl
      rw [q₀] at c
      rw [apply_of_single_right c, p₀, Pi.single_eq_same]
      exact one_ne_zero)
  have zero₂ (i : Fin n) (hi : p [bit true] (row i) ≠ 0) :=
    mean_eq_zero nonneg nonneg' zero₁ (b := row i) (b' := bit true) (by
      have c := couple [bit true] [bit false] rfl
      rw [q₁] at c
      exact (apply_of_single_right c (row i)).trans_ne hi)
  have zero₃ (i j : Fin n) (hi : p [bit true] (row i) ≠ 0)
      (hj : q [bit false, bit true] (col j) ≠ 0) :=
    mean_eq_zero nonneg nonneg' (zero₂ i hi) (b := blank) (b' := col j) (by
      have c := couple [bit true, row i] [bit false, bit true] rfl
      have mem := hp (h := [bit true, row i]) (by simp)
      rw [replayRows_of_lt (by simp)] at mem
      rw [eq_single_of_mem mem] at c
      exact (apply_of_single_left c (col j)).trans_ne hj)
  -- the last two steps
  have exact_row {h : List (BlockToken n)} (hh : 3 ≤ h.length) (hh' : h.length < 5) :
      p h = blockKernel M h ∧ q h = blockKernel M h := by
    have full : taken (blockKernel M) (blockRun n) h.length = 1 := by
      obtain len | len : h.length = 3 ∨ h.length = 4 := by omega
      · rw [len, t₃]
      · rw [len, t₄]
    have mem := hp hh'
    have mem' := hq hh'
    rw [replayRows_of_lt (by simp; omega), full] at mem mem'
    exact ⟨eq_of_mem_one (hK h) mem, eq_of_mem_one (hK h) mem'⟩
  have vanish (i j : Fin n) (hi : p [bit true] (row i) ≠ 0)
      (hj : q [bit false, bit true] (col j) ≠ 0) : M i j = 0 := by
    have coupled (h h' : List (BlockToken n)) (hh : 3 ≤ h.length) (hh' : h.length < 5)
        (len : h.length = h'.length) :
        IsCoupling (blockKernel M h) (blockKernel M h') (J h h') := by
      have c := couple h h' len
      rwa [(exact_row hh hh').1, (exact_row (len ▸ hh) (len ▸ hh')).2] at c
    have low := card_div_sq_le_lastTwo (K := blockKernel M) (lastIs_mem_Icc (bit true))
      (Equiv.refl (Fin n)) (pick := col) (φ := blockMark M (row i) blank)
      (φ' := blockMark M (bit true) (col j)) (h := [bit true, row i, blank])
      (h' := [bit false, bit true, col j]) (J := J) rfl rfl
      (fun u => by rw [value_lastIs]; exact pushMass_bit_true _)
      (fun u => by rw [value_lastIs]; exact pushMass_bit_true _)
      (coupled _ _ (by simp) (by simp) rfl) fun b b' => coupled _ _ (by simp) (by simp) (by simp)
    have none := low.trans_eq (zero₃ i j hi hj)
    by_contra ne
    have pos : 0 < #{u | blockMark M (row i) blank u = false ∧
        blockMark M (bit true) (col j) u = true} :=
      Finset.card_pos.mpr ⟨j, by simp [blockMark, ne]⟩
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact absurd none (not_le.mpr (by positivity))
  obtain ⟨A, hA, inA⟩ := exists_half (le_card_support one_half_pos rows)
  obtain ⟨B, hB, inB⟩ := exists_half (le_card_support one_half_pos cols)
  exact ⟨A, B, hA, hB, fun i hi j hj => vanish i j (inA i hi) (inB j hj)⟩

end Sampler

/-! ### A sampler for every block of zeros -/

section Attained

/-- A sampler for the kernel, for two sets `E` and `F` of noises. A noise is a number `i < n` and
a coin. At step 1 the run gets the bit `0` if the noise lies in `E`, and the replay of the first
change draws the row `i`. At step 2 the run gets the bit `0` if the noise lies in `F`, and the
replay of the second change draws the column `i`. Then both replays draw the column `i`, and the
last token is the bit `1` if `i < u + φ`. -/
def blockSampler (M : Matrix (Fin n) (Fin n) R) (E F : Finset (Fin n × Bool)) :
    List (BlockToken n) → Fin n × Bool → BlockToken n
  | [], z => bit z.2
  | [bit false], z => bit (decide (z ∉ E))
  | [bit true], z => row z.1
  | [bit false, bit false], z => bit (decide (z ∉ F))
  | [bit false, bit true], z => col z.1
  | [bit false, bit false, _], _ => blank
  | [_, _, _], z => col z.1
  | [_, a, b, col u], z => bit (decide ((z.1 : ℕ) < u + (blockMark M a b u).toNat))
  | _, _ => blank

/-- A set with half of all noises gives a fair bit. -/
private theorem pushMass_not_mem {E : Finset (Fin n × Bool)} (pos : 0 < n) (half : #E = n) :
    pushMass (fun z => decide (z ∉ E)) (uniformVec (Fin n × Bool)) = fairCoin := by
  have card : Fintype.card (Fin n × Bool) = 2 * n := by simp [mul_comm]
  have hn : (n : ℝ) ≠ 0 := by positivity
  funext b
  rw [pushMass_uniformVec_apply, card, fairCoin_apply]
  cases b
  · have eq : ({z | decide (z ∉ E) = false} : Finset (Fin n × Bool)) = E := by ext z; simp
    rw [eq, half]
    push_cast
    field_simp
  · have eq : ({z | decide (z ∉ E) = true} : Finset (Fin n × Bool)) = Eᶜ := by ext z; simp
    rw [eq, Finset.card_compl, card, half, two_mul, Nat.add_sub_cancel]
    push_cast
    field_simp
    norm_num

variable {E F : Finset (Fin n × Bool)}

/-- On a tape that draws the run, the noise of step 1 lies in `E` and the noise of step 2 lies in
`F`. -/
private theorem mem_of_rollout_eq {w : Fin 5 → Fin n × Bool}
    (hw : rollout (blockSampler M E F) [] 5 w = blockRun n) :
    (w 0).2 = false ∧ w 1 ∈ E ∧ w 2 ∈ F := by
  rw [rollout_eq_iff] at hw
  have h₀ : bit (n := n) (w 0).2 = bit false := hw 0
  have h₁ : bit (n := n) (decide (w 1 ∉ E)) = bit false := hw 1
  have h₂ : bit (n := n) (decide (w 2 ∉ F)) = bit false := hw 2
  simp only [bit.injEq] at h₀ h₁ h₂
  exact ⟨h₀, by simpa using h₁, by simpa using h₂⟩

/-- The two replays on such a tape. -/
private theorem replays_eq {w : Fin 5 → Fin n × Bool} (coin : (w 0).2 = false) :
    rollout (changed (blockSampler M E F) (0 : Fin 5) (bit true)) [] 5 w =
        ![bit true, row (w 1).1, blank, col (w 3).1, bit (decide (((w 4).1 : ℕ) <
          (w 3).1 + (blockMark M (row (w 1).1) blank (w 3).1).toNat))] ∧
      rollout (changed (blockSampler M E F) (1 : Fin 5) (bit true)) [] 5 w =
        ![bit false, bit true, col (w 2).1, col (w 3).1, bit (decide (((w 4).1 : ℕ) <
          (w 3).1 + (blockMark M (bit true) (col (w 2).1) (w 3).1).toNat))] := by
  constructor
  · rw [rollout_eq_iff]
    intro i
    fin_cases i <;> rfl
  · rw [rollout_eq_iff]
    intro i
    fin_cases i
    · exact congrArg bit coin
    all_goals rfl

variable [MeasurableSpace (Fin n × Bool)] [MeasurableSingletonClass (Fin n × Bool)]
  [Nonempty (Fin n)]

private theorem blockSampler_calibrated (hE : #E = n) (hF : #F = n) (h : List (BlockToken n)) :
    IsCalibrated (toMeasure (uniformVec (Fin n × Bool)) isProbVec_uniformVec)
      (blockSampler M E F h) (blockKernel M h) := by
  have pos : 0 < n := (Classical.arbitrary (Fin n)).pos
  have number := pushMass_fst_uniformVec (α := Fin n) (β := Bool)
  unfold blockKernel
  split
  · exact isCalibrated_part (pushMass_snd_uniformVec (α := Fin n) (β := Bool)) bit
  · exact isCalibrated_part (pushMass_not_mem pos hE) bit
  · exact isCalibrated_part number row
  · exact isCalibrated_part (pushMass_not_mem pos hF) bit
  · exact isCalibrated_part number col
  · exact isCalibrated_const _ _
  · rename_i x a b ne
    have eq : blockSampler M E F [x, a, b] = fun z => col z.1 := by
      funext z
      rw [blockSampler]
      exact ne
    rw [eq]
    exact isCalibrated_part number col
  · rename_i x a b u
    have eq : blockSampler M E F [x, a, b, col u] =
        fun z => bit (decide ((z.1 : ℕ) < u + (blockMark M a b u).toNat)) := by
      funext z
      rw [blockSampler]
    have le : (u : ℕ) + (blockMark M a b u).toNat ≤ n := by
      have := (blockMark M a b u).toNat_le
      omega
    have law := pushMass_rank_lt (Equiv.refl (Fin n)) u.pos le
    rw [← number, pushMass_comp] at law
    have cal := isCalibrated_part law (bit (n := n))
    push_cast at cal
    rw [eq]
    exact cal
  · have eq : blockSampler M E F h = fun _ => blank := by
      funext z
      rw [blockSampler] <;> assumption
    rw [eq]
    exact isCalibrated_const _ _

private theorem isSampler_blockSampler (hE : #E = n) (hF : #F = n) :
    IsSampler (blockKernel M) 5
      (toMeasure (uniformVec (Fin n × Bool)) isProbVec_uniformVec) (blockSampler M E F) :=
  ⟨fun _ _ => (Set.toFinite _).measurableSet, fun h _ => blockSampler_calibrated hE hF h⟩

/-- If `M` vanishes wherever the row comes from a noise in `E` and the column from a noise in `F`,
then the chance is zero for the sampler. -/
private theorem pairBlame_blockSampler (hE : #E = n) (hF : #F = n)
    (zero : ∀ z ∈ E, ∀ z' ∈ F, M z.1 z'.1 = 0) :
    pairBlame (toMeasure (uniformVec (Fin n × Bool)) isProbVec_uniformVec) (blockSampler M E F)
      (rescues (lastIs (bit true))) (blockRun n) 0 (bit true) 1 (bit true) = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ProbabilityTheory.ae_cond_mem (measurableFibres_rollout _
    (isSampler_blockSampler (M := M) hE hF).fibres [] 5 (blockRun n))] with w hw
  obtain ⟨coin, h₁, h₂⟩ := mem_of_rollout_eq hw
  obtain ⟨first, second⟩ := replays_eq (M := M) (E := E) (F := F) coin
  have list (a b c d e : BlockToken n) : List.ofFn ![a, b, c, d, e] = [a, b, c, d] ++ [e] := by
    simp
  have mark (u : Fin n) : (blockMark M (bit true) (col (w 2).1) u).toNat ≤
      (blockMark M (row (w 1).1) blank u).toNat := by
    by_cases h : u = (w 2).1
    · simp [blockMark, h, zero _ h₁ _ h₂]
    · simp [blockMark, h]
  rw [first, second, list, list, rescues, lastIs_append, lastIs_append]
  simp only [bit.injEq, decide_eq_true_eq, Pi.zero_apply]
  by_cases h : ((w 4).1 : ℕ) < (w 3).1 + (blockMark M (bit true) (col (w 2).1) (w 3).1).toNat
  · rw [ite_eq_left (h.trans_le (Nat.add_le_add_left (mark _) _)), sub_self, zero_mul]
  · rw [ite_eq_right h, mul_zero]

end Attained

/-- **Four later steps encode a block of zeros.** Let `M` be a matrix with `n ≥ 1` rows and `n`
columns, and let the kernel `blockKernel M` be built from it. In the run the first three tokens are
the bit `0` and the last two are blank. The first change puts the bit `1` at step 0, and the second
change puts the bit `1` at step 1. A transcript succeeds if its last token is the bit `1`. Then for
some sampler with this kernel the chance that the first replay fails and the second succeeds, given
the run, is zero if and only if `M` vanishes on some `(n + 1) / 2` rows and some `(n + 1) / 2`
columns. The quotient is rounded down. -/
theorem exists_sampler_iff_zero_block (pos : 0 < n) (M : Matrix (Fin n) (Fin n) R) :
    (∃ (U : Type) (_ : MeasurableSpace U) (μ : Measure U)
        (f : List (BlockToken n) → U → BlockToken n),
      IsProbabilityMeasure μ ∧ IsSampler (blockKernel M) 5 μ f ∧
        pairBlame μ f (rescues (lastIs (bit true))) (blockRun n) 0 (bit true) 1 (bit true) = 0) ↔
      ∃ A B : Finset (Fin n), #A = (n + 1) / 2 ∧ #B = (n + 1) / 2 ∧
        ∀ i ∈ A, ∀ j ∈ B, M i j = 0 := by
  constructor
  · rintro ⟨U, _, μ, f, _, hf, zero⟩
    exact exists_zero_block hf zero
  · rintro ⟨A, B, hA, hB, zero⟩
    have half (A : Finset (Fin n)) (hA : #A = (n + 1) / 2) :
        ∃ E : Finset (Fin n × Bool), #E = n ∧ ∀ z ∈ E, z.1 ∈ A := by
      obtain ⟨E, sub, card⟩ := Finset.exists_subset_card_eq
        (show n ≤ #(A ×ˢ (Finset.univ : Finset Bool)) by
          rw [Finset.card_product, hA, Finset.card_univ, Fintype.card_bool]
          omega)
      exact ⟨E, card, fun z hz => (Finset.mem_product.mp (sub hz)).1⟩
    obtain ⟨E, hE, inA⟩ := half A hA
    obtain ⟨F, hF, inB⟩ := half B hB
    have _ : Nonempty (Fin n) := ⟨⟨0, pos⟩⟩
    let _ : MeasurableSpace (Fin n × Bool) := ⊤
    have _ : MeasurableSingletonClass (Fin n × Bool) := ⟨fun _ => trivial⟩
    exact ⟨Fin n × Bool, inferInstance, toMeasure (uniformVec (Fin n × Bool)) isProbVec_uniformVec,
      blockSampler M E F, inferInstance, isSampler_blockSampler hE hF,
      pairBlame_blockSampler hE hF fun z hz z' hz' => zero _ (inA z hz) _ (inB z' hz')⟩

/-- **An even number of rows and columns.** With the kernel, the run and the two changes of
`exists_sampler_iff_zero_block`, the chance that the first replay fails and the second succeeds,
given the run, is zero for some sampler if and only if `M` vanishes on some half of the rows and
some half of the columns. -/
theorem exists_sampler_iff_half_zero_block (pos : 0 < n) (even : Even n)
    (M : Matrix (Fin n) (Fin n) R) :
    (∃ (U : Type) (_ : MeasurableSpace U) (μ : Measure U)
        (f : List (BlockToken n) → U → BlockToken n),
      IsProbabilityMeasure μ ∧ IsSampler (blockKernel M) 5 μ f ∧
        pairBlame μ f (rescues (lastIs (bit true))) (blockRun n) 0 (bit true) 1 (bit true) = 0) ↔
      ∃ A B : Finset (Fin n), #A = n / 2 ∧ #B = n / 2 ∧ ∀ i ∈ A, ∀ j ∈ B, M i j = 0 := by
  have half : (n + 1) / 2 = n / 2 := by
    obtain ⟨m, rfl⟩ := even
    omega
  rw [exists_sampler_iff_zero_block pos M, half]

end Construction

end WhichStep.Replay
