module

public import WhichStep.Replay.ReplayKernel
public import WhichStep.Replay.RevivalStatement

/-! # Many changes of one run need one noise shown to many histories

The agent has the tokens `0, …, j - 1` and draws one of them. After the token `i` it draws a fair
bit `x i`. The run is `(0, 0)`, and a change of its first token to `i ≠ 0` saves it if `x i = 1`.
Under the first sampler the vector `(x 0, …, x (j - 1))` is uniform among the vectors with an odd
sum, and under the second among those with an even sum. If one of the histories is not asked, a flip
of its bit carries one law to the other, so fewer than `j` answers look the same under both. The run
shows that `x 0 = 0`. So the number of changes that save it is odd under the first sampler and even
under the second (`manyChanges`).
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory ProbabilityTheory
open Basic.Probability (IsRowStochastic isProbVec_uniformVec toMeasure toMeasure_real_setOf
  uniformVec uniformVec_apply)
open Basic.Sequence (TokenKernel before rollout rollout_eq_iff tapeLaw)

universe u v

/-- If the run has positive probability, the noises given the run have a probability law. -/
theorem isProbabilityMeasure_cond_run {V : Type u} {K : TokenKernel V} {T : ℕ} {s : Fin T → V}
    {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ] {f : List V → U → V}
    (hf : IsSampler K T μ f) (pos : ∀ r, 0 < K (before [] s r) (s r)) :
    IsProbabilityMeasure (ProbabilityTheory.cond (tapeLaw μ T) {u | rollout f [] T u = s}) := by
  have _ (r : Fin T) := isProbabilityMeasure_noiseGiven hf pos r
  rw [cond_tapeLaw_eq_pi μ hf.fibres s]
  infer_instance

/-! ### The uniform law under a flip -/

section Flip

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

private theorem real_comp_equiv (e : Ω ≃ Ω) (P : Ω → Prop) :
    (toMeasure (uniformVec Ω) isProbVec_uniformVec).real {z | P (e z)} =
      (toMeasure (uniformVec Ω) isProbVec_uniformVec).real {z | P z} := by
  classical
  rw [toMeasure_real_setOf, toMeasure_real_setOf]
  simp only [uniformVec_apply]
  exact e.sum_comp fun z => if P z then 1 / (Fintype.card Ω : ℝ) else 0

private theorem real_eq_half (e : Ω ≃ Ω) (P : Ω → Prop) (flip : ∀ z, P (e z) ↔ ¬ P z) :
    (toMeasure (uniformVec Ω) isProbVec_uniformVec).real {z | P z} = 1 / 2 := by
  have same := real_comp_equiv e P
  have total := probReal_compl_eq_one_sub (μ := toMeasure (uniformVec Ω) isProbVec_uniformVec)
    (s := {z | P z}) (Set.toFinite _).measurableSet
  simp only [flip] at same
  change (toMeasure (uniformVec Ω) isProbVec_uniformVec).real {z | ¬ P z} = _ at total
  linarith

end Flip

/-! ### The two samplers -/

section Samplers

variable {n : ℕ}

/-- The noise: a token, and one bit for every token other than `0`. -/
private abbrev Coins (n : ℕ) := Fin (n + 2) × (Fin (n + 1) → Bool)

/-- Whether the number of ones is odd. -/
private def oddOnes (x : Fin (n + 1) → Bool) : Bool := decide (Odd (∑ i, (x i).toNat))

/-- The flip of the bit of `i`. -/
private def flipBit (i : Fin (n + 1)) : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool) where
  toFun x := Function.update x i (!x i)
  invFun x := Function.update x i (!x i)
  left_inv x := by simp
  right_inv x := by simp

private theorem flipBit_same (i : Fin (n + 1)) (x : Fin (n + 1) → Bool) :
    flipBit i x i = !x i := by
  simp [flipBit]

private theorem flipBit_of_ne {i k : Fin (n + 1)} (hk : k ≠ i) (x : Fin (n + 1) → Bool) :
    flipBit i x k = x k := by
  simp [flipBit, hk]

private theorem decide_odd_add_one (m : ℕ) : decide (Odd (1 + m)) = !decide (Odd (0 + m)) := by
  rw [add_comm, zero_add]
  by_cases h : Odd m
  · simp only [h, Nat.odd_add_one, not_true, decide_true, decide_false, Bool.not_true]
  · simp only [h, Nat.odd_add_one, not_false_eq_true, decide_true, decide_false, Bool.not_false]

private theorem oddOnes_flipBit (i : Fin (n + 1)) (x : Fin (n + 1) → Bool) :
    oddOnes (flipBit i x) = !oddOnes x := by
  have before := Finset.add_sum_erase Finset.univ (fun k => (x k).toNat) (Finset.mem_univ i)
  have after := Finset.add_sum_erase Finset.univ (fun k => (flipBit i x k).toNat)
    (Finset.mem_univ i)
  rw [Finset.sum_congr rfl fun k hk => by rw [flipBit_of_ne (Finset.ne_of_mem_erase hk)],
    flipBit_same] at after
  unfold oddOnes
  rw [← before, ← after]
  cases x i
  · exact decide_odd_add_one _
  · exact ((congrArg not (decide_odd_add_one _)).trans (Bool.not_not _)).symm

/-- The bits as tokens. -/
private def bitToken (b : Bool) : Fin (n + 2) := if b then 1 else 0

private theorem bitToken_eq_iff (b : Bool) (y : Fin (n + 2)) :
    bitToken b = y ↔ (y = 1 ∧ b = true) ∨ (y = 0 ∧ b = false) := by
  cases b <;> simp [bitToken, eq_comm]

/-- The bit after the token `i`: the bit of `i` if `i ≠ 0`. After `0` it is the bit that makes the
number of ones odd for `c = true` and even for `c = false`. -/
private def bitAfter (c : Bool) (x : Fin (n + 1) → Bool) (i : Fin (n + 2)) : Bool :=
  Fin.cases (xor c (oddOnes x)) x i

/-- The answer rule: first the token, then its bit. -/
private def reply (c : Bool) : List (Fin (n + 2)) → Coins n → Fin (n + 2)
  | [], z => z.1
  | [i], z => bitToken (bitAfter c z.2 i)
  | _ :: _ :: _, _ => 0

/-- The kernel: a uniform token, then a fair bit. -/
private noncomputable def coinKernel (n : ℕ) : TokenKernel (Fin (n + 2)) := fun h b =>
  if h = [] then 1 / (n + 2) else if b = 0 ∨ b = 1 then 1 / 2 else 0

/-- Success: the first token is not `0` and the second is `1`. -/
private noncomputable def saved : List (Fin (n + 2)) → ℝ
  | [a, b] => if a ≠ 0 ∧ b = 1 then 1 else 0
  | _ => 0

private theorem isRowStochastic_coinKernel : IsRowStochastic (coinKernel n) := by
  refine fun h => ⟨fun b => ?_, ?_⟩
  · unfold coinKernel
    split_ifs <;> positivity
  · by_cases hh : h = []
    · have : (n : ℝ) + 2 ≠ 0 := by positivity
      simp [coinKernel, hh, this]
    · simp only [coinKernel, hh, ite_false, Fin.sum_univ_succ]
      norm_num [Fin.ext_iff]

private noncomputable abbrev coinLaw (n : ℕ) : Measure (Coins n) :=
  toMeasure (uniformVec (Coins n)) isProbVec_uniformVec

/-- After every token the next bit is fair. -/
private theorem real_bitAfter (c : Bool) (i : Fin (n + 2)) (b : Bool) :
    (coinLaw n).real {z | bitAfter c z.2 i = b} = 1 / 2 := by
  refine Fin.cases ?_ (fun i => ?_) i
  · refine real_eq_half ((Equiv.refl _).prodCongr (flipBit 0)) _ fun z => ?_
    change xor c (oddOnes (flipBit 0 z.2)) = b ↔ ¬ xor c (oddOnes z.2) = b
    rw [oddOnes_flipBit]
    cases c <;> cases oddOnes z.2 <;> cases b <;> simp
  · refine real_eq_half ((Equiv.refl _).prodCongr (flipBit i)) _ fun z => ?_
    change flipBit i z.2 i = b ↔ ¬ z.2 i = b
    rw [flipBit_same]
    cases z.2 i <;> cases b <;> simp

private theorem real_first (b : Fin (n + 2)) :
    (coinLaw n).real {z | z.1 = b} = 1 / (n + 2) := by
  have ne : ((Fintype.card (Fin (n + 1) → Bool) : ℕ) : ℝ) ≠ 0 := by positivity
  rw [toMeasure_real_setOf]
  refine (Fintype.sum_prod_type' fun x (_ : Fin (n + 1) → Bool) =>
    if x = b then 1 / (Fintype.card (Coins n) : ℝ) else 0).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, smul_ite, smul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  push_cast at ne ⊢
  field_simp

private theorem isSampler_reply (c : Bool) : IsSampler (coinKernel n) 2 (coinLaw n) (reply c) := by
  refine ⟨fun h b => (Set.toFinite _).measurableSet, fun h hh y => ?_⟩
  match h, hh with
  | [], _ => simpa [coinKernel, reply] using real_first y
  | [i], _ =>
    simp only [reply, bitToken_eq_iff, coinKernel]
    by_cases h1 : y = 1
    · subst h1
      simpa using real_bitAfter c i true
    · by_cases h0 : y = 0
      · subst h0
        simpa using real_bitAfter c i false
      · simp [h0, h1]
  | _ :: _ :: _, hh => simp at hh

/-- If fewer than `n + 2` histories are asked, a permutation of the noises that keeps their law
carries the answers of one sampler to the answers of the other. -/
private theorem exists_exchange (H : Finset (List (Fin (n + 2)))) (few : H.card < n + 2) :
    ∃ e : Coins n ≃ Coins n, ∀ h ∈ H, ∀ z, reply true h (e z) = reply false h z := by
  by_cases h0 : [0] ∈ H
  · obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), [i.succ] ∉ H := by
      by_contra all
      push Not at all
      have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := H) (fun i : Fin (n + 2) => [i])
        (fun i _ => Fin.cases h0 all i) fun i _ k _ hik => by simpa using hik
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    refine ⟨(Equiv.refl _).prodCongr (flipBit i), fun h hh z => ?_⟩
    match h, hh with
    | [], _ => rfl
    | [k], hk =>
      refine congrArg bitToken ?_
      revert hk
      refine Fin.cases (fun _ => ?_) (fun k hk => ?_) k
      · change xor true (oddOnes (flipBit i z.2)) = xor false (oddOnes z.2)
        rw [oddOnes_flipBit]
        cases oddOnes z.2 <;> rfl
      · change flipBit i z.2 k = z.2 k
        exact flipBit_of_ne (by rintro rfl; exact hi hk) _
    | _ :: _ :: _, _ => rfl
  · refine ⟨Equiv.refl _, fun h hh z => ?_⟩
    match h, hh with
    | [], _ => rfl
    | [k], hk =>
      refine congrArg bitToken ?_
      revert hk
      exact Fin.cases (fun hk => absurd hk h0) (fun k _ => rfl) k
    | _ :: _ :: _, _ => rfl

/-! ### Given the run -/

private theorem rollout_reply_eq_iff (c : Bool) (u : Fin 2 → Coins n) :
    rollout (reply c) [] 2 u = (fun _ => 0) ↔ (u 0).1 = 0 ∧ xor c (oddOnes (u 1).2) = false := by
  rw [rollout_eq_iff, Fin.forall_fin_two]
  refine and_congr Iff.rfl ?_
  change bitToken (xor c (oddOnes (u 1).2)) = 0 ↔ _
  simp [bitToken_eq_iff]

/-- The number of changes that save the run is the number of ones. -/
private theorem ncard_saved (c : Bool) (u : Fin 2 → Coins n) :
    {a : Fin (n + 2) | a ≠ 0 ∧
      saved (List.ofFn (rollout (changed (reply c) 0 a) [] 2 u)) = 1}.ncard =
        ∑ i, ((u 1).2 i).toNat := by
  have eq : {a : Fin (n + 2) | a ≠ 0 ∧
      saved (List.ofFn (rollout (changed (reply c) 0 a) [] 2 u)) = 1} =
        Fin.succ '' (↑(Finset.univ.filter fun i => (u 1).2 i = true) : Set (Fin (n + 1))) := by
    ext a
    have path : List.ofFn (rollout (changed (reply c) 0 a) [] 2 u) =
        [a, bitToken (bitAfter c (u 1).2 a)] := by
      simp [rollout, changed, reply, List.ofFn_succ, Fin.tail]
    rw [Set.mem_ofPred_eq, path]
    refine Fin.cases ?_ (fun i => ?_) a
    · simp
    · simp [saved, bitToken_eq_iff, bitAfter]
  rw [eq, Set.ncard_image_of_injective _ (Fin.succ_injective _), Set.ncard_coe_finset,
    Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => by cases (u 1).2 i <;> rfl

end Samplers

/-- **Many changes need many histories.** -/
theorem manyChanges : ManyChanges := by
  intro j hj
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 2 := ⟨j - 2, by omega⟩
  have pos (r : Fin 2) : 0 < coinKernel n (before [] (fun _ => 0) r) 0 := by
    unfold coinKernel
    split_ifs <;> first | positivity | simp_all
  have run (c : Bool) :
      MeasurableSet {u : Fin 2 → Coins n | rollout (reply c) [] 2 u = fun _ => 0} :=
    (Set.toFinite _).measurableSet
  refine ⟨coinKernel n, saved, fun _ => 0, Coins n, inferInstance, coinLaw n, reply true,
    reply false, isRowStochastic_coinKernel, pos, fun h => ?_, ?_, inferInstance,
    isSampler_reply true, isSampler_reply false, fun H few y => ?_, ?_, ?_⟩
  · unfold saved
    split
    · split_ifs <;> simp
    · simp
  · simp [saved, List.ofFn_succ]
  · obtain ⟨e, he⟩ := exists_exchange H few
    rw [← real_comp_equiv e]
    congr 1
    ext z
    exact forall₂_congr fun h hh => by rw [he h hh]
  · have _ := isProbabilityMeasure_cond_run (isSampler_reply (n := n) true) pos
    rw [measureReal_def, (mem_ae_iff_prob_eq_one (Set.toFinite _).measurableSet).mp,
      ENNReal.toReal_one]
    filter_upwards [ae_cond_mem (run true)] with u hu
    have := ((rollout_reply_eq_iff true u).mp hu).2
    rw [ncard_saved]
    simpa [oddOnes] using this
  · have _ := isProbabilityMeasure_cond_run (isSampler_reply (n := n) false) pos
    rw [measureReal_def, measure_eq_zero_iff_ae_notMem.mpr, ENNReal.toReal_zero]
    filter_upwards [ae_cond_mem (run false)] with u hu
    have := ((rollout_reply_eq_iff false u).mp hu).2
    rw [ncard_saved]
    simpa [oddOnes] using this

end WhichStep.Replay
