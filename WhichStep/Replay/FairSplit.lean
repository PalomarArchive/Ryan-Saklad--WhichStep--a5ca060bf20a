module

public import Mathlib.Data.Set.Finite.List
public import WhichStep.Basic.LinearAlgebra
public import WhichStep.Replay.BlameCases
public import WhichStep.Replay.OneNoise
public import WhichStep.Replay.WhichSplitStatement

/-! # The only fair split of an outcome among the steps of a run

`uniqueFairSplit` proves `UniqueFairSplit`: the change of the expected outcome at each step has the
five properties of a fair split, and it is the only credit rule that has them on kernels with
rational probabilities.

Uniqueness needs less than the five properties. Linear, null and pairing-free can be replaced by
three weaker ones.

* `CreditRule.Constants`: a constant outcome gives no credit to any step.
* `CreditRule.Additions`: the credit of a step does not change when an outcome is added that,
  under some sampler with the same kernel, does not depend on the noise of this step.
* `CreditRule.UnreadNoise`: no credit changes when every step gets further noise that the sampler
  does not read.

The theorems on uniqueness, in the order of what they assume about the rule:

* `credit_eq_of_equally_likely`: if all possible tokens are equally likely, then total, constants
  and additions are enough.
* `credit_eq_of_weaker`: with unread noise as a fifth property this covers every sampler. So the
  five weaker properties are together equivalent to the five of a fair split (`isFairSplit_iff`).
  None of them can be dropped (`Examples.weaker_properties_independent`).

*Proof of uniqueness.* The outcome of a run is its expected value plus the changes `D_r` of the
expected outcome at the steps `r`. Let all possible tokens be equally likely, and mark one
possible token of step `r` after every history. Some sampler draws the marked token for the same
value of the noise after every history. So the outcome that is `1` on the marked token and `0`
otherwise depends on the noise of step `r` only, and it can be added without a change of the
other credits. `D_r` is a sum of multiples of such outcomes, because its mean after every history
is zero. So the credit of step `t` sees only `D_t`, and totality gives it all of `D_t`. For
rational probabilities, tokens are first split into equally likely copies. A sampler can do this
if its noise can be split further.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open Basic.Decision (expectation expectation_add expectation_const_mul expectation_const_of_sum
  integral_comp_eq_sum_fibres)
open Basic.LinearAlgebra (exists_common_denominator_nat)
open Basic.Probability (IsProbVec IsRowStochastic isProbVec_dirac isProbVec_uniformVec pushMass
  pushMass_integral toMeasure toMeasure_real_setOf uniformVec)
open Basic.Sampling (cumulative_step inverseCDF inverseCDF_law inverseCDF_measurableFibres
  uniformRank)
open Basic.Sequence (TokenKernel before measurableFibres_rollout rollout rolloutList
  rolloutList_append rolloutList_ofFn rollout_apply rollout_eq_iff rollout_map_noise tapeLaw
  traceMass traceMass_prod traceMass_sum)
open Basic.Compatibility (tablePolytope_nonempty)
open Basic.Sensitivity.Luck (proposerChronologicalCredit sum_proposerChronologicalCredit)

/-! ### The expected outcome and its changes -/

section Values

variable {V : Type*} [Fintype V]

/-- The expected outcome is linear in the outcome. -/
theorem value_const_mul_add (K : TokenKernel V) (c : ℝ) (g g' : List V → ℝ) (n : ℕ)
    (h : List V) :
    value K (fun l => c * g l + g' l) n h = c * value K g n h + value K g' n h := by
  simp only [value, expectation_add, expectation_const_mul]

/-- The mean, over the next `k` tokens, of the expected outcome after them is the expected
outcome now. -/
private theorem value_take {K : TokenKernel V} (rows : IsRowStochastic K) (g : List V → ℝ)
    (n k : ℕ) (h : List V) :
    value K (fun l => value K g n (l.take (h.length + k))) (k + n) h = value K g (k + n) h := by
  induction k generalizing h with
  | zero =>
    rw [Nat.zero_add, Nat.add_zero]
    have same (y : Fin n → V) : value K g n ((h ++ List.ofFn y).take h.length) =
        value K g n h := by simp
    rw [value]
    simp only [same]
    exact expectation_const_of_sum (traceMass_sum rows.sum_eq_one h n) _
  | succ k ih =>
    rw [Nat.add_right_comm, value_one_step, value_one_step]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← ih (h ++ [b])]
    simp [Nat.add_assoc, Nat.add_comm 1 k]

omit [Fintype V] in
private theorem take_succ_ofFn {T : ℕ} (s : Fin T → V) (r : Fin T) :
    (List.ofFn s).take (r + 1) = before [] s r ++ [s r] := by
  rw [List.take_add_one]
  simp [before]

/-- The credit of step `t` is the expected outcome after its token minus the expected outcome
before it. -/
theorem credit_eq_value_sub (K : TokenKernel V) (g : List V → ℝ) {T : ℕ} (s : Fin T → V)
    (t : Fin T) :
    proposerChronologicalCredit K g s t =
      value K g (T - (t + 1)) (before [] s t ++ [s t]) - value K g (T - t) (before [] s t) := by
  rw [← take_succ_ofFn]
  rfl

end Values

/-! ### Samplers and the runs they produce -/

section Samplers

variable {V : Type*} {U : Type*} [MeasurableSpace U] {K : TokenKernel V} {T : ℕ} {μ : Measure U}
  {f : List V → U → V}

/-- A token of positive probability is the answer to some noise. -/
theorem exists_draw (sampler : IsSampler K T μ f) {h : List V} (short : h.length < T) {a : V}
    (pos : 0 < K h a) : ∃ z, f h z = a := by
  by_contra! none
  have empty : {z | f h z = a} = ∅ := by
    ext z
    simp [none z]
  have law := sampler.law h short a
  rw [empty, measureReal_empty] at law
  exact pos.ne law

/-- A sampler produces every run whose tokens all have positive probability. -/
theorem exists_rollout_eq (sampler : IsSampler K T μ f) {s : Fin T → V}
    (possible : ∀ r, 0 < K (before [] s r) (s r)) : ∃ u : Fin T → U, rollout f [] T u = s := by
  choose u hu using fun r => exists_draw sampler (h := before [] s r) (by simp [before])
    (possible r)
  exact ⟨u, (rollout_eq_iff f [] T u s).mpr hu⟩

/-- The mean outcome of a sampler that starts after `h` is the expected outcome after `h`. -/
theorem integral_rollout_eq_value [Fintype V] [IsProbabilityMeasure μ]
    (sampler : IsSampler K T μ f) (g : List V → ℝ) {n : ℕ} {h : List V}
    (fits : h.length + n ≤ T) :
    ∫ w, g (h ++ List.ofFn (rollout f h n w)) ∂tapeLaw μ n = value K g n h := by
  rw [integral_comp_eq_sum_fibres (measurableFibres_rollout f sampler.fibres h n)
    fun y => g (h ++ List.ofFn y)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have box := tapeLaw_real_rollouts μ (fun _ : Unit => f) (fun _ => h) n fun _ => y
  simp only [forall_const] at box
  rw [box, traceMass_prod]
  congr 1
  refine Finset.prod_congr rfl fun r _ => sampler.law _ ?_ _
  simp only [before, List.length_append, List.length_take, List.length_ofFn]
  omega

/-- Every run of positive probability of a kernel with rational probabilities belongs to a
case. -/
theorem exists_isCase {V : Type} [Fintype V] [DecidableEq V] {K : TokenKernel V}
    (rows : IsRowStochastic K)
    (rational : ∀ h : List V, h.length < T → ∀ a, ∃ q : ℚ, K h a = q) {s : Fin T → V}
    (possible : ∀ r, 0 < K (before [] s r) (s r)) :
    ∃ (U : Type) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V) (u : Fin T → U),
      IsCase K μ f u ∧ rollout f [] T u = s := by
  choose m hm using fun r : Fin T =>
    tablePolytope_nonempty (fun h : List.Vector V r => K h.1) fun h => rows h.1
  obtain ⟨U, _, μ, f, prob, sampler, -⟩ := exists_sampler_of_tables rows T m hm
  obtain ⟨u, hu⟩ := exists_rollout_eq sampler possible
  exact ⟨U, inferInstance, μ, f, u, ⟨prob, rows, rational, sampler, by rwa [hu]⟩, hu⟩

/-- A case stays a case when every step gets further noise that the sampler does not read. -/
theorem IsCase.unreadNoise {V : Type} [Fintype V] {K : TokenKernel V} {U U' : Type}
    [MeasurableSpace U] [MeasurableSpace U'] {μ : Measure U} {f : List V → U → V}
    {u : Fin T → U} (case : IsCase K μ f u) (ν : Measure U') [IsProbabilityMeasure ν]
    (u' : Fin T → U') :
    IsCase K (μ.prod ν) (fun h z => f h z.1) fun r => (u r, u' r) := by
  have _ := case.prob
  refine ⟨inferInstance, case.rows, case.rational, ⟨fun h a => ?_, fun h hh => ?_⟩, ?_⟩
  · exact measurable_fst (case.sampler.fibres h a)
  · exact (case.sampler.law h hh).comp_measurePreserving measurePreserving_fst
      (case.sampler.fibres h)
  · rw [rollout_map_noise f Prod.fst [] T]
    exact case.possible

end Samplers

/-! ### A step that the outcome ignores -/

section Ignored

private theorem ofFn_update {U : Type*} {T : ℕ} (w : Fin T → U) (t : Fin T) (z : U) :
    List.ofFn (Function.update w t z) = (List.ofFn w).set t z := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [List.getElem_set, Function.update_apply, Fin.ext_iff, eq_comm]

/-- An outcome that does not depend on the noise of step `t`, read on lists of noises. -/
private theorem ignores_list {V U : Type*} {T : ℕ} {f : List V → U → V} {g : List V → ℝ}
    {t : Fin T}
    (ignores : ∀ (w : Fin T → U) (z : U),
      g (List.ofFn (rollout f [] T (Function.update w t z))) = g (List.ofFn (rollout f [] T w)))
    {l l' : List U} (hl : l.length = t) (hl' : l'.length = T - (t + 1)) (z z' : U) :
    g (rolloutList f [] (l ++ z :: l')) = g (rolloutList f [] (l ++ z' :: l')) := by
  have len : (l ++ z' :: l').length = T := by
    have := t.isLt
    simp only [List.length_append, List.length_cons]
    omega
  have full : List.ofFn (fun i : Fin T => (l ++ z' :: l')[i]) = l ++ z' :: l' :=
    List.ext_getElem (by simp [len]) (by simp)
  have key := ignores (fun i : Fin T => (l ++ z' :: l')[i]) z
  rw [← rolloutList_ofFn, ← rolloutList_ofFn, ofFn_update, full, ← hl,
    List.set_append_right _ _ le_rfl] at key
  simpa using key

private theorem take_rolloutList {V U : Type*} (f : List V → U → V) (l : List U) (k : ℕ) :
    (rolloutList f [] l).take k = rolloutList f [] (l.take k) := by
  conv_lhs => rw [← List.take_append_drop k l, rolloutList_append]
  rcases le_total k l.length with hk | hk
  · rw [List.take_append_of_le_length (by simp [hk])]
    exact List.take_of_length_le (by simp)
  · rw [List.drop_eq_nil_of_le hk]
    simp [hk]

/-- **An ignored step.** If the outcome does not depend on the noise of step `t` under some
sampler, then the expected outcome does not change at step `t` in any run of positive
probability. -/
theorem credit_eq_zero_of_ignores {V U : Type*} [Fintype V] [MeasurableSpace U]
    {K : TokenKernel V} {T : ℕ} {μ : Measure U} [IsProbabilityMeasure μ] {f : List V → U → V}
    (rows : IsRowStochastic K) (sampler : IsSampler K T μ f) {s : Fin T → V}
    (possible : ∀ r, 0 < K (before [] s r) (s r)) {g : List V → ℝ} {t : Fin T}
    (ignores : ∀ (w : Fin T → U) (z : U),
      g (List.ofFn (rollout f [] T (Function.update w t z))) =
        g (List.ofFn (rollout f [] T w))) :
    proposerChronologicalCredit K g s t = 0 := by
  obtain ⟨u, rfl⟩ := exists_rollout_eq sampler possible
  set s := rollout f [] T u
  set h := before [] s t with hh
  have past : rolloutList f [] ((List.ofFn u).take t) = h := by
    rw [← take_rolloutList, rolloutList_ofFn]
    rfl
  have len : h.length = t := by simp [hh, before]
  -- Two tokens that can be drawn at step `t` lead to the same expected outcome.
  have same {b b' : V} (hb : 0 < K h b) (hb' : 0 < K h b') :
      value K g (T - (t + 1)) (h ++ [b]) = value K g (T - (t + 1)) (h ++ [b']) := by
    obtain ⟨z, hz⟩ := exists_draw sampler (by omega) hb
    obtain ⟨z', hz'⟩ := exists_draw sampler (by omega) hb'
    have fits (b : V) : (h ++ [b]).length + (T - (t + 1)) ≤ T := by
      simp only [List.length_append, List.length_singleton]
      omega
    rw [← integral_rollout_eq_value sampler g (fits b),
      ← integral_rollout_eq_value sampler g (fits b')]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    have key := ignores_list ignores (l := (List.ofFn u).take t) (l' := List.ofFn w)
      (by simp) (by simp) z z'
    simpa [rolloutList_append, past, hz, hz', rolloutList_ofFn] using key
  have left : T - (t : ℕ) = (T - (t + 1)) + 1 := by omega
  have mean : value K g (T - (t + 1)) (h ++ [s t]) =
      ∑ b, K h b * value K g (T - (t + 1)) (h ++ [s t]) := by
    rw [← Finset.sum_mul, rows.sum_eq_one, one_mul]
  rw [credit_eq_value_sub, ← hh, left, value_one_step, sub_eq_zero, mean]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases (rows.nonneg h b).eq_or_lt with zero | pos
  · simp [← zero]
  · rw [same (possible t) pos]

end Ignored

/-! ### Copies of tokens -/

section Copies

variable {V W : Type*} (π : W → V) {T : ℕ}

/-- A mean over the copies of the next token is the mean over the token. -/
theorem sum_copies [Fintype V] [DecidableEq V] [Fintype W] {q : V → ℝ} {p : W → ℝ}
    (split : ∀ a, ∑ b with π b = a, p b = q a) (F : V → ℝ) :
    ∑ b, p b * F (π b) = ∑ a, q a * F a := by
  rw [← pushMass_integral]
  exact Finset.sum_congr rfl fun a _ => by rw [pushMass, ← Finset.sum_filter, split a]

/-- The expected outcome after a history of copies is the one after the original history. -/
theorem value_copies [Fintype V] [DecidableEq V] [Fintype W] {K : TokenKernel V}
    {P : List V → W → ℝ}
    (split : ∀ h : List V, h.length < T → ∀ a, ∑ b with π b = a, P h b = K h a)
    (g : List V → ℝ) (n : ℕ) (h : List W) (fits : h.length + n ≤ T) :
    value (fun l => P (l.map π)) (fun l => g (l.map π)) n h = value K g n (h.map π) := by
  induction n generalizing h with
  | zero => rw [value_at_end, value_at_end]
  | succ n ih =>
    rw [value_one_step, value_one_step,
      ← sum_copies π (split (h.map π) (by rw [List.length_map]; omega))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ih (h ++ [b]) (by simp only [List.length_append, List.length_singleton]; omega)]
    simp

/-- The past of a run of copies, read as original tokens. -/
theorem before_copies (s : Fin T → W) (r : Fin T) :
    before [] (fun i => π (s i)) r = (before [] s r).map π := by
  simp [before, List.map_take, List.map_ofFn, Function.comp_def]

/-- The run of the copies, read as original tokens, is the original run. -/
theorem rollout_copies {U : Type*} {f : List V → U → V} {f' : List W → U → W}
    (lift : ∀ h : List W, h.length < T → ∀ z, π (f' h z) = f (h.map π) z) (u : Fin T → U) :
    rollout f [] T u = fun r => π (rollout f' [] T u r) := by
  rw [rollout_eq_iff]
  intro r
  rw [before_copies, ← lift _ (by simp [before]), ← rollout_apply f' [] T u r]

end Copies

/-! ### The five properties of the change of the expected outcome -/

private theorem advantage_copies (T : ℕ) : CreditRule.Copies (advantageCredit T) := by
  intro V W _ _ _ _ π K P U _ μ f f' u split lift _ _ g t
  have len : (before [] (rollout f' [] T u) t).length = t := by simp [before]
  simp only [advantageCredit, credit_eq_value_sub]
  rw [value_copies π split g _ _ (by simp only [List.length_append, List.length_singleton]; omega),
    value_copies π split g _ _ (by omega), rollout_copies π lift u,
    before_copies π (rollout f' [] T u) t, List.map_append]
  rfl

/-- The change of the expected outcome has the five properties of a fair split. -/
theorem isFairSplit_advantageCredit (T : ℕ) : IsFairSplit (advantageCredit T) where
  total := by
    intro V _ _ K U _ μ f u _ g
    have sum := sum_proposerChronologicalCredit K g (rollout f [] T u)
    rw [Finset.sum_range] at sum
    simpa [advantageCredit, value] using sum
  linear := by
    intro V _ _ K U _ μ f u _ c g g' t
    simp only [advantageCredit, credit_eq_value_sub, value_const_mul_add]
    ring
  null := by
    intro V _ _ K U _ μ f u case g t ignores
    have _ := case.prob
    exact credit_eq_zero_of_ignores case.rows case.sampler case.possible ignores
  pairingFree := by
    intro V _ _ K U U' _ _ μ μ' f f' u u' _ _ same g t
    simp only [advantageCredit, same]
  copies := advantage_copies T

/-! ### Three weaker properties -/

namespace CreditRule

variable {T : ℕ} (Φ : CreditRule T)

/-- **Constants.** A constant outcome gives no credit to any step. -/
def Constants : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {K : TokenKernel V} {U : Type} [MeasurableSpace U]
    {μ : Measure U} {f : List V → U → V} {u : Fin T → U}, IsCase K μ f u →
    ∀ (c : ℝ) (t : Fin T), Φ K μ f (fun _ => c) u t = 0

/-- **Additions.** The credit of step `t` does not change when an outcome `e` is added that, under
some sampler with the same kernel, does not depend on the noise of step `t`. -/
def Additions : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {K : TokenKernel V} {U U' : Type}
    [MeasurableSpace U] [MeasurableSpace U'] {μ : Measure U} {μ' : Measure U'}
    {f : List V → U → V} {f' : List V → U' → V} {u : Fin T → U}, IsCase K μ f u →
    IsProbabilityMeasure μ' → IsSampler K T μ' f' → ∀ (g e : List V → ℝ) (t : Fin T),
      (∀ (w : Fin T → U') (z : U'), e (List.ofFn (rollout f' [] T (Function.update w t z))) =
        e (List.ofFn (rollout f' [] T w))) →
      Φ K μ f (fun h => g h + e h) u t = Φ K μ f g u t

/-- **Unread noise.** No credit changes when every step gets further noise that the sampler does
not read. -/
def UnreadNoise : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {K : TokenKernel V} {U U' : Type}
    [MeasurableSpace U] [MeasurableSpace U'] {μ : Measure U} {f : List V → U → V}
    {u : Fin T → U}, IsCase K μ f u → ∀ (ν : Measure U') [IsProbabilityMeasure ν]
    (u' : Fin T → U') (g : List V → ℝ) (t : Fin T),
      Φ K (μ.prod ν) (fun h z => f h z.1) g (fun r => (u r, u' r)) t = Φ K μ f g u t

variable {Φ}

/-- The null property covers constant outcomes. -/
theorem Null.constants (null : Φ.Null) : Φ.Constants := by
  intro V _ _ K U _ μ f u case c t
  exact null case _ t fun _ _ => rfl

/-- Linear, null and pairing-free together allow additions. -/
theorem Linear.additions (linear : Φ.Linear) (null : Φ.Null) (pairingFree : Φ.PairingFree) :
    Φ.Additions := by
  intro V _ _ K U U' _ _ μ μ' f f' u case prob sampler g e t ignores
  obtain ⟨u', hu'⟩ := exists_rollout_eq sampler case.possible
  have case' : IsCase K μ' f' u' :=
    ⟨prob, case.rows, case.rational, sampler, by rw [hu']; exact case.possible⟩
  have sum : Φ K μ f (fun h => 1 * g h + e h) u t = 1 * Φ K μ f g u t + Φ K μ f e u t :=
    linear case 1 g e t
  have swap : Φ K μ f e u t = Φ K μ' f' e u' t := pairingFree case case' hu'.symm e t
  have zero : Φ K μ' f' e u' t = 0 := null case' e t ignores
  rw [swap, zero] at sum
  simpa using sum

/-- Pairing-free covers noise that the sampler does not read. -/
theorem PairingFree.unreadNoise (pairingFree : Φ.PairingFree) : Φ.UnreadNoise := by
  intro V _ _ K U U' _ _ μ f u case ν _ u' g t
  exact pairingFree (case.unreadNoise ν u') case (rollout_map_noise f Prod.fst [] T _) g t

end CreditRule

/-! ### Uniqueness when all possible tokens are equally likely -/

section EquallyLikely

/-- After every history of fewer than `T` tokens, every token has probability `0` or `1 / N`. -/
def EquallyLikely {V : Type*} (K : TokenKernel V) (T N : ℕ) : Prop :=
  ∀ h : List V, h.length < T → ∀ a, K h a = 0 ∨ K h a = 1 / N

variable {T N : ℕ} {V : Type} [Fintype V] {K : TokenKernel V}

private theorem EquallyLikely.pos (equal : EquallyLikely K T N) (rows : IsRowStochastic K)
    (hT : 0 < T) : 0 < N := by
  obtain ⟨a, ha⟩ := (rows []).exists_pos
  refine Nat.pos_of_ne_zero fun hN => ?_
  rcases equal [] hT a with zero | pos <;> simp_all

variable [DecidableEq V]

/-- **A sampler that marks one token after every history.** Let all possible tokens be equally
likely, and let `B` choose one of them after every history. Some sampler draws only possible
tokens, and it draws the token chosen by `B` for exactly one value of its noise. This value is the
same after every history. -/
private theorem exists_marking_sampler (rows : IsRowStochastic K) (hN : 0 < N)
    (equal : EquallyLikely K T N) {B : List V → V} (hB : ∀ h, 0 < K h (B h)) :
    ∃ (ν : Measure (Fin N)) (f : List V → Fin N → V) (i₀ : Fin N),
      IsProbabilityMeasure ν ∧ IsSampler K T ν f ∧
        ∀ h : List V, h.length < T → ∀ i, 0 < K h (f h i) ∧ (f h i = B h ↔ i = i₀) := by
  have _ : NeZero N := ⟨hN.ne'⟩
  let ν : Measure (Fin N) := toMeasure (uniformVec (Fin N)) isProbVec_uniformVec
  have one (h : List V) : ∃ φ : Fin N → V, h.length < T →
      (∀ a, ν.real {i | φ i = a} = K h a) ∧ ∀ i, 0 < K h (φ i) ∧ (φ i = B h ↔ i = 0) := by
    by_cases hh : h.length < T
    swap
    · exact ⟨fun _ => B h, fun hh' => absurd hh' hh⟩
    have mass (a : V) : K h a = if 0 < K h a then 1 / (N : ℝ) else 0 := by
      rcases equal h hh a with zero | pos
      · simp [zero]
      · rw [pos]
        simp [hN]
    have card : Fintype.card {a // 0 < K h a} = N := by
      have sum := rows.sum_eq_one h
      rw [Finset.sum_congr rfl fun a _ => mass a, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, mul_one_div, div_eq_one_iff_eq (by positivity)] at sum
      rw [Fintype.card_subtype]
      exact_mod_cast sum
    let list : Fin N ≃ {a // 0 < K h a} := (Fintype.equivFinOfCardEq card).symm
    let σ : Fin N ≃ {a // 0 < K h a} := (Equiv.swap 0 (list.symm ⟨B h, hB h⟩)).trans list
    have first : σ 0 = ⟨B h, hB h⟩ := by simp [σ]
    refine ⟨fun i => (σ i).1, fun _ => ⟨fun a => ?_, fun i => ⟨(σ i).2, ?_⟩⟩⟩
    · rw [toMeasure_real_setOf]
      by_cases ha : 0 < K h a
      · have only (i : Fin N) : (σ i).1 = a ↔ i = σ.symm ⟨a, ha⟩ := by
          rw [Equiv.eq_symm_apply, Subtype.ext_iff]
        rw [mass a]
        simp [only, ha]
      · have never (i : Fin N) : (σ i).1 ≠ a := fun eq => ha (eq ▸ (σ i).2)
        rw [mass a]
        simp [never, ha]
    · rw [← σ.injective.eq_iff, first, Subtype.ext_iff]
  choose f hf using one
  exact ⟨ν, f, 0, inferInstance, ⟨fun h a => MeasurableSet.of_discrete, fun h hh => (hf h hh).1⟩,
    fun h hh => (hf h hh).2⟩

/-- `c` if step `r` has the token that `B` chooses after the past of this step, and `0`
otherwise. -/
private def mark (r : ℕ) (B : List V → V) (c : ℝ) (l : List V) : ℝ :=
  if l.take (r + 1) = l.take r ++ [B (l.take r)] then c else 0

omit [Fintype V] in
private theorem mark_ofFn (r : Fin T) (B : List V → V) (c : ℝ) (s : Fin T → V) :
    mark r B c (List.ofFn s) = if s r = B (before [] s r) then c else 0 := by
  have past : (List.ofFn s).take r = before [] s r := rfl
  simp [mark, take_succ_ofFn, past]

/-- The change of the expected outcome at step `r`, as an outcome of its own. -/
private noncomputable def stepChange (K : TokenKernel V) (g : List V → ℝ) (T r : ℕ)
    (l : List V) : ℝ :=
  value K g (T - (r + 1)) (l.take (r + 1)) - value K g (T - r) (l.take r)

omit [DecidableEq V] in
private theorem value_stepChange (rows : IsRowStochastic K) (g : List V → ℝ) {T r : ℕ}
    (hr : r < T) : value K (stepChange K g T r) T [] = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, T = r + 1 + m := ⟨T - (r + 1), by omega⟩
  have early := value_take rows g (m + 1) r []
  have late := value_take rows g m (r + 1) []
  rw [show r + (m + 1) = r + 1 + m by omega] at early
  simp only [List.length_nil, Nat.zero_add] at early late
  have same : stepChange K g (r + 1 + m) r = fun l =>
      -1 * value K g (m + 1) (l.take r) + value K g m (l.take (r + 1)) := by
    funext l
    rw [stepChange, show r + 1 + m - (r + 1) = m by omega, show r + 1 + m - r = m + 1 by omega]
    ring
  rw [same, value_const_mul_add, early, late]
  ring

variable {Φ : CreditRule T} {U : Type} [MeasurableSpace U] {μ : Measure U} {f : List V → U → V}
  {u : Fin T → U}

/-- Adding the outcome `e` to any outcome does not change the credit of step `t`. -/
private def Removable (Φ : CreditRule T) (K : TokenKernel V) (μ : Measure U) (f : List V → U → V)
    (u : Fin T → U) (t : Fin T) (e : List V → ℝ) : Prop :=
  ∀ g : List V → ℝ, Φ K μ f (fun l => g l + e l) u t = Φ K μ f g u t

private theorem Removable.zero {t : Fin T} : Removable Φ K μ f u t fun _ => 0 := by
  intro g
  simp

private theorem Removable.add {t : Fin T} {e e' : List V → ℝ} (he : Removable Φ K μ f u t e)
    (he' : Removable Φ K μ f u t e') : Removable Φ K μ f u t fun l => e l + e' l := by
  intro g
  have both := he' fun l => g l + e l
  rw [he g] at both
  simpa only [add_assoc] using both

private theorem Removable.sum {ι : Type*} (s : Finset ι) {t : Fin T} {e : ι → List V → ℝ}
    (he : ∀ i ∈ s, Removable Φ K μ f u t (e i)) :
    Removable Φ K μ f u t fun l => ∑ i ∈ s, e i l := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Removable.zero
  | insert i s new ih =>
    have both := (he i (Finset.mem_insert_self i s)).add
      (ih fun j hj => he j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert new] using both

/-- An outcome that is zero on every run of positive probability can be added. -/
private theorem removable_of_zero (additions : Φ.Additions) (case : IsCase K μ f u)
    (equal : EquallyLikely K T N) {e : List V → ℝ}
    (zero : ∀ s : Fin T → V, (∀ r, 0 < K (before [] s r) (s r)) → e (List.ofFn s) = 0)
    (t : Fin T) : Removable Φ K μ f u t e := by
  choose B hB using fun h => (case.rows h).exists_pos
  obtain ⟨ν, f', i₀, prob, sampler, draws⟩ :=
    exists_marking_sampler case.rows (equal.pos case.rows t.pos) equal hB
  intro g
  refine additions case prob sampler g e t fun w z => ?_
  have all (w : Fin T → Fin N) : e (List.ofFn (rollout f' [] T w)) = 0 := by
    refine zero _ fun r => ?_
    rw [rollout_apply f' [] T w r]
    exact (draws _ (by simp [before]) _).1
  rw [all, all]

/-- An outcome that marks one token of step `r` after every history can be added without a change
of the credits of the other steps. -/
private theorem removable_mark (additions : Φ.Additions) (case : IsCase K μ f u)
    (equal : EquallyLikely K T N) {r t : Fin T} (other : r ≠ t) {B : List V → V}
    (hB : ∀ h, 0 < K h (B h)) (c : ℝ) : Removable Φ K μ f u t (mark r B c) := by
  obtain ⟨ν, f', i₀, prob, sampler, draws⟩ :=
    exists_marking_sampler case.rows (equal.pos case.rows t.pos) equal hB
  intro g
  refine additions case prob sampler g _ t fun w z => ?_
  have read (w : Fin T → Fin N) :
      mark r B c (List.ofFn (rollout f' [] T w)) = if w r = i₀ then c else 0 := by
    rw [mark_ofFn, rollout_apply f' [] T w r]
    simp only [(draws (before [] (rollout f' [] T w) r) (by simp [before]) (w r)).2]
  rw [read, read, Function.update_of_ne other]

/-- The change of the expected outcome at step `r` can be added without a change of the credits
of the other steps. It is a sum of outcomes that mark one token. -/
private theorem removable_stepChange (additions : Φ.Additions) (case : IsCase K μ f u)
    (equal : EquallyLikely K T N) (g : List V → ℝ) {r t : Fin T} (other : r ≠ t) :
    Removable Φ K μ f u t (stepChange K g T r) := by
  have hN := equal.pos case.rows t.pos
  choose B hB using fun h => (case.rows h).exists_pos
  -- The change when the token `a` is drawn after the past `p`.
  let D (p : List V) (a : V) : ℝ := value K g (T - (r + 1)) (p ++ [a]) - value K g (T - r) p
  -- For every past and token, compare two choices of marks that differ after this past only.
  let e (l : List V) : ℝ := ∑ x : Fin r → V, ∑ a, if 0 < K (List.ofFn x) a then
    mark r (Function.update B (List.ofFn x) a) (D (List.ofFn x) a) l +
      mark r B (-D (List.ofFn x) a) l else 0
  have marks : Removable Φ K μ f u t e := by
    refine Removable.sum _ fun x _ => Removable.sum _ fun a _ => ?_
    by_cases ha : 0 < K (List.ofFn x) a
    · simp only [ha, ite_true]
      refine (removable_mark additions case equal other (fun h => ?_) _).add
        (removable_mark additions case equal other hB _)
      by_cases hh : h = List.ofFn x
      · subst hh
        simpa using ha
      · simpa [Function.update_of_ne hh] using hB h
    · simp only [ha, ite_false]
      exact Removable.zero
  have same (s : Fin T → V) (possible : ∀ r, 0 < K (before [] s r) (s r)) :
      stepChange K g T r (List.ofFn s) = e (List.ofFn s) := by
    set p := before [] s r with hp
    have len : p.length = r := by simp [hp, before]
    have left : stepChange K g T r (List.ofFn s) = D p (s r) := by
      rw [stepChange, take_succ_ofFn]
      rfl
    -- The changes after the past `p` have mean zero.
    have mean : ∑ a, (if 0 < K p a then D p a else 0) = 0 := by
      have scaled (a : V) : (if 0 < K p a then D p a else 0) = N * (K p a * D p a) := by
        have hN' : (N : ℝ) ≠ 0 := by positivity
        rcases equal p (by omega) a with zero | pos
        · simp [zero]
        · rw [pos]
          have : (0 : ℝ) < 1 / N := by positivity
          simp only [this, ite_true]
          field_simp
      have next : T - (r : ℕ) = (T - (r + 1)) + 1 := by omega
      simp only [scaled, ← Finset.mul_sum, D, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        case.rows.sum_eq_one]
      rw [next, value_one_step]
      ring
    obtain ⟨x₀, hx₀⟩ : ∃ x : Fin r → V, List.ofFn x = p :=
      ⟨fun i => p[i], List.ext_getElem (by simp [len]) (by simp)⟩
    simp only [e, mark_ofFn, ← hp]
    rw [left, Finset.sum_eq_single x₀]
    · simp only [hx₀, Function.update_self]
      have cut (a : V) : (if 0 < K p a then
          (if s r = a then D p a else 0) + (if s r = B p then -D p a else 0) else 0) =
          (if s r = a then D p a else 0) +
            (if s r = B p then -1 else 0) * (if 0 < K p a then D p a else 0) := by
        by_cases ha : 0 < K p a
        · by_cases hb : s r = B p <;> simp [ha, hb]
        · have ne : s r ≠ a := fun eq => ha (eq ▸ possible r)
          simp [ha, ne]
      simp only [cut, Finset.sum_add_distrib, ← Finset.mul_sum, mean]
      simp
    · intro x _ ne
      have past : p ≠ List.ofFn x := fun eq => ne (List.ofFn_injective (hx₀.trans eq)).symm
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Function.update_of_ne past]
      split_ifs <;> simp
    · simp
  have rest : Removable Φ K μ f u t fun l => stepChange K g T r l - e l :=
    removable_of_zero additions case equal (fun s hs => by rw [same s hs, sub_self]) t
  simpa using marks.add rest

/-- **Equally likely tokens.** Let all possible tokens be equally likely. A rule that is total,
gives nothing for constants and allows additions gives every step the change of the expected
outcome. -/
theorem credit_eq_of_equally_likely (total : Φ.Total) (constants : Φ.Constants)
    (additions : Φ.Additions) (case : IsCase K μ f u) (equal : EquallyLikely K T N)
    (g : List V → ℝ) (t : Fin T) :
    Φ K μ f g u t = proposerChronologicalCredit K g (rollout f [] T u) t := by
  -- The credit of step `t` sees only the change at step `t`.
  have others : Removable Φ K μ f u t fun l => g l - stepChange K g T t l := by
    have const : Removable Φ K μ f u t fun _ => value K g T [] := fun g' =>
      additions case case.prob case.sampler g' _ t fun _ _ => rfl
    have steps : Removable Φ K μ f u t fun l => ∑ r ∈ Finset.univ.erase t, stepChange K g T r l :=
      Removable.sum _ fun r hr =>
        removable_stepChange additions case equal g (Finset.ne_of_mem_erase hr)
    have rest : Removable Φ K μ f u t fun l => g l - stepChange K g T t l -
        (value K g T [] + ∑ r ∈ Finset.univ.erase t, stepChange K g T r l) := by
      refine removable_of_zero additions case equal (fun s _ => ?_) t
      have sum := sum_proposerChronologicalCredit K g s
      rw [Finset.sum_range, ← Finset.add_sum_erase _ _ (Finset.mem_univ t)] at sum
      have mean : value K g T [] = expectation (traceMass K [] T) fun y => g (List.ofFn y) := by
        simp [value]
      have read (r : Fin T) : stepChange K g T r (List.ofFn s) =
          proposerChronologicalCredit K g s r := rfl
      simp only [read, mean]
      linarith
    simpa using (const.add steps).add rest
  have reduce : Φ K μ f g u t = Φ K μ f (stepChange K g T t) u t := by
    simpa using others (stepChange K g T t)
  -- This change gives nothing to the other steps, so step `t` gets all of it.
  have zero (r : Fin T) (hr : r ≠ t) : Φ K μ f (stepChange K g T t) u r = 0 := by
    have alone : Φ K μ f (fun l => 0 + stepChange K g T t l) u r = Φ K μ f (fun _ => 0) u r :=
      removable_stepChange additions case equal g hr.symm fun _ => 0
    have none : Φ K μ f (fun _ => 0) u r = 0 := constants case 0 r
    rw [none] at alone
    simpa using alone
  have sum : ∑ r, Φ K μ f (stepChange K g T t) u r = stepChange K g T t
      (List.ofFn (rollout f [] T u)) - value K (stepChange K g T t) T [] := total case _
  rw [Finset.sum_eq_single t (fun r _ hr => zero r hr) (by simp),
    value_stepChange case.rows g t.isLt, sub_zero] at sum
  rw [reduce, sum]
  rfl

end EquallyLikely

/-! ### Uniqueness for rational probabilities -/

section Rational

variable {T : ℕ} {V : Type} [Fintype V] {K : TokenKernel V}

/-- **Splitting into equally likely copies.** Let the probabilities after histories of fewer than
`T` tokens be rational. There are a number `n = M + 1` and, for every history and token, a law on
`n` copies of the token, such that every copy then has probability `0` or `1 / n`. The first copy
always has a positive share of its token. -/
private theorem exists_equal_copies (rows : IsRowStochastic K)
    (rational : ∀ h : List V, h.length < T → ∀ a, ∃ q : ℚ, K h a = q) :
    ∃ (M : ℕ) (ρ : List V → V → Fin (M + 1) → ℝ),
      (∀ h a, IsProbVec (ρ h a)) ∧ (∀ h a, 0 < ρ h a 0) ∧
        ∀ h : List V, h.length < T → ∀ a i,
          K h a * ρ h a i = 0 ∨ K h a * ρ h a i = 1 / ((M + 1 : ℕ) : ℝ) := by
  have _ : Fintype {l : List V | l.length < T} := (List.finite_length_lt V T).fintype
  choose q hq using fun i : {l : List V | l.length < T} × V => rational i.1.1 i.1.2 i.2
  obtain ⟨N, hN, count⟩ := exists_common_denominator_nat q fun i => by
    have nonneg := rows.nonneg i.1.1 i.2
    rw [hq i] at nonneg
    exact_mod_cast nonneg
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have one (h : List V) (a : V) : ∃ ρ : Fin (M + 1) → ℝ, IsProbVec ρ ∧ 0 < ρ 0 ∧
      (h.length < T → ∀ i, K h a * ρ i = 0 ∨ K h a * ρ i = 1 / ((M + 1 : ℕ) : ℝ)) := by
    by_cases both : h.length < T ∧ 0 < K h a
    · obtain ⟨hh, ha⟩ := both
      obtain ⟨n, hn⟩ := count (⟨h, hh⟩, a)
      have mass : K h a = n / ((M + 1 : ℕ) : ℝ) := by
        rw [hq (⟨h, hh⟩, a), hn]
        push_cast
        ring
      have total : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
      have pos : 0 < n := by
        by_contra zero
        rw [mass, Nat.eq_zero_of_not_pos zero] at ha
        simp at ha
      have le : n ≤ M + 1 := by
        have le_one := (rows h).le_one a
        rw [mass, div_le_one total] at le_one
        exact_mod_cast le_one
      have pos' : (0 : ℝ) < n := by exact_mod_cast pos
      refine ⟨fun i => if (i : ℕ) < n then 1 / (n : ℝ) else 0,
        ⟨fun i => by dsimp only; split_ifs <;> positivity, ?_⟩, by simp [pos], fun _ i => ?_⟩
      · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Fin.card_filter_val_lt,
          min_eq_right le]
        field_simp
      · by_cases hi : (i : ℕ) < n
        · right
          rw [mass]
          simp only [hi, ite_true]
          field_simp
        · left
          simp [hi]
    · refine ⟨fun i => if i = 0 then 1 else 0, isProbVec_dirac 0, by simp, fun hh i => .inl ?_⟩
      have zero : K h a = 0 := by
        by_contra ne
        exact both ⟨hh, lt_of_le_of_ne (rows.nonneg h a) (Ne.symm ne)⟩
      simp [zero]
  choose ρ prob first equal using one
  exact ⟨M, ρ, prob, first, fun h hh a => equal h a hh⟩

/-- If the first token is possible, then the inverse CDF draws only possible tokens. -/
private theorem inverseCDF_pos {M : ℕ} {p : Fin (M + 1) → ℝ} (first : 0 < p 0) (v : ℝ) :
    0 < p (inverseCDF p v) := by
  rw [inverseCDF]
  split_ifs with cell
  · have step := cumulative_step p cell.choose
    have inside := cell.choose_spec
    linarith [inside.1, inside.2]
  · exact first

variable [DecidableEq V] {Φ : CreditRule T} {U : Type} [MeasurableSpace U] {μ : Measure U}
  {f : List V → U → V} {u : Fin T → U}

/-- Uniqueness when the sampler can number its tokens. The noise that gives the token `a` after
`h` also gives a number `i`, and `ρ h a i` is the chance of this number given the token. The
numbered tokens are equally likely copies of the tokens. -/
private theorem credit_eq_of_numbering (total : Φ.Total) (constants : Φ.Constants)
    (additions : Φ.Additions) (copies : Φ.Copies) (case : IsCase K μ f u) {M : ℕ}
    {ρ : List V → V → Fin (M + 1) → ℝ} (prob : ∀ h a, IsProbVec (ρ h a))
    (equal : ∀ h : List V, h.length < T → ∀ a i,
      K h a * ρ h a i = 0 ∨ K h a * ρ h a i = 1 / ((M + 1 : ℕ) : ℝ))
    {num : List V → U → Fin (M + 1)}
    (meas : ∀ h a i, MeasurableSet {z | f h z = a ∧ num h z = i})
    (law : ∀ h : List V, h.length < T → ∀ a i,
      μ.real {z | f h z = a ∧ num h z = i} = K h a * ρ h a i)
    (pos : ∀ h z, 0 < ρ h (f h z) (num h z)) (g : List V → ℝ) (t : Fin T) :
    Φ K μ f g u t = proposerChronologicalCredit K g (rollout f [] T u) t := by
  let P (h : List V) (b : V × Fin (M + 1)) : ℝ := K h b.1 * ρ h b.1 b.2
  let f' (h : List (V × Fin (M + 1))) (z : U) : V × Fin (M + 1) :=
    (f (h.map Prod.fst) z, num (h.map Prod.fst) z)
  have split (h : List V) (_ : h.length < T) (a : V) :
      ∑ b : V × Fin (M + 1) with b.1 = a, P h b = K h a := by
    rw [Finset.sum_filter, Fintype.sum_prod_type,
      Finset.sum_eq_single a (fun a' _ ne => by simp [ne]) (by simp)]
    simp only [P, ite_true, ← Finset.mul_sum, (prob h a).sum_eq_one, mul_one]
  have lift : ∀ h : List (V × Fin (M + 1)), h.length < T → ∀ z,
      (f' h z).1 = f (h.map Prod.fst) z := fun _ _ _ => rfl
  have box (h : List (V × Fin (M + 1))) (b : V × Fin (M + 1)) :
      {z | f' h z = b} = {z | f (h.map Prod.fst) z = b.1 ∧ num (h.map Prod.fst) z = b.2} := by
    ext z
    simp [f', Prod.ext_iff]
  have case' : IsCase (fun h : List (V × Fin (M + 1)) => P (h.map Prod.fst)) μ f' u := by
    refine ⟨case.prob, fun h => ⟨fun b => ?_, ?_⟩, fun h hh b => ?_, ⟨fun h b => ?_,
      fun h hh b => ?_⟩, fun r => ?_⟩
    · exact mul_nonneg (case.rows.nonneg _ _) ((prob _ _).nonneg _)
    · rw [Fintype.sum_prod_type]
      simp only [P, ← Finset.mul_sum, (prob _ _).sum_eq_one, mul_one, case.rows.sum_eq_one]
    · rcases equal (h.map Prod.fst) (by simpa using hh) b.1 b.2 with zero | one
      · exact ⟨0, by simpa [P] using zero⟩
      · exact ⟨1 / ((M + 1 : ℕ) : ℚ), by simpa [P] using one⟩
    · rw [box]
      exact meas _ _ _
    · rw [box]
      exact law _ (by simpa using hh) _ _
    · have past := before_copies Prod.fst (rollout f' [] T u) r
      rw [← rollout_copies Prod.fst lift u] at past
      rw [rollout_apply f' [] T u r]
      simp only [← past, f', P]
      exact mul_pos (rollout_apply f [] T u r ▸ case.possible r) (pos _ _)
  have original : Φ (fun h => P (h.map Prod.fst)) μ f' (fun h => g (h.map Prod.fst)) u t =
      Φ K μ f g u t := copies Prod.fst split lift case case' g t
  have same := advantage_copies T Prod.fst split lift case case' g t
  simp only [advantageCredit] at same
  rw [← original, ← same]
  exact credit_eq_of_equally_likely total constants additions case' (N := M + 1)
    (fun h hh b => equal (h.map Prod.fst) (by simpa using hh) b.1 b.2) _ t

/-- **Spare noise.** Let a rule be total, give nothing for constants, allow additions, and not
change with copies. Let the probabilities be rational, and let every step have a uniform number
that the sampler does not read. Then the rule gives every step the change of the expected
outcome. -/
theorem credit_eq_of_spare_noise (total : Φ.Total) (constants : Φ.Constants)
    (additions : Φ.Additions) (copies : Φ.Copies) (case : IsCase K μ f u) (v : Fin T → ℝ)
    (g : List V → ℝ) (t : Fin T) :
    Φ K (μ.prod uniformRank) (fun h z => f h z.1) g (fun r => (u r, v r)) t =
      proposerChronologicalCredit K g (rollout f [] T u) t := by
  have _ := case.prob
  obtain ⟨M, ρ, prob, first, equal⟩ := exists_equal_copies case.rows case.rational
  have run : rollout (fun h (z : U × ℝ) => f h z.1) [] T (fun r => (u r, v r)) =
      rollout f [] T u := rollout_map_noise f Prod.fst [] T _
  -- The spare number chooses the copy.
  have box (h : List V) (a : V) (i : Fin (M + 1)) :
      {z : U × ℝ | f h z.1 = a ∧ inverseCDF (ρ h (f h z.1)) z.2 = i} =
        {x | f h x = a} ×ˢ {y | inverseCDF (ρ h a) y = i} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_prod]
    exact and_congr_right fun ha => by rw [ha]
  rw [← run]
  refine credit_eq_of_numbering total constants additions copies (case.unreadNoise uniformRank v)
    prob equal (num := fun h z => inverseCDF (ρ h (f h z.1)) z.2) (fun h a i => ?_)
    (fun h hh a i => ?_) (fun h z => inverseCDF_pos (first _ _) _) g t
  · rw [box]
    exact (case.sampler.fibres h a).prod (inverseCDF_measurableFibres _ (prob h a).nonneg i)
  · rw [box, measureReal_prod_prod, inverseCDF_law _ (prob h a), case.sampler.law h hh a]

/-- **Uniqueness from weaker properties.** Let a rule be total, give nothing for constants, allow
additions, and not change with unread noise or with copies. On every kernel with rational
probabilities it gives every step the change of the expected outcome. -/
theorem credit_eq_of_weaker (total : Φ.Total) (constants : Φ.Constants)
    (additions : Φ.Additions) (unread : Φ.UnreadNoise) (copies : Φ.Copies)
    (case : IsCase K μ f u) (g : List V → ℝ) (t : Fin T) :
    Φ K μ f g u t = proposerChronologicalCredit K g (rollout f [] T u) t := by
  have spare : Φ K (μ.prod uniformRank) (fun h z => f h z.1) g (fun r => (u r, 0)) t =
      Φ K μ f g u t := unread case uniformRank (fun _ => 0) g t
  rw [← spare]
  exact credit_eq_of_spare_noise total constants additions copies case (fun _ => 0) g t

end Rational

/-- **The weaker properties are enough.** A credit rule is a fair split exactly when it is total,
gives nothing for constants, allows additions, and does not change with unread noise or with
copies. -/
theorem isFairSplit_iff {T : ℕ} {Φ : CreditRule T} :
    IsFairSplit Φ ↔ Φ.Total ∧ Φ.Constants ∧ Φ.Additions ∧ Φ.UnreadNoise ∧ Φ.Copies := by
  refine ⟨fun fair => ⟨fair.total, CreditRule.Null.constants fair.null,
    CreditRule.Linear.additions fair.linear fair.null fair.pairingFree,
    CreditRule.PairingFree.unreadNoise fair.pairingFree, fair.copies⟩,
    fun ⟨total, constants, additions, unread, copies⟩ => ?_⟩
  have fair := isFairSplit_advantageCredit T
  refine ⟨total, ?_, ?_, ?_, copies⟩
  · intro V _ _ K U _ μ f u case c g g' t
    simp only [credit_eq_of_weaker total constants additions unread copies case]
    exact fair.linear case c g g' t
  · intro V _ _ K U _ μ f u case g t ignores
    exact (credit_eq_of_weaker total constants additions unread copies case g t).trans
      (fair.null case g t ignores)
  · intro V _ _ K U U' _ _ μ μ' f f' u u' case case' same g t
    exact (credit_eq_of_weaker total constants additions unread copies case g t).trans
      ((fair.pairingFree case case' same g t).trans
        (credit_eq_of_weaker total constants additions unread copies case' g t).symm)

/-- **Which split.** The change of the expected outcome has the five properties of a fair split,
and every fair split agrees with it on every kernel with rational probabilities. -/
theorem uniqueFairSplit : UniqueFairSplit := by
  refine fun T => ⟨isFairSplit_advantageCredit T, fun Φ fair V _ _ K U _ μ f u case g t => ?_⟩
  obtain ⟨total, constants, additions, unread, copies⟩ := isFairSplit_iff.mp fair
  exact credit_eq_of_weaker total constants additions unread copies case g t

end WhichStep.Replay
