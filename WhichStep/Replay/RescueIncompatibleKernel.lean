module

public import WhichStep.Replay.BlankSteps
public import WhichStep.Replay.OrderedChances
public import WhichStep.Replay.RescueIncompatibleStatement

/-! # The agent that makes a claim and is then checked

The agent `checkKernel` makes a claim, token by token, and two more steps check the claim against a
list of incompatible pairs. This file collects facts about its kernel and its outcome.

* Its rows are probability vectors (`isRowStochastic_checkKernel`).
* The chances of success are ordered from the last step of the check on
  (`orderedChances_checkKernel`).
* The check does not change the number of possible tokens of the claims
  (`card_possible_checkKernel`). It adds the denominator `N` to the probabilities
  (`fractions_checkKernel`), where `N` is the number of incompatible pairs.

The first part is about any question that is never negative. If its mean over a run and its replay
is zero, then for almost every noise of the next step the mean after this step is zero
(`ae_pairMean_eq_zero`). A token of positive probability occurs for some such noise
(`exists_mem_of_ae`). In this way a sampler with the rescue probability zero is followed step by
step.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open scoped Finset
open Basic.Decision (isProbVec_single)
open Basic.Probability (IsRowStochastic bernoulliVec eventMass_def isProbVec_bernoulliVec
  isProbVec_pushMass isProbVec_uniformVec pushMass pushMass_uniformVec_apply uniformVec)
open Basic.Sampling (IsCalibrated MeasurableFibres measureReal_mem_eq_eventMass)
open Basic.Sequence (TokenKernel)

universe u v

/-! ### A question whose mean is zero -/

section Zero

variable {V : Type u} {U : Type v} [MeasurableSpace U] {μ : Measure U} {f : List V → U → V}
  {c : List V → List V → ℝ}

/-- The mean of a question that is never negative is not negative. -/
theorem pairMean_nonneg (nonneg : ∀ w w', 0 ≤ c w w') (m : ℕ) (h h' : List V) :
    0 ≤ pairMean μ f c m h h' :=
  integral_nonneg fun _ => nonneg _ _

/-- If the mean of a question that is never negative is zero, then for almost every noise of the
next step the mean after this step is zero. -/
theorem ae_pairMean_eq_zero [Fintype V] [IsProbabilityMeasure μ]
    (fibres : ∀ h, MeasurableFibres (f h)) (nonneg : ∀ w w', 0 ≤ c w w') {m : ℕ} {h h' : List V}
    (zero : pairMean μ f c (m + 1) h h' = 0) :
    ∀ᵐ z ∂μ, pairMean μ f c m (h ++ [f h z]) (h' ++ [f h' z]) = 0 := by
  rw [pairMean_succ fibres, integral_eq_zero_iff_of_nonneg
    (fun z => pairMean_nonneg nonneg _ _ _) (integrable_pairMean fibres c m h h')] at zero
  exact zero

/-- If the mean after the next step is zero for every noise, then the mean is zero. -/
theorem pairMean_eq_zero_of_forall [Fintype V] [IsProbabilityMeasure μ]
    (fibres : ∀ h, MeasurableFibres (f h)) {m : ℕ} {h h' : List V}
    (zero : ∀ z, pairMean μ f c m (h ++ [f h z]) (h' ++ [f h' z]) = 0) :
    pairMean μ f c (m + 1) h h' = 0 := by
  rw [pairMean_succ fibres]
  simp only [zero, integral_zero]

/-- What holds for almost every noise holds for some noise in each event of positive
probability. -/
theorem exists_mem_of_ae {P : U → Prop} (hP : ∀ᵐ z ∂μ, P z) {s : Set U} (pos : μ.real s ≠ 0) :
    ∃ z ∈ s, P z := by
  refine Measure.exists_mem_of_measure_ne_zero_of_ae (fun h => pos ?_) (ae_restrict_of_ae hP)
  rw [measureReal_def, h, ENNReal.toReal_zero]

/-- A function of an answer has the law of this function of a draw. -/
theorem isCalibrated_comp [Fintype V] [IsFiniteMeasure μ] {W : Type*} [DecidableEq W] {σ : U → V}
    {p : V → ℝ} (fib : MeasurableFibres σ) (law : IsCalibrated μ σ p) (e : V → W) :
    IsCalibrated μ (fun z => e (σ z)) (pushMass e p) := by
  intro b
  have key := measureReal_mem_eq_eventMass μ fib {a | e a = b}
  rw [show (fun a => μ.real {z | σ z = a}) = p from funext law, eventMass_def] at key
  exact key

/-- Every value of a function of a uniform draw has positive probability. -/
theorem measureReal_draw_ne_zero {X : Type*} [Fintype X] [DecidableEq V] {σ : U → V} {e : X → V}
    (law : IsCalibrated μ σ (pushMass e (uniformVec X))) (x : X) : μ.real {z | σ z = e x} ≠ 0 := by
  rw [law (e x), pushMass_uniformVec_apply]
  have : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨x⟩
  have : 0 < #{a | e a = e x} := Finset.card_pos.mpr ⟨x, by simp⟩
  positivity

end Zero

/-! ### The number of possible tokens -/

section Possible

variable {X V : Type*} [Fintype V] [DecidableEq V]

/-- A function of a draw has at most as many possible values as the draw. -/
theorem card_possible_pushMass_le [Fintype X] (e : X → V) (p : X → ℝ) :
    #{a | pushMass e p a ≠ 0} ≤ #{x | p x ≠ 0} := by
  refine le_trans (Finset.card_le_card fun a ha => ?_)
    (Finset.card_image_le (s := {x | p x ≠ 0}) (f := e))
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Finset.mem_filter.mp ha).2
  rw [ne_eq, ite_eq_right_iff, Classical.not_imp] at hx
  exact Finset.mem_image.mpr ⟨x, by simpa using hx.2, hx.1⟩

/-- A function of a draw from `X` has at most `card X` possible values. -/
theorem card_possible_pushMass_le_card [Fintype X] (e : X → V) (p : X → ℝ) :
    #{a | pushMass e p a ≠ 0} ≤ Fintype.card X :=
  (card_possible_pushMass_le e p).trans (Finset.card_le_univ _)

/-- A certain token is the only possible token. -/
theorem card_possible_single_le (b : V) : #{a | (Pi.single b 1 : V → ℝ) a ≠ 0} ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha a' ha' => ?_
  have only {a : V} (h : a ∈ ({a | (Pi.single b 1 : V → ℝ) a ≠ 0} : Finset V)) : a = b := by
    by_contra ne
    exact (Finset.mem_filter.mp h).2 (Pi.single_eq_of_ne ne _)
  rw [only ha, only ha']

end Possible

/-! ### The kernel -/

section Kernel

variable {V : Type u} {N : ℕ}

/-- The claim can be read off the tokens `claim v`. -/
theorem map_content_claim [Inhabited V] (w : List V) :
    (w.map (CheckToken.claim (N := N))).map CheckToken.content = w := by
  rw [List.map_map]
  exact List.map_id w

variable [DecidableEq V]

/-- The outcome after the token at position `k` is `1` if this token is the verdict `true`. -/
theorem verdictAt_append {k : ℕ} {h : List (CheckToken V N)} (len : h.length = k)
    (b : CheckToken V N) : verdictAt k (h ++ [b]) = if b = .verdict true then 1 else 0 := by
  subst len
  simp [verdictAt]

/-- The outcome does not change after the token at position `k`. -/
theorem verdictAt_append_of_lt {k : ℕ} {h : List (CheckToken V N)} (len : k < h.length)
    (x : List (CheckToken V N)) : verdictAt k (h ++ x) = verdictAt k h := by
  rw [verdictAt, verdictAt, List.getElem?_append_left len]

/-- The outcome is `0` or `1`. -/
theorem verdictAt_eq_zero_or_one (k : ℕ) (h : List (CheckToken V N)) :
    verdictAt k h = 0 ∨ verdictAt k h = 1 := by
  unfold verdictAt
  split_ifs
  · exact .inr rfl
  · exact .inl rfl

/-- The outcome lies between `0` and `1`. -/
theorem verdictAt_mem_Icc (k : ℕ) (h : List (CheckToken V N)) :
    verdictAt k h ∈ Icc (0 : ℝ) 1 := by
  rcases verdictAt_eq_zero_or_one k h with eq | eq <;> simp [eq]

/-- The question whether the run fails and the replay succeeds is never negative. -/
theorem rescues_verdictAt_nonneg (k : ℕ) (w w' : List (CheckToken V N)) :
    0 ≤ rescues (verdictAt k) w w' :=
  mul_nonneg (sub_nonneg.mpr (verdictAt_mem_Icc k w).2) (verdictAt_mem_Icc k w').1

/-- The question about a listed pair is never negative. -/
theorem meetsPair_nonneg (pairs : Fin N → List V × List V) (w w' : List V) :
    0 ≤ meetsPair pairs w w' := by
  unfold meetsPair
  split_ifs <;> simp

/-- The question about a listed pair has the value zero for the other pairs. -/
theorem meetsPair_eq_zero_iff {pairs : Fin N → List V × List V} {w w' : List V} :
    meetsPair pairs w w' = 0 ↔ ∀ r, pairs r ≠ (w, w') := by
  unfold meetsPair
  split_ifs with h
  · simpa using h
  · simpa using h

omit [DecidableEq V] in
/-- A numbering of a finite set lists every pair once. -/
theorem numbered_injective {s : Finset (List V × List V)} (number : s ≃ Fin N) :
    Function.Injective fun r => (number.symm r).1 :=
  Subtype.val_injective.comp number.symm.injective

/-- For a numbered finite set the question asks whether the two histories form a pair of the
set. -/
theorem meetsPair_numbered_eq_zero_iff {s : Finset (List V × List V)} (number : s ≃ Fin N)
    {w w' : List V} : meetsPair (fun r => (number.symm r).1) w w' = 0 ↔ (w, w') ∉ s := by
  rw [meetsPair_eq_zero_iff]
  constructor
  · intro none mem
    exact none (number ⟨_, mem⟩) (by simp)
  · intro out r eq
    exact out (eq ▸ (number.symm r).2)

variable [Fintype V]

/-- With one token left, the chance of success is the chance of the verdict `true`. -/
theorem value_verdictAt (Q : TokenKernel (CheckToken V N)) {k : ℕ}
    {h : List (CheckToken V N)} (len : h.length = k) :
    value Q (verdictAt k) 1 h = Q h (.verdict true) := by
  simp [value_one_step, value_at_end, verdictAt_append len]

variable [Inhabited V] {K : TokenKernel V} {start : List V} {L : ℕ}
  {pairs : Fin N → List V × List V} {w w' : List V}

/-- Before the check the agent continues its claim with the kernel `K`. -/
theorem checkKernel_claim (len : w.length < L) :
    checkKernel K start L pairs (w.map .claim) = pushMass .claim (K w) := by
  have eq := map_content_claim (N := N) w
  simp only [checkKernel, List.length_map, len, ite_true, eq]

/-- The first step of the check draws a number. -/
theorem checkKernel_number (len : w.length = L) (pos : 0 < N) :
    checkKernel K start L pairs (w.map .claim) = pushMass .number (uniformVec (Fin N)) := by
  simp only [checkKernel, List.length_map, len, lt_irrefl, ite_false, pos, and_self, ite_true]

/-- The second step of the check gives the verdict. -/
theorem checkKernel_verdict (len : w.length = L) (r : Fin N) :
    checkKernel K start L pairs (w.map .claim ++ [.number r]) = pushMass .verdict
      (bernoulliVec ((r + (pairMark start pairs w r).toNat) / N)) := by
  have eq := map_content_claim (N := N) w
  have long : (w.map CheckToken.claim ++ [CheckToken.number r]).length = L + 1 := by simp [len]
  simp only [checkKernel, long, Nat.not_succ_lt_self, Nat.succ_ne_self, false_and, ite_false,
    List.getLast?_concat, List.dropLast_concat, eq]

/-- After every history the next token is a part of the claim, a number, a verdict with one of the
chances of the check, or the verdict `false`. -/
private theorem checkKernel_cases (h : List (CheckToken V N)) :
    checkKernel K start L pairs h = pushMass .claim (K (h.map CheckToken.content)) ∨
    (0 < N ∧ checkKernel K start L pairs h = pushMass .number (uniformVec (Fin N))) ∨
    (∃ r w, checkKernel K start L pairs h = pushMass .verdict
      (bernoulliVec ((r + (pairMark start pairs w r).toNat) / N))) ∨
    checkKernel K start L pairs h = Pi.single (.verdict false) 1 := by
  by_cases short : h.length < L
  · exact .inl (by simp only [checkKernel, short, ite_true])
  by_cases here : h.length = L ∧ 0 < N
  · exact .inr (.inl ⟨here.2, by simp only [checkKernel, here.1, here.2, lt_irrefl, and_self,
      ite_true, ite_false]⟩)
  by_cases last : ∃ r, h.getLast? = some (.number r)
  · obtain ⟨r, last⟩ := last
    exact .inr (.inr (.inl ⟨r, _, by simp only [checkKernel, short, here, ite_false, last]; rfl⟩))
  · have none (r : Fin N) : h.getLast? ≠ some (.number r) := fun eq => last ⟨r, eq⟩
    exact .inr (.inr (.inr (by simp only [checkKernel, short, here, ite_false])))

omit [DecidableEq V] [Fintype V] [Inhabited V] in
/-- A number with its mark is at most the number `N` of all pairs. -/
theorem add_mark_le (r : Fin N) (b : Bool) : (r : ℕ) + b.toNat ≤ N := by
  have := b.toNat_le
  omega

/-- After every history the kernel of the checked agent gives a probability vector. -/
theorem isRowStochastic_checkKernel (hK : IsRowStochastic K) :
    IsRowStochastic (checkKernel K start L pairs) := by
  intro h
  rcases checkKernel_cases (K := K) (start := start) (L := L) (pairs := pairs) h with
    eq | ⟨pos, eq⟩ | ⟨r, w, eq⟩ | eq <;> rw [eq]
  · exact isProbVec_pushMass _ (hK _)
  · have : Nonempty (Fin N) := ⟨⟨0, pos⟩⟩
    exact isProbVec_pushMass _ isProbVec_uniformVec
  · refine isProbVec_pushMass _ (isProbVec_bernoulliVec (by positivity) ?_)
    exact div_le_one_of_le₀ (by exact_mod_cast add_mark_le r _) (by positivity)
  · exact isProbVec_single _

/-- **The chances are ordered from the last step of the check on.** Before the last step of the
check the next chance of success is `0` or `1`, and later the outcome is known. -/
theorem orderedChances_checkKernel (hK : IsRowStochastic K) (T : ℕ) :
    OrderedChances (checkKernel K start L pairs) (verdictAt (L + 1)) T univ (L + 1) := by
  refine orderedChances_of_two_values (isRowStochastic_checkKernel hK) (fun _ => 0) (fun _ => 1)
    fun w _ long short b _ => ?_
  have known := value_add_of_reads (isRowStochastic_checkKernel (start := start) (L := L)
    (pairs := pairs) hK) (g := verdictAt (L + 1)) (g' := verdictAt (L + 1)) (m := 0)
    (h := w ++ [b]) (fun k x hk => verdictAt_append_of_lt (by simp at hk; omega) x)
    (T - w.length - 1)
  rw [Nat.zero_add, value_at_end] at known
  rw [known]
  exact verdictAt_eq_zero_or_one _ _

/-- **The check does not change the number of possible tokens of the claims.** -/
theorem card_possible_checkKernel {h : List (CheckToken V N)} (len : h.length < L) {t : ℕ}
    (few : #{v | K (h.map CheckToken.content) v ≠ 0} ≤ t) :
    #{a | checkKernel K start L pairs h a ≠ 0} ≤ t := by
  simp only [checkKernel, len, ite_true]
  exact (card_possible_pushMass_le _ _).trans few

omit [DecidableEq V] [Inhabited V] in
/-- The number of tokens of a checked agent. -/
theorem card_checkToken [DecidableEq V] :
    Fintype.card (CheckToken V N) = Fintype.card V + N + 2 := by
  refine (Fintype.card_congr (β := V ⊕ Fin N ⊕ Bool)
    { toFun := fun
        | .claim v => .inl v
        | .number r => .inr (.inl r)
        | .verdict b => .inr (.inr b)
      invFun := fun
        | .inl v => .claim v
        | .inr (.inl r) => .number r
        | .inr (.inr b) => .verdict b
      left_inv := by rintro (_ | _ | _) <;> rfl
      right_inv := by rintro (_ | _ | _) <;> rfl }).trans ?_
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  ring

end Kernel

/-! ### Fractions -/

section Fractions

variable {X V : Type*} [Fintype X] [DecidableEq V] {D : Finset ℕ}

/-- The probabilities of a function of a uniform draw from `X` are fractions with the denominator
`card X`. -/
theorem fractions_uniform (e : X → V) (mem : Fintype.card X ∈ D) (a : V) :
    ∃ d ∈ D, ∃ j ≤ d, pushMass e (uniformVec X) a = (j : ℝ) / d :=
  ⟨_, mem, _, Finset.card_le_univ _, pushMass_uniformVec_apply e a⟩

omit [Fintype X] in
/-- A certain token has the probabilities `0` and `1`. -/
theorem fractions_single {d : ℕ} (mem : d ∈ D) (pos : 0 < d) (b a : V) :
    ∃ d ∈ D, ∃ j ≤ d, (Pi.single b 1 : V → ℝ) a = (j : ℝ) / d := by
  have ne : (d : ℝ) ≠ 0 := by positivity
  by_cases eq : a = b
  · subst eq
    exact ⟨d, mem, d, le_rfl, by rw [Pi.single_eq_same, div_self ne]⟩
  · exact ⟨d, mem, 0, Nat.zero_le _, by rw [Pi.single_eq_of_ne eq, Nat.cast_zero, zero_div]⟩

/-- **The check adds the denominator `N` only.** If all probabilities for the claims are fractions
with denominators from a list, then so are all probabilities of the checked agent, once the number
`N` of incompatible pairs is in the list. -/
theorem fractions_checkKernel {V : Type u} [DecidableEq V] [Fintype V] [Inhabited V] {N : ℕ}
    {K : TokenKernel V} {start : List V} {L : ℕ} {pairs : Fin N → List V × List V}
    {d : ℕ} (mem : d ∈ D) (pos : 0 < d) (number : N ∈ D)
    (claims : ∀ w v, ∃ d ∈ D, ∃ j ≤ d, K w v = (j : ℝ) / d) (h : List (CheckToken V N))
    (a : CheckToken V N) : ∃ d ∈ D, ∃ j ≤ d, checkKernel K start L pairs h a = (j : ℝ) / d := by
  have zero : ∃ d ∈ D, ∃ j ≤ d, (0 : ℝ) = (j : ℝ) / d := ⟨d, mem, 0, Nat.zero_le _, by simp⟩
  rcases checkKernel_cases (K := K) (start := start) (L := L) (pairs := pairs) h with
    eq | ⟨-, eq⟩ | ⟨r, w, eq⟩ | eq <;> rw [eq]
  · rcases a with v | r | b
    · simpa [pushMass] using claims (h.map CheckToken.content) v
    · simpa [pushMass] using zero
    · simpa [pushMass] using zero
  · exact fractions_uniform _ (by simpa using number) a
  · have le := add_mark_le r (pairMark start pairs w r)
    have ne : (N : ℝ) ≠ 0 := by
      have := r.pos
      positivity
    rcases a with v | s | - | -
    · simpa [pushMass] using zero
    · simpa [pushMass] using zero
    · refine ⟨N, number, N - (r + (pairMark start pairs w r).toNat), Nat.sub_le _ _, ?_⟩
      rw [Nat.cast_sub le, Nat.cast_add, sub_div, div_self ne]
      simp [pushMass, bernoulliVec]
    · exact ⟨N, number, _, le, by simp [pushMass, bernoulliVec]⟩
  · exact fractions_single mem pos _ a

end Fractions

end WhichStep.Replay
