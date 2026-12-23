module

public import WhichStep.Replay.RescueIncompatible

/-! # Two tokens at the second step after the change: perfect matchings

The agent `matchingKernel` is built from a list of `n` triples from three sets with `q` elements
each. After the step of the change the run and the replay make claims.

| step | the run, after the bit `0` | the replay, after the bit `1` |
|---|---|---|
| 1 | an element `x` of the first set | an element `y` of the second or third set |
| 2 | a fair bit `c` | a blank token |
| 3 | a number `i` below `n` | a number `j` below `n` |

For `c = 0` the claims are compatible if `i = j`. For `c = 1` they are compatible if triple number
`i - j`, taken modulo `n`, contains `x` and `y`. Two more steps check the claims (`checkKernel`).

*From a sampler to a matching.* Suppose that a sampler never produces incompatible claims. Take a
noise for step 3 that works for all pairs of claims which can occur. It gives every `x` two numbers,
one for each bit `c`, and it gives every `y` a number `j`. If `x` and `y` occur together, then the
number for `x` and `c = 0` is `j`. So the triple with the number `k x`, the difference of the two
numbers for `x`, contains `x` and `y`. Every `y` occurs with some `x`. So the `q` triples `k x`
contain all elements of the second and of the third set, and they form a perfect matching
(`hasPerfectMatching_of_pairMean_eq_zero`).

*From a matching to a sampler.* At step 1 the noise draws a triple of the matching and one of its
last two elements. The run gets the first element of the triple and the replay gets the drawn one.
At step 3 the replay gets a uniform number, and the run gets the same number, to which it adds the
number of its triple if `c = 1` (`pairMean_matchingAnswers`).
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open scoped Finset
open Basic.Decision (isProbVec_single)
open Basic.Probability (IsRowStochastic isProbVec_pushMass isProbVec_uniformVec pushMass
  pushMass_fst_uniformVec pushMass_part pushMass_snd_uniformVec pushMass_uniformVec_equiv toMeasure
  uniformVec)
open Basic.Sampling (IsCalibrated MeasurableFibres)
open MatchingToken

universe v

variable {q n N : ℕ} {τ : Fin n → Fin q × Fin q × Fin q}

/-! ### Perfect matchings -/

/-- A perfect matching gives every element `x` of the first set a triple `k x` that contains it.
These triples contain all elements of the second set and all elements of the third set. -/
theorem hasPerfectMatching_iff : HasPerfectMatching τ ↔ ∃ k : Fin q → Fin n,
    (∀ x, (τ (k x)).1 = x) ∧ Function.Surjective (fun x => (τ (k x)).2.1) ∧
      Function.Surjective fun x => (τ (k x)).2.2 := by
  constructor
  · rintro ⟨S, one, two, three⟩
    choose k hk using fun x => (one x).exists
    have back {i : Fin n} (hi : i ∈ S) : k (τ i).1 = i := (one _).unique (hk _) ⟨hi, rfl⟩
    refine ⟨k, fun x => (hk x).2, fun y => ?_, fun z => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := (two y).exists
      exact ⟨(τ i).1, by simp only [back hi]⟩
    · obtain ⟨i, hi, rfl⟩ := (three z).exists
      exact ⟨(τ i).1, by simp only [back hi]⟩
  · rintro ⟨k, one, two, three⟩
    have inj₂ := Finite.injective_iff_surjective.mpr two
    have inj₃ := Finite.injective_iff_surjective.mpr three
    have mem (x : Fin q) : k x ∈ Finset.univ.image k :=
      Finset.mem_image_of_mem k (Finset.mem_univ x)
    refine ⟨Finset.univ.image k, fun x => ⟨k x, ⟨mem x, one x⟩, ?_⟩, fun y => ?_, fun z => ?_⟩
    · rintro i ⟨hi, rfl⟩
      obtain ⟨x', -, rfl⟩ := Finset.mem_image.mp hi
      rw [one]
    · obtain ⟨x, rfl⟩ := two y
      refine ⟨k x, ⟨mem x, rfl⟩, ?_⟩
      rintro i ⟨hi, eq⟩
      obtain ⟨x', -, rfl⟩ := Finset.mem_image.mp hi
      rw [inj₂ eq]
    · obtain ⟨x, rfl⟩ := three z
      refine ⟨k x, ⟨mem x, rfl⟩, ?_⟩
      rintro i ⟨hi, eq⟩
      obtain ⟨x', -, rfl⟩ := Finset.mem_image.mp hi
      rw [inj₃ eq]

/-! ### The claims -/

/-- The claims can be read off the two histories. -/
private theorem claims_injective : Function.Injective
    fun p : (Fin q × Bool × Fin n) × (Fin q ⊕ Fin q) × Fin n =>
      (matchingRun p.1, matchingReplay p.2) := by
  rintro ⟨⟨x, c, i⟩, y, j⟩ ⟨⟨x', c', i'⟩, y', j'⟩ eq
  simpa [and_assoc] using eq

/-- Two histories with claims form an incompatible pair if and only if the claims do not fit. -/
theorem mem_matchingClash {a : Fin q × Bool × Fin n} {b : (Fin q ⊕ Fin q) × Fin n} :
    (matchingRun a, matchingReplay b) ∈ matchingClash τ ↔ matchingFits τ a b = false := by
  rw [matchingClash]
  exact (claims_injective.mem_finset_image (a := (a, b))).trans (by simp)

/-- After every history the kernel of the claims gives a probability vector. -/
theorem isRowStochastic_matchingClaims (hq : 0 < q) (hn : 0 < n) :
    IsRowStochastic (matchingClaims q n) := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  intro h
  unfold matchingClaims
  split
  · exact isProbVec_pushMass _ isProbVec_uniformVec
  · exact isProbVec_pushMass _ isProbVec_uniformVec
  · exact isProbVec_pushMass _ isProbVec_uniformVec
  · exact isProbVec_pushMass _ isProbVec_uniformVec
  · exact isProbVec_pushMass _ isProbVec_uniformVec
  · exact isProbVec_single _

/-- After two tokens the next token of a claim is a bit or the blank token. -/
theorem card_possible_matchingClaims {w : List (MatchingToken q n)} (len : w.length = 2) :
    #{a | matchingClaims q n w a ≠ 0} ≤ 2 := by
  unfold matchingClaims
  split
  · simp at len
  · simp at len
  · simp at len
  · exact card_possible_pushMass_le_card _ _
  · simp at len
  · exact (card_possible_single_le _).trans one_le_two

/-- The probabilities of the claims are fractions with the denominators `2`, `q`, `2 q` and `n`. -/
theorem fractions_matchingClaims {D : Finset ℕ} (two : 2 ∈ D) (hq : q ∈ D) (hq' : 2 * q ∈ D)
    (hn : n ∈ D) (w : List (MatchingToken q n)) (v : MatchingToken q n) :
    ∃ d ∈ D, ∃ j ≤ d, matchingClaims q n w v = (j : ℝ) / d := by
  unfold matchingClaims
  split
  · exact fractions_uniform _ (by simpa using two) _
  · exact fractions_uniform _ (by simpa using hq) _
  · exact fractions_uniform _ (by simpa [← two_mul] using hq') _
  · exact fractions_uniform _ (by simpa using two) _
  · exact fractions_uniform _ (by simpa using hn) _
  · exact fractions_single two two_pos _ _

/-! ### From a sampler to a matching -/

section Sampler

variable {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
  {f : List (MatchingToken q n) → U → MatchingToken q n}

/-- **From a sampler to a matching.** If a sampler for the claims never produces an incompatible
pair, then the list contains a perfect matching. -/
theorem hasPerfectMatching_of_pairMean_eq_zero (number : matchingClash τ ≃ Fin N)
    (hf : IsSampler (matchingClaims q n) 4 μ f)
    (zero : pairMean μ f (meetsPair fun r => (number.symm r).1) 3 [bit false] [bit true] = 0) :
    HasPerfectMatching τ := by
  have nonneg := meetsPair_nonneg fun r => (number.symm r).1
  -- the pairs of an `x` and a `y` that may occur together
  let Good (x : Fin q) (y : Fin q ⊕ Fin q) : Prop :=
    pairMean μ f (meetsPair fun r => (number.symm r).1) 2
      [bit false, first x] [bit true, other y] = 0
  have step₁ : ∀ᵐ z ∂μ, pairMean μ f (meetsPair fun r => (number.symm r).1) 2
      [bit false, f [bit false] z] [bit true, f [bit true] z] = 0 :=
    ae_pairMean_eq_zero hf.fibres nonneg zero
  have step₂ {x : Fin q} {y : Fin q ⊕ Fin q} (good : Good x y) (c : Bool) :
      pairMean μ f (meetsPair fun r => (number.symm r).1) 1 [bit false, first x, bit c]
        [bit true, other y, blank] = 0 := by
    have certain := ae_eq_of_single (hf.fibres _) (hf.law [bit true, other y] (by simp))
    obtain ⟨z, hz, eq, hz'⟩ := exists_mem_of_ae
      ((ae_pairMean_eq_zero hf.fibres nonneg good).and certain)
      (measureReal_draw_ne_zero (hf.law [bit false, first x] (by simp)) c)
    rw [show f [bit false, first x] z = bit c from hz, hz'] at eq
    exact eq
  have step₃ : ∀ᵐ z ∂μ, ∀ x y c, Good x y → meetsPair (fun r => (number.symm r).1)
      [bit false, first x, bit c, f [bit false, first x, bit c] z]
      [bit true, other y, blank, f [bit true, other y, blank] z] = 0 := by
    refine ae_all_iff.mpr fun x => ae_all_iff.mpr fun y => ae_all_iff.mpr fun c => ?_
    by_cases good : Good x y
    · filter_upwards [ae_pairMean_eq_zero hf.fibres nonneg (step₂ good c)] with z hz _
      rw [pairMean_zero] at hz
      exact hz
    · exact .of_forall fun _ h => absurd h good
  -- one noise for step 3
  have run : ∀ᵐ z ∂μ, ∀ x c, ∃ i, f [bit false, first x, bit c] z = index i :=
    ae_all_iff.mpr fun x => ae_all_iff.mpr fun c => ae_exists_draw (hf.law _ (by simp))
  have replay : ∀ᵐ z ∂μ, ∀ y, ∃ j, f [bit true, other y, blank] z = index j :=
    ae_all_iff.mpr fun y => ae_exists_draw (hf.law _ (by simp))
  obtain ⟨z, fit, run, replay⟩ := (step₃.and (run.and replay)).exists
  choose i hi using run
  choose j hj using replay
  have fits {x : Fin q} {y : Fin q ⊕ Fin q} (good : Good x y) (c : Bool) :
      matchingFits τ (x, c, i x c) (y, j y) = true := by
    have never := fit x y c good
    rw [hi, hj, meetsPair_numbered_eq_zero_iff] at never
    exact Bool.eq_true_of_not_eq_false fun eq => never (mem_matchingClash.mpr eq)
  have triple {x : Fin q} {y : Fin q ⊕ Fin q} (good : Good x y) :
      (τ (i x true - i x false)).1 = x ∧
        (y = .inl (τ (i x true - i x false)).2.1 ∨ y = .inr (τ (i x true - i x false)).2.2) := by
    have same : i x false = j y := by simpa [matchingFits] using fits good false
    have contains := fits good true
    rw [← same] at contains
    rcases y with y | y
    · obtain ⟨h₁, h₂⟩ : (τ (i x true - i x false)).1 = x ∧
        (τ (i x true - i x false)).2.1 = y := by simpa [matchingFits] using contains
      exact ⟨h₁, .inl (congrArg _ h₂.symm)⟩
    · obtain ⟨h₁, h₂⟩ : (τ (i x true - i x false)).1 = x ∧
        (τ (i x true - i x false)).2.2 = y := by simpa [matchingFits] using contains
      exact ⟨h₁, .inr (congrArg _ h₂.symm)⟩
  -- every element occurs
  have occurs (x : Fin q) : ∃ y, Good x y := by
    obtain ⟨z, hz, eq, y, hy⟩ := exists_mem_of_ae
      (step₁.and (ae_exists_draw (hf.law [bit true] (by simp))))
      (measureReal_draw_ne_zero (hf.law [bit false] (by simp)) x)
    rw [show f [bit false] z = first x from hz, hy] at eq
    exact ⟨y, eq⟩
  have occurs' (y : Fin q ⊕ Fin q) : ∃ x, Good x y := by
    obtain ⟨z, hz, eq, x, hx⟩ := exists_mem_of_ae
      (step₁.and (ae_exists_draw (hf.law [bit false] (by simp))))
      (measureReal_draw_ne_zero (hf.law [bit true] (by simp)) y)
    rw [show f [bit true] z = other y from hz, hx] at eq
    exact ⟨x, eq⟩
  refine hasPerfectMatching_iff.mpr ⟨fun x => i x true - i x false, fun x => ?_, fun y => ?_,
    fun y => ?_⟩
  · obtain ⟨y, good⟩ := occurs x
    exact (triple good).1
  · obtain ⟨x, good⟩ := occurs' (.inl y)
    exact ⟨x, by simpa [eq_comm] using (triple good).2⟩
  · obtain ⟨x, good⟩ := occurs' (.inr y)
    exact ⟨x, by simpa [eq_comm] using (triple good).2⟩

end Sampler

/-! ### From a matching to a sampler -/

section Attained

/-- The noise of one step: an element of the first set, two bits and a number below `n`. -/
abbrev MatchingNoise (q n : ℕ) : Type := (Fin q × Bool) × Bool × Fin n

variable [NeZero n]

/-- The number that is added to the number in the noise of step 3. It is the number `k x` of the
triple for `x` if the run has drawn `x` and the bit `1`, and otherwise `0`. -/
def matchingShift (k : Fin q → Fin n) : MatchingToken q n → MatchingToken q n → Fin n
  | first x, bit true => k x
  | _, _ => 0

/-- One of the last two elements of the triple for `x`: the second for the bit `0` and the third
for the bit `1`. -/
def matchedElement (τ : Fin n → Fin q × Fin q × Fin q) (k : Fin q → Fin n) (d : Fin q × Bool) :
    Fin q ⊕ Fin q :=
  if d.2 then .inr (τ (k d.1)).2.2 else .inl (τ (k d.1)).2.1

/-- A sampler for the claims, for a choice `k` of one triple for every element of the first
set. -/
def matchingAnswers (τ : Fin n → Fin q × Fin q × Fin q) (k : Fin q → Fin n) :
    List (MatchingToken q n) → MatchingNoise q n → MatchingToken q n
  | [], z => bit z.2.1
  | [bit false], z => first z.1.1
  | [bit true], z => other (matchedElement τ k z.1)
  | [bit false, first _], z => bit z.2.1
  | [_, a, b], z => index (z.2.2 + matchingShift k a b)
  | _, _ => blank

omit [NeZero n] in
/-- If the chosen triples contain all elements of the last two sets, then a uniform choice of one of
these elements in a uniform triple is a uniform element. -/
private theorem pushMass_matchedElement {k : Fin q → Fin n}
    (two : Function.Surjective fun x => (τ (k x)).2.1)
    (three : Function.Surjective fun x => (τ (k x)).2.2) :
    pushMass (matchedElement τ k) (uniformVec (Fin q × Bool)) = uniformVec (Fin q ⊕ Fin q) := by
  have onto : Function.Surjective (matchedElement τ k) := by
    rintro (y | y)
    · obtain ⟨x, hx⟩ := two y
      exact ⟨(x, false), congrArg _ hx⟩
    · obtain ⟨x, hx⟩ := three y
      exact ⟨(x, true), congrArg _ hx⟩
  exact pushMass_uniformVec_equiv (Equiv.ofBijective _
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨onto, by simp [mul_two]⟩))

variable [Nonempty (Fin q)] [MeasurableSpace (MatchingNoise q n)]
  [MeasurableSingletonClass (MatchingNoise q n)]

/-- After every history the answer has the law of the kernel. -/
theorem matchingAnswers_calibrated {k : Fin q → Fin n}
    (two : Function.Surjective fun x => (τ (k x)).2.1)
    (three : Function.Surjective fun x => (τ (k x)).2.2) (h : List (MatchingToken q n)) :
    IsCalibrated (toMeasure (uniformVec (MatchingNoise q n)) isProbVec_uniformVec)
      (matchingAnswers τ k h) (matchingClaims q n h) := by
  have left := pushMass_fst_uniformVec (α := Fin q × Bool) (β := Bool × Fin n)
  have right := pushMass_snd_uniformVec (α := Fin q × Bool) (β := Bool × Fin n)
  have coin := pushMass_part right pushMass_fst_uniformVec
  unfold matchingClaims
  split
  · exact isCalibrated_part coin bit
  · exact isCalibrated_part (pushMass_part left pushMass_fst_uniformVec) first
  · exact isCalibrated_part (pushMass_part left (pushMass_matchedElement two three)) other
  · exact isCalibrated_part coin bit
  · rename_i x a b
    have eq : matchingAnswers τ k [x, a, b] =
        fun z => index (z.2.2 + matchingShift k a b) := by
      funext z
      rw [matchingAnswers]
    rw [eq]
    exact isCalibrated_part (pushMass_part (pushMass_part right pushMass_snd_uniformVec)
      (pushMass_uniformVec_equiv (Equiv.addRight (matchingShift k a b)))) index
  · have eq : matchingAnswers τ k h = fun _ => blank := by
      funext z
      rw [matchingAnswers] <;> assumption
    rw [eq]
    exact isCalibrated_const _ _

/-- **From a matching to a sampler.** If the triples `k x` form a perfect matching, then this
sampler for the claims never produces an incompatible pair. -/
theorem pairMean_matchingAnswers (number : matchingClash τ ≃ Fin N) {k : Fin q → Fin n}
    (one : ∀ x, (τ (k x)).1 = x) :
    pairMean (toMeasure (uniformVec (MatchingNoise q n)) isProbVec_uniformVec)
      (matchingAnswers τ k) (meetsPair fun r => (number.symm r).1) 3 [bit false] [bit true] =
        0 := by
  have fibres (h : List (MatchingToken q n)) : MeasurableFibres (matchingAnswers τ k h) :=
    fun _ => (Set.toFinite _).measurableSet
  refine pairMean_eq_zero_of_forall fibres fun z₁ => pairMean_eq_zero_of_forall fibres fun z₂ =>
    pairMean_eq_zero_of_forall fibres fun z₃ => ?_
  rw [pairMean_zero, meetsPair_numbered_eq_zero_iff]
  change (matchingRun (z₁.1.1, z₂.2.1, z₃.2.2 + matchingShift k (first z₁.1.1) (bit z₂.2.1)),
    matchingReplay (matchedElement τ k z₁.1, z₃.2.2 + 0)) ∉ matchingClash τ
  rw [mem_matchingClash, Bool.not_eq_false]
  rcases z₂.2.1 with - | -
  · simp [matchingFits, matchingShift]
  · rcases z₁ with ⟨⟨x, - | -⟩, -⟩ <;>
      simp [matchingFits, matchingShift, matchedElement, one]

end Attained

/-- **The first three later steps.** Some sampler for the claims never produces an incompatible pair
if and only if the list contains a perfect matching. -/
theorem zero_mem_pairValues_matchingClaims_iff (number : matchingClash τ ≃ Fin N) (hn : 0 < n) :
    0 ∈ pairValues (matchingClaims q n) (meetsPair fun r => (number.symm r).1) 3
      [bit false] [bit true] ↔ HasPerfectMatching τ := by
  constructor
  · rintro ⟨U, _, μ, f, _, hf, zero⟩
    exact hasPerfectMatching_of_pairMean_eq_zero number hf zero
  · intro perfect
    obtain ⟨k, one, two, three⟩ := hasPerfectMatching_iff.mp perfect
    have : NeZero n := ⟨hn.ne'⟩
    have : Nonempty (Fin q) := ⟨(τ 0).1⟩
    let _ : MeasurableSpace (MatchingNoise q n) := ⊤
    have : MeasurableSingletonClass (MatchingNoise q n) := ⟨fun _ => trivial⟩
    exact ⟨MatchingNoise q n, inferInstance, toMeasure (uniformVec _) isProbVec_uniformVec,
      matchingAnswers τ k, inferInstance,
      ⟨fun _ _ => (Set.toFinite _).measurableSet,
        fun h _ => matchingAnswers_calibrated two three h⟩,
      pairMean_matchingAnswers number one⟩

/-! ### The theorems -/

/-- **Two tokens at the second step after the change: perfect matchings.** Some sampler for the
agent `matchingKernel` has the rescue probability `0` if and only if its list of triples contains a
perfect matching. -/
theorem rescueEncodesMatching : RescueEncodesMatching := by
  intro q n N τ number hn
  have rows := isRowStochastic_matchingClaims (τ ⟨0, hn⟩).1.pos hn
  refine ⟨isRowStochastic_checkKernel rows, fun h len => card_possible_checkKernel (by omega)
    (card_possible_matchingClaims (by simpa using len)), fun m hm =>
      ⟨orderedChances_checkKernel rows _, ?_⟩⟩
  exact (rescueChecksPairs rows (numbered_injective number) (h := [bit false]) (h' := [bit true])
    rfl (by simp) (k := 3) hm).2.2.trans (zero_mem_pairValues_matchingClaims_iff number hn)

/-- The compatible pairs of claims. For `c = 0` they are given by `x`, `y` and one number. For
`c = 1` they are given by two numbers and one of the last two elements of the triple. -/
private theorem card_matchingFits (τ : Fin n → Fin q × Fin q × Fin q) :
    #{p : (Fin q × Bool × Fin n) × (Fin q ⊕ Fin q) × Fin n | matchingFits τ p.1 p.2 = true} =
      2 * q ^ 2 * n + 2 * n ^ 2 := by
  rw [← Fintype.card_subtype]
  refine (Fintype.card_congr (β := (Fin q × (Fin q ⊕ Fin q) × Fin n) ⊕ (Fin n × Fin n × Bool))
    { toFun := fun
        | ⟨((x, false, i), (y, _)), _⟩ => .inl (x, y, i)
        | ⟨((_, true, i), (.inl _, j)), _⟩ => .inr (i, j, false)
        | ⟨((_, true, i), (.inr _, j)), _⟩ => .inr (i, j, true)
      invFun := fun
        | .inl (x, y, i) => ⟨((x, false, i), (y, i)), by simp [matchingFits]⟩
        | .inr (i, j, false) =>
            ⟨(((τ (i - j)).1, true, i), (.inl (τ (i - j)).2.1, j)), by simp [matchingFits]⟩
        | .inr (i, j, true) =>
            ⟨(((τ (i - j)).1, true, i), (.inr (τ (i - j)).2.2, j)), by simp [matchingFits]⟩
      left_inv := ?_
      right_inv := ?_ }).trans ?_
  · rintro ⟨⟨⟨x, c, i⟩, y, j⟩, h⟩
    rcases c with - | -
    · obtain rfl : i = j := by simpa [matchingFits] using h
      rfl
    · rcases y with y | y
      · obtain ⟨rfl, rfl⟩ : (τ (i - j)).1 = x ∧ (τ (i - j)).2.1 = y := by
          simpa [matchingFits] using h
        rfl
      · obtain ⟨rfl, rfl⟩ : (τ (i - j)).1 = x ∧ (τ (i - j)).2.2 = y := by
          simpa [matchingFits] using h
        rfl
  · rintro (⟨x, y, i⟩ | ⟨i, j, - | -⟩) <;> rfl
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring

/-- **The size of the agent for a list of triples**: the number of incompatible pairs, the number of
tokens and the denominators of the probabilities. -/
theorem matchingKernelSize : MatchingKernelSize := by
  intro q n N τ number
  refine ⟨?_, ?_, fun h a => fractions_checkKernel (d := 2) (by simp) two_pos (by simp)
    (fractions_matchingClaims (by simp) (by simp) (by simp) (by simp)) h a⟩
  · have count : N = #{p : (Fin q × Bool × Fin n) × (Fin q ⊕ Fin q) × Fin n |
        matchingFits τ p.1 p.2 = false} := by
      rw [← Finset.card_image_of_injective _ claims_injective, ← Fintype.card_coe,
        ← Fintype.card_fin N]
      exact (Fintype.card_congr number).symm
    have total := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      fun p : (Fin q × Bool × Fin n) × (Fin q ⊕ Fin q) × Fin n => matchingFits τ p.1 p.2 = false
    simp only [Bool.not_eq_false] at total
    rw [← count, card_matchingFits, Finset.card_univ] at total
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at total
    rw [add_assoc, total]
    ring
  · rw [card_checkToken]
    have tokens : Fintype.card (MatchingToken q n) = 3 + 3 * q + n := by
      refine (Fintype.card_congr (β := Unit ⊕ Bool ⊕ Fin q ⊕ (Fin q ⊕ Fin q) ⊕ Fin n)
        { toFun := fun
            | blank => .inl ()
            | bit b => .inr (.inl b)
            | first x => .inr (.inr (.inl x))
            | other y => .inr (.inr (.inr (.inl y)))
            | index i => .inr (.inr (.inr (.inr i)))
          invFun := fun
            | .inl () => blank
            | .inr (.inl b) => bit b
            | .inr (.inr (.inl x)) => first x
            | .inr (.inr (.inr (.inl y))) => other y
            | .inr (.inr (.inr (.inr i))) => index i
          left_inv := by rintro (_ | _ | _ | _ | _) <;> rfl
          right_inv := by rintro (_ | _ | _ | _ | _) <;> rfl }).trans ?_
      simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_bool]
      ring
    rw [tokens]
    ring

end WhichStep.Replay
