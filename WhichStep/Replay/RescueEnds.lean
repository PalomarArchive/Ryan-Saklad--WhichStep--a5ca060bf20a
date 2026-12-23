module

public import WhichStep.Replay.RescueIncompatible
public import WhichStep.Replay.RescueThreeColours

/-! # Two tokens at the first step after the change: colourings

The agent `endsKernel` is built from a graph whose edges have a first and a second end, and from a
number `q` of colours. After the step of the change the run and the replay make claims.

| step | the run, after the bit `0` | the replay, after the bit `1` |
|---|---|---|
| 1 | a fair bit `c` | a blank token |
| 2 | a vertex for `c = 0`, an edge for `c = 1` | an edge and one of its two ends |
| 3 | a colour for the vertex, two different colours for the ends of the edge | a colour |

Claims are compatible if the replay chose the vertex or an end of the edge of the run, and if both
give this end the same colour. Two more steps check the claims (`checkKernel`).

*From a sampler to a colouring.* Suppose that a sampler never produces incompatible claims. Each
edge with a chosen end occurs in the replay, both together with a vertex and together with an edge
of the run. These can only be the chosen end and the edge itself. Take a noise for step 3 that works
for all these pairs. It gives every vertex a colour. The replay gives each chosen end the colour of
this vertex, and also the colour that the edge gives to this end. The two colours of an edge differ,
so the colouring is proper (`exists_colouring_of_pairMean_eq_zero`).

*From a colouring to a sampler.* At step 2 the noise draws an edge and one of its ends. The run gets
the end or the edge, and the replay gets both. At step 3 all colours are moved by one uniform
permutation (`pairMean_endsAnswers`).
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open scoped Finset
open Basic.Decision (isProbVec_single)
open Basic.Probability (IsRowStochastic isProbVec_pushMass isProbVec_uniformVec permuteDistinctPair
  pushMass_fst_uniformVec pushMass_part pushMass_perm pushMass_perm_pair pushMass_snd_uniformVec
  toMeasure uniformVec)
open Basic.Sampling (IsCalibrated MeasurableFibres)
open EndsToken

universe u v

variable {n q N : ℕ} {E : Type u} {first second : E → Fin n}

/-! ### The claims -/

/-- The claims can be read off the two histories. -/
private theorem ends_injective : Function.Injective
    fun p : ((Fin n × Fin q) ⊕ (E × {y : Fin q × Fin q // y.1 ≠ y.2})) × (E × Bool) × Fin q =>
      (endsRun p.1, endsReplay (n := n) p.2) := by
  rintro ⟨⟨v, x⟩ | ⟨e, p⟩, d, y⟩ ⟨⟨v', x'⟩ | ⟨e', p'⟩, d', y'⟩ eq
  · simpa [endsRun, and_assoc] using eq
  · simp [endsRun] at eq
  · simp [endsRun] at eq
  · simpa [endsRun, and_assoc] using eq

variable [DecidableEq E] [Fintype E]

/-- Two histories with claims form an incompatible pair if and only if the claims do not fit. -/
theorem mem_endsClash {a : (Fin n × Fin q) ⊕ (E × {y : Fin q × Fin q // y.1 ≠ y.2})}
    {b : (E × Bool) × Fin q} :
    (endsRun a, endsReplay b) ∈ endsClash first second ↔ endsFits first second a b = false := by
  rw [endsClash]
  exact (ends_injective.mem_finset_image (a := (a, b))).trans (by simp)

/-- After every history the kernel of the claims gives a probability vector. -/
theorem isRowStochastic_endsClaims [Nonempty E] [Nontrivial (Fin q)] :
    IsRowStochastic (endsClaims (q := q) first second) := by
  have _ := nonempty_colours (q := q)
  intro h
  unfold endsClaims
  split
  · exact isProbVec_pushMass _ isProbVec_uniformVec
  · exact isProbVec_pushMass _ isProbVec_uniformVec
  · exact isProbVec_pushMass _ isProbVec_uniformVec
  · exact isProbVec_pushMass _ isProbVec_uniformVec
  · exact isProbVec_pushMass _ isProbVec_uniformVec
  · exact isProbVec_pushMass _ isProbVec_uniformVec
  · exact isProbVec_pushMass _ isProbVec_uniformVec
  · exact isProbVec_single _

/-- After one token the next token of a claim is a bit or the blank token. -/
theorem card_possible_endsClaims {w : List (EndsToken n q E)} (len : w.length = 1) :
    #{a | endsClaims first second w a ≠ 0} ≤ 2 := by
  unfold endsClaims
  split
  · simp at len
  · exact card_possible_pushMass_le_card _ _
  · simp at len
  · simp at len
  · simp at len
  · simp at len
  · simp at len
  · exact (card_possible_single_le _).trans one_le_two

omit [DecidableEq E] [Fintype E] in
/-- The number of ordered pairs of different colours. -/
private theorem card_different : Fintype.card {y : Fin q × Fin q // y.1 ≠ y.2} = q * (q - 1) := by
  have eq : ({y | y.1 ≠ y.2} : Finset (Fin q × Fin q)) = Finset.univ.offDiag := by
    ext y
    simp
  rw [Fintype.card_subtype, eq, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
    Nat.mul_sub, mul_one]

/-- The probabilities of the claims are fractions with the denominators `2`, `k`, `2 k`, `q` and
`q (q - 1)`, where `k` is the number of edges. -/
theorem fractions_endsClaims {D : Finset ℕ} (two : 2 ∈ D) (hk : Fintype.card E ∈ D)
    (hk' : 2 * Fintype.card E ∈ D) (hq : q ∈ D) (hq' : q * (q - 1) ∈ D)
    (w : List (EndsToken n q E)) (v : EndsToken n q E) :
    ∃ d ∈ D, ∃ j ≤ d, endsClaims first second w v = (j : ℝ) / d := by
  have pair : Fintype.card (E × Bool) ∈ D := by simpa [mul_comm] using hk'
  unfold endsClaims
  split
  · exact fractions_uniform _ (by simpa using two) _
  · exact fractions_uniform _ (by simpa using two) _
  · exact fractions_uniform _ pair _
  · exact fractions_uniform _ hk _
  · exact fractions_uniform _ pair _
  · exact fractions_uniform _ (by rwa [card_different]) _
  · exact fractions_uniform _ (by simpa using hq) _
  · exact fractions_single two two_pos _ _

/-! ### From a sampler to a colouring -/

section Sampler

variable {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
  {f : List (EndsToken n q E) → U → EndsToken n q E}

/-- **From a sampler to a colouring.** If a sampler for the claims never produces an incompatible
pair, then some colouring gives the two ends of every edge different colours. -/
theorem exists_colouring_of_pairMean_eq_zero (number : endsClash (q := q) first second ≃ Fin N)
    (hf : IsSampler (endsClaims first second) 4 μ f)
    (zero : pairMean μ f (meetsPair fun r => (number.symm r).1) 3 [bit false] [bit true] = 0) :
    ∃ χ : Fin n → Fin q, ∀ e, χ (first e) ≠ χ (second e) := by
  have nonneg := meetsPair_nonneg fun r => (number.symm r).1
  -- both bits of the run occur
  have step₁ (c : Bool) : pairMean μ f (meetsPair fun r => (number.symm r).1) 2
      [bit false, bit c] [bit true, blank] = 0 := by
    have certain := ae_eq_of_single (hf.fibres _) (hf.law [bit true] (by simp))
    obtain ⟨z, hz, eq, hz'⟩ := exists_mem_of_ae
      ((ae_pairMean_eq_zero hf.fibres nonneg zero).and certain)
      (measureReal_draw_ne_zero (hf.law [bit false] (by simp)) c)
    rw [show f [bit false] z = bit c from hz, hz'] at eq
    exact eq
  -- every edge with a chosen end occurs, together with some vertex and with some edge
  have vertices (d : E × Bool) : ∃ v, pairMean μ f (meetsPair fun r => (number.symm r).1) 1
      [bit false, bit false, vertex v] [bit true, blank, chosen d] = 0 := by
    obtain ⟨z, hz, eq, d', hd'⟩ := exists_mem_of_ae
      ((ae_pairMean_eq_zero hf.fibres nonneg (step₁ false)).and
        (ae_exists_draw (hf.law [bit false, bit false] (by simp))))
      (measureReal_draw_ne_zero (hf.law [bit true, blank] (by simp)) d)
    rw [show f [bit true, blank] z = chosen d from hz, hd'] at eq
    exact ⟨_, eq⟩
  have edges (d : E × Bool) : ∃ e, pairMean μ f (meetsPair fun r => (number.symm r).1) 1
      [bit false, bit true, edge e] [bit true, blank, chosen d] = 0 := by
    obtain ⟨z, hz, eq, e, he⟩ := exists_mem_of_ae
      ((ae_pairMean_eq_zero hf.fibres nonneg (step₁ true)).and
        (ae_exists_draw (hf.law [bit false, bit true] (by simp))))
      (measureReal_draw_ne_zero (hf.law [bit true, blank] (by simp)) d)
    rw [show f [bit true, blank] z = chosen d from hz, he] at eq
    exact ⟨_, eq⟩
  choose v hv using vertices
  choose e he using edges
  -- one noise for step 3
  have meet₁ : ∀ᵐ z ∂μ, ∀ d, meetsPair (fun r => (number.symm r).1)
      [bit false, bit false, vertex (v d), f [bit false, bit false, vertex (v d)] z]
      [bit true, blank, chosen d, f [bit true, blank, chosen d] z] = 0 := by
    refine ae_all_iff.mpr fun d => ?_
    filter_upwards [ae_pairMean_eq_zero hf.fibres nonneg (hv d)] with z hz
    rw [pairMean_zero] at hz
    exact hz
  have meet₂ : ∀ᵐ z ∂μ, ∀ d, meetsPair (fun r => (number.symm r).1)
      [bit false, bit true, edge (e d), f [bit false, bit true, edge (e d)] z]
      [bit true, blank, chosen d, f [bit true, blank, chosen d] z] = 0 := by
    refine ae_all_iff.mpr fun d => ?_
    filter_upwards [ae_pairMean_eq_zero hf.fibres nonneg (he d)] with z hz
    rw [pairMean_zero] at hz
    exact hz
  have draw₁ : ∀ᵐ z ∂μ, ∀ v, ∃ x, f [bit false, bit false, vertex v] z = colour x :=
    ae_all_iff.mpr fun v => ae_exists_draw (hf.law _ (by simp))
  have draw₂ : ∀ᵐ z ∂μ, ∀ e, ∃ y, f [bit false, bit true, edge e] z = colours y :=
    ae_all_iff.mpr fun e => ae_exists_draw (hf.law _ (by simp))
  have draw₃ : ∀ᵐ z ∂μ, ∀ d, ∃ y, f [bit true, blank, chosen d] z = colour y :=
    ae_all_iff.mpr fun d => ae_exists_draw (hf.law _ (by simp))
  obtain ⟨z, ⟨m₁, m₂⟩, h₁, h₂, h₃⟩ :=
    ((meet₁.and meet₂).and (draw₁.and (draw₂.and draw₃))).exists
  choose χ hχ using h₁
  choose ψ hψ using h₂
  choose ξ hξ using h₃
  -- the replay gives the chosen end the colour of the vertex
  have ends_colour (d : E × Bool) : χ (chosenEnd first second d) = ξ d := by
    have never := m₁ d
    rw [hχ, hξ, meetsPair_numbered_eq_zero_iff] at never
    have fits : endsFits first second (.inl (v d, χ (v d))) (d, ξ d) = true :=
      Bool.eq_true_of_not_eq_false fun eq => never (mem_endsClash.mpr eq)
    obtain ⟨h, h'⟩ : v d = chosenEnd first second d ∧ χ (v d) = ξ d := by
      simpa [endsFits] using fits
    rw [← h, h']
  -- and the colour that the edge gives to this end
  have edge_colour (d : E × Bool) : (if d.2 then (ψ d.1).1.2 else (ψ d.1).1.1) = ξ d := by
    have never := m₂ d
    rw [hψ, hξ, meetsPair_numbered_eq_zero_iff] at never
    have fits : endsFits first second (.inr (e d, ψ (e d))) (d, ξ d) = true :=
      Bool.eq_true_of_not_eq_false fun eq => never (mem_endsClash.mpr eq)
    have both := by simpa only [endsFits, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq]
      using fits
    rw [both.1] at both
    exact both.2
  refine ⟨χ, fun e => ?_⟩
  have one : χ (first e) = (ψ e).1.1 := (ends_colour (e, false)).trans (edge_colour (e, false)).symm
  have two : χ (second e) = (ψ e).1.2 := (ends_colour (e, true)).trans (edge_colour (e, true)).symm
  rw [one, two]
  exact (ψ e).2

end Sampler

/-! ### From a colouring to a sampler -/

section Attained

/-- The noise of one step: a bit, an edge with one of its ends, and a permutation of the colours. -/
abbrev EndsNoise (q : ℕ) (E : Type u) : Type u := Bool × (E × Bool) × Equiv.Perm (Fin q)

/-- The colour that the colouring `χ` gives to a vertex or to a chosen end. All other tokens get the
first colour. -/
def claimedColour [NeZero q] (first second : E → Fin n) (χ : Fin n → Fin q) :
    EndsToken n q E → Fin q
  | vertex v => χ v
  | chosen d => χ (chosenEnd first second d)
  | _ => 0

/-- A sampler for the claims, for a colouring `χ` that gives the two ends of every edge different
colours. -/
def endsAnswers [NeZero q] (first second : E → Fin n) (χ : Fin n → Fin q)
    (proper : ∀ e, χ (first e) ≠ χ (second e)) :
    List (EndsToken n q E) → EndsNoise q E → EndsToken n q E
  | [], z => bit z.1
  | [bit false], z => bit z.1
  | [bit false, bit false], z => vertex (chosenEnd first second z.2.1)
  | [bit false, bit true], z => edge z.2.1.1
  | [bit true, _], z => chosen z.2.1
  | [_, _, edge e], z =>
      colours (permuteDistinctPair ⟨(χ (first e), χ (second e)), proper e⟩ z.2.2)
  | [_, _, a], z => colour (z.2.2 (claimedColour first second χ a))
  | _, _ => blank

variable [NeZero q] [Nonempty E] [MeasurableSpace (EndsNoise q E)]
  [MeasurableSingletonClass (EndsNoise q E)] {χ : Fin n → Fin q}
  (proper : ∀ e, χ (first e) ≠ χ (second e))

/-- After every history the answer has the law of the kernel. -/
theorem endsAnswers_calibrated (h : List (EndsToken n q E)) :
    IsCalibrated (toMeasure (uniformVec (EndsNoise q E)) isProbVec_uniformVec)
      (endsAnswers first second χ proper h) (endsClaims first second h) := by
  have coin := pushMass_fst_uniformVec (α := Bool) (β := (E × Bool) × Equiv.Perm (Fin q))
  have rest := pushMass_snd_uniformVec (α := Bool) (β := (E × Bool) × Equiv.Perm (Fin q))
  have choice := pushMass_part rest pushMass_fst_uniformVec
  have perm := pushMass_part rest pushMass_snd_uniformVec
  unfold endsClaims
  split
  · exact isCalibrated_part coin bit
  · exact isCalibrated_part coin bit
  · exact isCalibrated_part choice fun d => vertex (chosenEnd first second d)
  · exact isCalibrated_part (pushMass_part choice pushMass_fst_uniformVec) edge
  · exact isCalibrated_part choice chosen
  · rename_i x a e
    have eq : endsAnswers first second χ proper [x, a, edge e] = fun z =>
        colours (permuteDistinctPair ⟨(χ (first e), χ (second e)), proper e⟩ z.2.2) := by
      funext z
      rw [endsAnswers]
    rw [eq]
    exact isCalibrated_part (pushMass_part perm (pushMass_perm_pair _)) colours
  · rename_i x a b ne
    have eq : endsAnswers first second χ proper [x, a, b] = fun z =>
        colour (z.2.2 (claimedColour first second χ b)) := by
      funext z
      rw [endsAnswers]
      exact ne
    rw [eq]
    exact isCalibrated_part (pushMass_part perm (pushMass_perm _)) colour
  · have eq : endsAnswers first second χ proper h = fun _ => blank := by
      funext z
      rw [endsAnswers] <;> assumption
    rw [eq]
    exact isCalibrated_const _ _

/-- **From a colouring to a sampler.** This sampler for the claims never produces an incompatible
pair. -/
theorem pairMean_endsAnswers (number : endsClash (q := q) first second ≃ Fin N) :
    pairMean (toMeasure (uniformVec (EndsNoise q E)) isProbVec_uniformVec)
      (endsAnswers first second χ proper) (meetsPair fun r => (number.symm r).1) 3
        [bit false] [bit true] = 0 := by
  have fibres (h : List (EndsToken n q E)) :
      MeasurableFibres (endsAnswers first second χ proper h) :=
    fun _ => (Set.toFinite _).measurableSet
  refine pairMean_eq_zero_of_forall fibres fun z₁ => pairMean_eq_zero_of_forall fibres fun z₂ =>
    pairMean_eq_zero_of_forall fibres fun z₃ => ?_
  rw [pairMean_zero, meetsPair_numbered_eq_zero_iff]
  rcases z₁ with ⟨- | -, z₁⟩
  · change (endsRun (.inl (chosenEnd first second z₂.2.1,
      z₃.2.2 (χ (chosenEnd first second z₂.2.1)))),
      endsReplay (z₂.2.1, z₃.2.2 (χ (chosenEnd first second z₂.2.1)))) ∉ endsClash first second
    rw [mem_endsClash, Bool.not_eq_false]
    simp [endsFits]
  · change (endsRun (.inr (z₂.2.1.1, permuteDistinctPair ⟨(χ (first z₂.2.1.1),
      χ (second z₂.2.1.1)), proper z₂.2.1.1⟩ z₃.2.2)),
      endsReplay (z₂.2.1, z₃.2.2 (χ (chosenEnd first second z₂.2.1)))) ∉ endsClash first second
    rw [mem_endsClash, Bool.not_eq_false]
    rcases z₂ with ⟨-, ⟨e, - | -⟩, -⟩ <;> simp [endsFits, chosenEnd, permuteDistinctPair]

end Attained

/-- **The first three later steps.** Some sampler for the claims never produces an incompatible pair
if and only if some colouring gives the two ends of every edge different colours. -/
theorem zero_mem_pairValues_endsClaims_iff [NeZero q] [Nonempty E]
    (number : endsClash (q := q) first second ≃ Fin N) :
    0 ∈ pairValues (endsClaims first second) (meetsPair fun r => (number.symm r).1) 3
      [bit false] [bit true] ↔ ∃ χ : Fin n → Fin q, ∀ e, χ (first e) ≠ χ (second e) := by
  constructor
  · rintro ⟨U, _, μ, f, _, hf, zero⟩
    exact exists_colouring_of_pairMean_eq_zero number hf zero
  · rintro ⟨χ, proper⟩
    let _ : MeasurableSpace (EndsNoise q E) := ⊤
    have : MeasurableSingletonClass (EndsNoise q E) := ⟨fun _ => trivial⟩
    exact ⟨EndsNoise q E, inferInstance, toMeasure (uniformVec _) isProbVec_uniformVec,
      endsAnswers first second χ proper, inferInstance,
      ⟨fun _ _ => (Set.toFinite _).measurableSet, fun h _ => endsAnswers_calibrated proper h⟩,
      pairMean_endsAnswers proper number⟩

/-! ### The theorems -/

/-- **A list of edges.** Let every element of a finite set `E` have a first and a second end among
`n` vertices. Some sampler for the agent `endsKernel` has the rescue probability `0` if and only if
some colouring of the vertices with `q` colours gives the two ends of every element of `E` different
colours. -/
theorem zero_mem_pairValues_endsKernel_iff [Nonempty E] (hq : 2 ≤ q)
    (number : endsClash (q := q) first second ≃ Fin N) {m : ℕ} (hm : 5 ≤ m) :
    0 ∈ pairValues (endsKernel first second number) (rescues (verdictAt 5)) m
      [.claim (.bit false)] [.claim (.bit true)] ↔
        ∃ χ : Fin n → Fin q, ∀ e, χ (first e) ≠ χ (second e) := by
  have : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.mpr hq
  have : NeZero q := ⟨by omega⟩
  exact (rescueChecksPairs isRowStochastic_endsClaims (numbered_injective number)
    (h := [bit false]) (h' := [bit true]) rfl (by simp) (k := 3) hm).2.2.trans
      (zero_mem_pairValues_endsClaims_iff number)

/-- **Two tokens at the first step after the change: colourings.** Some sampler for the agent
`endsKernel` has the rescue probability `0` if and only if the graph has a proper colouring with `q`
colours. -/
theorem rescueEncodesColouring : RescueEncodesColouring := by
  intro n q N G _ first second hq edge ends number
  have := edge.to_subtype
  have : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.mpr hq
  have rows := isRowStochastic_endsClaims (q := q) (first := first) (second := second)
  exact ⟨isRowStochastic_checkKernel rows, fun h len => card_possible_checkKernel (by omega)
    (card_possible_endsClaims (by simpa using len)), fun m hm =>
      ⟨orderedChances_checkKernel rows _, (zero_mem_pairValues_endsKernel_iff hq number hm).trans
        (colorable_iff_ends ends).symm⟩⟩

/-- The compatible pairs of claims are given by the claim of the replay for a vertex of the run, and
by the chosen end and the two colours for an edge of the run. -/
private theorem card_endsFits (first second : E → Fin n) :
    #{p : ((Fin n × Fin q) ⊕ (E × {y : Fin q × Fin q // y.1 ≠ y.2})) × (E × Bool) × Fin q |
      endsFits first second p.1 p.2 = true} = 2 * Fintype.card E * q ^ 2 := by
  rw [← Fintype.card_subtype]
  refine (Fintype.card_congr
    (β := ((E × Bool) × Fin q) ⊕ ((E × Bool) × {y : Fin q × Fin q // y.1 ≠ y.2}))
    { toFun := fun
        | ⟨(.inl _, b), _⟩ => .inl b
        | ⟨(.inr (_, p), (d, _)), _⟩ => .inr (d, p)
      invFun := fun
        | .inl (d, y) => ⟨(.inl (chosenEnd first second d, y), (d, y)), by simp [endsFits]⟩
        | .inr (d, p) => ⟨(.inr (d.1, p), (d, if d.2 then p.1.2 else p.1.1)), by simp [endsFits]⟩
      left_inv := ?_
      right_inv := ?_ }).trans ?_
  · rintro ⟨⟨⟨v, x⟩ | ⟨e, p⟩, d, y⟩, h⟩
    · obtain ⟨rfl, rfl⟩ : v = chosenEnd first second d ∧ x = y := by simpa [endsFits] using h
      rfl
    · have both : e = d.1 ∧ (if d.2 then p.1.2 else p.1.1) = y := by
        simpa only [endsFits, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] using h
      obtain ⟨rfl, rfl⟩ := both
      rfl
  · rintro (⟨d, y⟩ | ⟨d, p⟩) <;> rfl
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      card_different]
    rcases q with - | q
    · simp
    · rw [Nat.add_sub_cancel]
      ring

/-- **The size of the agent for a graph**: the number of incompatible pairs, the number of tokens
and the denominators of the probabilities. -/
theorem endsKernelSize : EndsKernelSize.{u} := by
  intro n q N E _ _ first second number
  refine ⟨?_, ?_, fun h a => fractions_checkKernel (d := 2) (by simp) two_pos (by simp)
    (fractions_endsClaims (by simp) (by simp) (by simp) (by simp) (by simp)) h a⟩
  · have count : N = #{p : ((Fin n × Fin q) ⊕ (E × {y : Fin q × Fin q // y.1 ≠ y.2})) ×
        (E × Bool) × Fin q | endsFits first second p.1 p.2 = false} := by
      rw [← Finset.card_image_of_injective _ ends_injective, ← Fintype.card_coe,
        ← Fintype.card_fin N]
      exact (Fintype.card_congr number).symm
    have total := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      fun p : ((Fin n × Fin q) ⊕ (E × {y : Fin q × Fin q // y.1 ≠ y.2})) × (E × Bool) × Fin q =>
        endsFits first second p.1 p.2 = false
    simp only [Bool.not_eq_false] at total
    rw [← count, card_endsFits, Finset.card_univ] at total
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      card_different] at total
    rw [total]
    ring
  · rw [card_checkToken]
    have tokens : Fintype.card (EndsToken n q E) = 3 + n + 3 * Fintype.card E + q ^ 2 := by
      refine (Fintype.card_congr (β := Unit ⊕ Bool ⊕ Fin n ⊕ E ⊕ (E × Bool) ⊕ Fin q ⊕
        {y : Fin q × Fin q // y.1 ≠ y.2})
        { toFun := fun
            | blank => .inl ()
            | bit b => .inr (.inl b)
            | vertex v => .inr (.inr (.inl v))
            | edge e => .inr (.inr (.inr (.inl e)))
            | chosen d => .inr (.inr (.inr (.inr (.inl d))))
            | colour x => .inr (.inr (.inr (.inr (.inr (.inl x)))))
            | colours y => .inr (.inr (.inr (.inr (.inr (.inr y)))))
          invFun := fun
            | .inl () => blank
            | .inr (.inl b) => bit b
            | .inr (.inr (.inl v)) => vertex v
            | .inr (.inr (.inr (.inl e))) => edge e
            | .inr (.inr (.inr (.inr (.inl d)))) => chosen d
            | .inr (.inr (.inr (.inr (.inr (.inl x))))) => colour x
            | .inr (.inr (.inr (.inr (.inr (.inr y))))) => colours y
          left_inv := by rintro (_ | _ | _ | _ | _ | _ | _) <;> rfl
          right_inv := by rintro (_ | _ | _ | _ | _ | _ | _) <;> rfl }).trans ?_
      simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, card_different]
      rcases q with - | q
      · simp
        ring
      · rw [Nat.add_sub_cancel]
        ring
    rw [tokens]
    ring

end WhichStep.Replay
