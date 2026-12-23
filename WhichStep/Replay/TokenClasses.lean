module

public import WhichStep.Replay.TwoWorldsRange
public import WhichStep.Replay.UnlikelyTokensStatement

/-! # Classes of tokens: the recursion needs only the classes

The tokens fall into classes, and the class of the next token depends only on the classes of the
earlier ones (`IsClassKernel`). Take a question about two runs that asks only for the classes. Then
the recursion on tokens and the recursion on classes have the same two ends (`pairLow_classes`,
`pairHigh_classes`). A joint law of two tokens gives a joint law of their classes, and every joint
law of the two classes comes from a joint law of the two tokens.

* `pairMean_classes_mem_Icc`: so for every sampler the mean of such a question lies between the two
  ends of the recursion on classes.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Probability (IsProbVec IsRowStochastic isProbVec_pushMass pushMass)
open Basic.Sequence (TokenKernel)
open Basic.Coupling (outcomeTable outcomeTable_integral outcome_table_iff)

universe u v w

variable {V : Type u} {C : Type v} [Fintype V] [Fintype C] [DecidableEq C] {cls : V → C}

/-- The class of the next token has a law. -/
theorem IsClassKernel.isProbVec {K : TokenKernel V} {k : TokenKernel C}
    (classes : IsClassKernel cls K k) (hK : IsRowStochastic K) (g : List V) :
    IsProbVec (k (g.map cls)) := by
  rw [← classes g]
  exact isProbVec_pushMass cls (hK g)

/-- **Sets of laws and their images.** After every history let the allowed laws of the next class be
the images of the allowed laws of the next token. For a question that asks only for the classes the
lower end of the recursion on tokens is that of the recursion on classes. -/
theorem pairLow_pushMass {Q Q' : List V → Set (V → ℝ)} {R R' : List C → Set (C → ℝ)}
    (nonneg : ∀ g, ∀ p ∈ Q g, ∀ a, 0 ≤ p a) (nonneg' : ∀ g, ∀ p ∈ Q' g, ∀ a, 0 ≤ p a)
    (image : ∀ g, R (g.map cls) = pushMass cls '' Q g)
    (image' : ∀ g, R' (g.map cls) = pushMass cls '' Q' g) (c : List C → List C → ℝ) (n : ℕ)
    (g g' : List V) :
    pairLow Q Q' (fun g g' => c (g.map cls) (g'.map cls)) n g g' =
      pairLow R R' c n (g.map cls) (g'.map cls) := by
  induction n generalizing g g' with
  | zero => rfl
  | succ n ih =>
    have next (J : V → V → ℝ) : ∑ a, ∑ b, J a b *
        pairLow Q Q' (fun g g' => c (g.map cls) (g'.map cls)) n (g ++ [a]) (g' ++ [b]) =
          ∑ d, ∑ e, outcomeTable cls cls J d e *
            pairLow R R' c n (g.map cls ++ [d]) (g'.map cls ++ [e]) := by
      rw [outcomeTable_integral cls cls J fun d e =>
        pairLow R R' c n (g.map cls ++ [d]) (g'.map cls ++ [e])]
      simp only [ih, List.map_append, List.map_cons, List.map_nil]
    rw [pairLow, pairLow, image, image']
    congr 1
    ext r
    simp only [next, mem_ofPred_eq, exists_mem_image]
    refine exists_congr fun p => and_congr_right fun hp => exists_congr fun q =>
      and_congr_right fun hq => ?_
    constructor
    · rintro ⟨J, hJ, rfl⟩
      exact ⟨_, hJ.outcomeTable cls cls, rfl⟩
    · rintro ⟨T, hT, rfl⟩
      obtain ⟨J, hJ, rfl⟩ := (outcome_table_iff cls cls (nonneg g p hp) (nonneg' g' q hq) T).mpr hT
      exact ⟨J, hJ, rfl⟩

variable {K : TokenKernel V} {k : TokenKernel C}

/-- **Classes: the lower end.** The class of the next token depends only on the classes of the
earlier ones. For a question that asks only for the classes the lower end of the recursion for the
kernel of the tokens is that for the kernel of the classes. -/
theorem pairLow_classes (hK : IsRowStochastic K) (classes : IsClassKernel cls K k)
    (c : List C → List C → ℝ) (n : ℕ) (g g' : List V) :
    pairLow (fun g => {K g}) (fun g => {K g}) (fun g g' => c (g.map cls) (g'.map cls)) n g g' =
      pairLow (fun g => {k g}) (fun g => {k g}) c n (g.map cls) (g'.map cls) := by
  have nonneg (g : List V) : ∀ p ∈ ({K g} : Set (V → ℝ)), ∀ a, 0 ≤ p a := by
    rintro _ rfl
    exact (hK g).nonneg
  have image (g : List V) : ({k (g.map cls)} : Set (C → ℝ)) = pushMass cls '' {K g} := by
    rw [image_singleton, classes g]
  exact pairLow_pushMass (R := fun g => {k g}) (R' := fun g => {k g}) nonneg nonneg image image c n
    g g'

/-- **Classes: the upper end.** The same for the upper end of the recursion. -/
theorem pairHigh_classes (hK : IsRowStochastic K) (classes : IsClassKernel cls K k)
    (c : List C → List C → ℝ) (n : ℕ) (g g' : List V) :
    pairHigh (fun g => {K g}) (fun g => {K g}) (fun g g' => c (g.map cls) (g'.map cls)) n g g' =
      pairHigh (fun g => {k g}) (fun g => {k g}) c n (g.map cls) (g'.map cls) := by
  rw [pairHigh_eq_neg_pairLow, pairHigh_eq_neg_pairLow,
    pairLow_classes hK classes fun g g' => -c g g']

/-- **The recursion on classes bounds every sampler.** For a question that asks only for the
classes, the mean over two continuations on the same noise lies between the two ends of the
recursion for the kernel of the classes. -/
theorem pairMean_classes_mem_Icc {U : Type w} [MeasurableSpace U] {μ : Measure U}
    [IsProbabilityMeasure μ] {f : List V → U → V} (hK : IsRowStochastic K)
    (classes : IsClassKernel cls K k) (c : List C → List C → ℝ) {m : ℕ} {h h' : List V}
    (len : h.length = h'.length) (hf : IsSampler K (h.length + m) μ f) :
    pairMean μ f (fun g g' => c (g.map cls) (g'.map cls)) m h h' ∈
      Icc (pairLow (fun g => {k g}) (fun g => {k g}) c m (h.map cls) (h'.map cls))
        (pairHigh (fun g => {k g}) (fun g => {k g}) c m (h.map cls) (h'.map cls)) := by
  classical
  rw [← pairLow_classes hK classes, ← pairHigh_classes hK classes]
  exact pairMean_mem_Icc hK _ len hf

end WhichStep.Replay
