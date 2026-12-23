module

public import WhichStep.Replay.LastTwoSteps

/-! # Two runs on one noise: single steps, other tokens and other noises

`pairMean μ f c m h h'` is the mean of a question `c` about two runs that continue the histories `h`
and `h'` for `m` steps on the same noise. Here are three ways to compute it.

* `pairMean_draw_first`, `pairMean_draw_second`: if one of the two next tokens is certain, the mean
  is an average over the other one.
* `pairMean_map`: tokens may carry more information than the question and the later steps read.
* `pairMean_comp_noise`: the noise may be a part of a larger noise.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open Basic.Probability (pushMass)
open Basic.Sampling (MeasurableFibres)
open Basic.Sequence (TokenKernel)

universe u v w

variable {V : Type u} [Fintype V] {U : Type v} [MeasurableSpace U] {μ : Measure U}
  [IsProbabilityMeasure μ] {f : List V → U → V}

/-- **A step of the first run.** The first run draws the token `e x`, for a draw `x` from `p`, and
the next token of the second run is certain. Then the mean is the average over `x` of the mean
after these tokens. -/
theorem pairMean_draw_first [DecidableEq V] {K : TokenKernel V} {T : ℕ} (hf : IsSampler K T μ f)
    {h h' : List V} (len : h.length < T) (len' : h'.length < T) {X : Type*} [Fintype X] {e : X → V}
    {p : X → ℝ} {b : V} (draw : K h = pushMass e p) (sure : K h' = Pi.single b 1)
    (c : List V → List V → ℝ) (m : ℕ) :
    pairMean μ f c (m + 1) h h' = ∑ x, p x * pairMean μ f c m (h ++ [e x]) (h' ++ [b]) := by
  have certain := ae_eq_of_single (hf.fibres h') (sure ▸ hf.law h' len')
  rw [pairMean_succ hf.fibres, ← integral_draw (hf.fibres h) (draw ▸ hf.law h len)
    fun a => pairMean μ f c m (h ++ [a]) (h' ++ [b])]
  refine integral_congr_ae ?_
  filter_upwards [certain] with z hz
  rw [hz]

/-- **A step of the second run.** The second run draws the token `e x`, for a draw `x` from `p`, and
the next token of the first run is certain. Then the mean is the average over `x` of the mean after
these tokens. -/
theorem pairMean_draw_second [DecidableEq V] {K : TokenKernel V} {T : ℕ} (hf : IsSampler K T μ f)
    {h h' : List V} (len : h.length < T) (len' : h'.length < T) {X : Type*} [Fintype X] {e : X → V}
    {p : X → ℝ} {b : V} (sure : K h = Pi.single b 1) (draw : K h' = pushMass e p)
    (c : List V → List V → ℝ) (m : ℕ) :
    pairMean μ f c (m + 1) h h' = ∑ x, p x * pairMean μ f c m (h ++ [b]) (h' ++ [e x]) := by
  have certain := ae_eq_of_single (hf.fibres h) (sure ▸ hf.law h len)
  rw [pairMean_succ hf.fibres, ← integral_draw (hf.fibres h') (draw ▸ hf.law h' len')
    fun a => pairMean μ f c m (h ++ [b]) (h' ++ [a])]
  refine integral_congr_ae ?_
  filter_upwards [certain] with z hz
  rw [hz]

/-- **Tokens with more information.** Let `π` map the tokens of a second agent to tokens of the
first. After every nonempty history let the second agent draw a token that is mapped to the token
that the first agent draws after the mapped history, on the same noise. Then a question that reads
only the mapped tokens has the same mean for both agents. -/
theorem pairMean_map {W : Type w} [Fintype W] {f' : List W → U → W} (π : W → V)
    (fibres : ∀ h, MeasurableFibres (f h)) (fibres' : ∀ h, MeasurableFibres (f' h))
    (same : ∀ h z, h ≠ [] → π (f' h z) = f (h.map π) z) (c : List V → List V → ℝ) (m : ℕ)
    {h h' : List W} (ne : h ≠ []) (ne' : h' ≠ []) :
    pairMean μ f' (fun w w' => c (w.map π) (w'.map π)) m h h' =
      pairMean μ f c m (h.map π) (h'.map π) := by
  induction m generalizing h h' with
  | zero => rw [pairMean_zero, pairMean_zero]
  | succ m ih =>
    rw [pairMean_succ fibres', pairMean_succ fibres]
    refine integral_congr_ae (.of_forall fun z => ?_)
    have step := ih (h := h ++ [f' h z]) (h' := h' ++ [f' h' z]) (by simp) (by simp)
    simp only [List.map_append, List.map_cons, List.map_nil, same h z ne, same h' z ne'] at step
    exact step

/-- **A part of a larger noise.** Let `noise` map a larger noise to the noise of a sampler, and let
it preserve the law. An agent that reads the larger noise in this way has the same means as the
sampler. Only histories shorter than `T` have to be read in this way, if the runs have at most `T`
tokens. -/
theorem pairMean_comp_noise {U' : Type w} [MeasurableSpace U'] {μ' : Measure U'}
    [IsProbabilityMeasure μ'] {noise : U' → U} (preserve : MeasurePreserving noise μ' μ)
    {f' : List V → U' → V} (fibres : ∀ h, MeasurableFibres (f h))
    (fibres' : ∀ h, MeasurableFibres (f' h)) {T : ℕ}
    (read : ∀ h : List V, h.length < T → f' h = f h ∘ noise) (c : List V → List V → ℝ) (m : ℕ)
    {h h' : List V} (fits : h.length + m ≤ T) (fits' : h'.length + m ≤ T) :
    pairMean μ' f' c m h h' = pairMean μ f c m h h' := by
  induction m generalizing h h' with
  | zero => rw [pairMean_zero, pairMean_zero]
  | succ m ih =>
    have next (z : U') : pairMean μ' f' c m (h ++ [f' h z]) (h' ++ [f' h' z]) =
        pairMean μ f c m (h ++ [f h (noise z)]) (h' ++ [f h' (noise z)]) := by
      rw [ih (by simp; omega) (by simp; omega), read h (by omega), read h' (by omega)]
      rfl
    have able := (integrable_pairMean (μ := μ) fibres c m h h').aestronglyMeasurable
    rw [pairMean_succ fibres', pairMean_succ fibres]
    simp_rw [next]
    rw [← preserve.map_eq] at able ⊢
    exact (integral_map preserve.measurable.aemeasurable able).symm

end WhichStep.Replay
