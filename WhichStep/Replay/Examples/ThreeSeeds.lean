module

public import WhichStep.Replay.Revival

/-! # Six seeds bring back one token

This is the example of `oppositeBlame` when the random numbers of the run are lost. Step 3 gave the
token `0`, which had probability `1 / 6`. So about six seeds bring it back. The same seed is then
shown to the two changed histories. In the order `0, 1, 2` every copy says that the change of the
second step saves the run and that the change of the first one does not. In the order `1, 0, 2`
every copy says the opposite.
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open MeasureTheory Set
open Basic.Probability (IsRowStochastic)
open Basic.Sampling (cumulative inverseCDF inverseCDF_eq_iff inverseCDF_law
  inverseCDF_measurableFibres inverseCell uniformRank)
open Basic.Sequence (TokenKernel before rollout rollout_eq_iff tapeLaw)

/-- Two fair bits, then a token with the probabilities `1/6, 4/6, 1/6` after `1, 1` and
`1/6, 2/6, 3/6` after the other pairs of bits. -/
private noncomputable def law (h : List (Fin 3)) : Fin 3 → ℝ :=
  if h.length < 2 then ![1 / 2, 1 / 2, 0]
  else if h = [1, 1] then ![1 / 6, 4 / 6, 1 / 6] else ![1 / 6, 2 / 6, 3 / 6]

/-- After `1, 0` the tokens `0` and `1` are a success, after `0, 1` the token `2`. -/
private def success (h : List (Fin 3)) : ℝ :=
  if h ∈ [[1, 0, 0], [1, 0, 1], [0, 0, 2], [0, 1, 2]] then 1 else 0

private noncomputable abbrev pieces (e : Equiv.Perm (Fin 3)) (h : List (Fin 3)) (z : ℝ) : Fin 3 :=
  e (inverseCDF (law h ∘ e) z)

private theorem law_rows : IsRowStochastic law := by
  intro h
  unfold law
  split_ifs <;> refine ⟨fun a => ?_, by norm_num [Fin.sum_univ_three]⟩ <;> fin_cases a <;> norm_num

private theorem law_pos (r : Fin 3) : 0 < law (before [] ![1, 1, 0] r) (![1, 1, 0] r) := by
  fin_cases r <;> simp [law, before]

private theorem isSampler_pieces (e : Equiv.Perm (Fin 3)) :
    IsSampler law 3 uniformRank (pieces e) := by
  have fibre (h : List (Fin 3)) (a : Fin 3) :
      {z | pieces e h z = a} = {z | inverseCDF (law h ∘ e) z = e.symm a} := by
    ext z
    simp [Equiv.eq_symm_apply]
  refine ⟨fun h a => ?_, fun h _ a => ?_⟩
  · rw [fibre]
    exact inverseCDF_measurableFibres _ (fun i => law_rows.nonneg h (e i)) _
  · rw [fibre, inverseCDF_law _ ((law_rows h).comp_equiv e)]
    simp

private theorem pieces_eq_iff (e : Equiv.Perm (Fin 3)) (h : List (Fin 3)) {z : ℝ}
    (hz : z ∈ Ico (0 : ℝ) 1) (a : Fin 3) :
    pieces e h z = a ↔ inverseCell (law h ∘ e) z (e.symm a) := by
  rw [← inverseCDF_eq_iff _ ((law_rows h).comp_equiv e) hz, Equiv.eq_symm_apply]

/-- Let every seed that gives the token `0` after `1, 1` give the token `y` after `1, 0`. Then every
copy ends with `0, 1, y` after the first change and with `1, 0, y` after the second. -/
private theorem copies_agree (e : Equiv.Perm (Fin 3)) (y : Fin 3)
    (last : ∀ z ∈ Ico (0 : ℝ) 1, pieces e [1, 1] z = 0 → pieces e [1, 0] z = y) :
    ∀ᵐ ω ∂tapeLaw (freshNoise uniformRank) 3,
      rollout (changed (pieces e) 0 0) [] 3 (kept (pieces e) ![1, 1, 0] ω) = ![0, 1, y] ∧
        rollout (changed (pieces e) 1 0) [] 3 (kept (pieces e) ![1, 1, 0] ω) = ![1, 0, y] := by
  have inside : ∀ᵐ u ∂tapeLaw uniformRank 3, ∀ i, u i ∈ Ico (0 : ℝ) 1 :=
    Filter.eventually_all.mpr fun _ =>
      Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem measurableSet_Ico)
  refine ae_kept law_pos (isSampler_pieces e)
    (P := fun u => rollout (changed (pieces e) 0 0) [] 3 u = ![0, 1, y] ∧
      rollout (changed (pieces e) 1 0) [] 3 u = ![1, 0, y]) ?_
  filter_upwards [inside] with u hu run
  rw [rollout_eq_iff] at run
  constructor <;> rw [rollout_eq_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
  · exact ⟨rfl, run 1, last (u 2) (hu 2) (run 2)⟩
  · exact ⟨run 0, rfl, last (u 2) (hu 2) (run 2)⟩

/-- **Six seeds bring back one token.** There are a kernel on three tokens and a failed run of three
steps whose last token `0` has probability `1 / 6`. A sampler lists the pieces of the tokens in the
order `e 0, e 1, e 2` and returns the token whose piece contains the seed. For every order it takes
six seeds on average to bring back the last token. Replay the change of the first step and the
change of the second step on the kept seeds. In the order `0, 1, 2` the second change always saves
the run and the first one never does. In the order `1, 0, 2` it is the other way round. -/
theorem threeSeeds :
    ∃ (K : TokenKernel (Fin 3)) (g : List (Fin 3) → ℝ) (s : Fin 3 → Fin 3),
      IsRowStochastic K ∧ (∀ r, 0 < K (before [] s r) (s r)) ∧ (∀ h, g h = 0 ∨ g h = 1) ∧
      g (List.ofFn s) = 0 ∧ (0 : Fin 3) ≠ s 0 ∧ (0 : Fin 3) ≠ s 1 ∧ s 2 = 0 ∧
      K (before [] s 2) 0 = 1 / 6 ∧
      ∀ (e : Equiv.Perm (Fin 3)) {f : List (Fin 3) → ℝ → Fin 3},
        f = (fun h z => e (inverseCDF (K h ∘ e) z)) →
        IsSampler K 3 uniformRank f ∧
        ∫ ω, ((firstFit f s ω 2 : ℝ) + 1) ∂tapeLaw (freshNoise uniformRank) 3 = 6 ∧
        (e = 1 → ∀ᵐ ω ∂tapeLaw (freshNoise uniformRank) 3,
          g (List.ofFn (rollout (changed f 0 0) [] 3 (kept f s ω))) = 0 ∧
            g (List.ofFn (rollout (changed f 1 0) [] 3 (kept f s ω))) = 1) ∧
        (e = Equiv.swap 0 1 → ∀ᵐ ω ∂tapeLaw (freshNoise uniformRank) 3,
          g (List.ofFn (rollout (changed f 0 0) [] 3 (kept f s ω))) = 1 ∧
            g (List.ofFn (rollout (changed f 1 0) [] 3 (kept f s ω))) = 0) := by
  have sixth : law (before [] ![1, 1, 0] 2) 0 = 1 / 6 := by simp [law, before]
  refine ⟨law, success, ![1, 1, 0], law_rows, law_pos, fun h => ?_, by simp [success], by decide,
    by decide, rfl, sixth, ?_⟩
  · unfold success
    split <;> simp
  rintro e f rfl
  refine ⟨isSampler_pieces e, ?_, ?_, ?_⟩
  · have mean := meanDraws law_pos (isSampler_pieces e) {2}
    simp only [Finset.sum_singleton] at mean
    refine mean.trans ?_
    change 1 / law (before [] ![1, 1, 0] 2) 0 = 6
    rw [sixth]
    norm_num
  · rintro rfl
    filter_upwards [copies_agree 1 0 fun z hz token => by
      rw [pieces_eq_iff _ _ hz] at token ⊢
      simpa [inverseCell, cumulative, Fin.sum_univ_three, law, pull_end] using token] with ω h
    rw [h.1, h.2]
    simp [success]
  · rintro rfl
    have swap_two : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
    filter_upwards [copies_agree (Equiv.swap 0 1) 2 fun z hz token => by
      rw [pieces_eq_iff _ _ hz] at token ⊢
      simp [inverseCell, cumulative, Fin.sum_univ_three, law, swap_two] at token ⊢
      constructor <;> linarith [hz.2]] with ω h
    rw [h.1, h.2]
    simp [success]

end WhichStep.Replay.Examples
