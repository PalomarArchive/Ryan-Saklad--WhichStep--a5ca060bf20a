module

public import WhichStep.Replay.BlameCorollaries
public import WhichStep.Replay.OrderedChances
public import WhichStep.Replay.TwoChangesAttained

/-! # Two changes in one run: a better chance stays a better chance

A run is replayed twice on its own noise, with the token `a` at step `t` and with the token `a'` at
step `t'`, where `t ≤ t'`. The question is that the first replay fails and the second succeeds. If
the chance of success orders the histories after each change from the third token after step `t`
on, the two ends of the recursion and all values between them occur, for any number of later steps
(`twoChangesRangeOfOrderedChances`).

Given the run, a later step of a replay may draw from any part of its law whose mass is the
probability that the step gave to the token of the run. At the lower end the first replay draws
from the part with the best chances of success, the second from the part with the worst, and both
read the same uniform number. At the upper end the first replay takes the worst part, with the
worst tokens for the least numbers, and the second takes the best part. Each of these rules is
best for all pairs of histories at once. While the second replay still repeats the run, it has one
history of each length, so nothing has to be ordered there.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Bounds (rowEnvelope)
open Basic.Decision (isProbVec_single)
open Basic.Probability (IsProbVec IsRowStochastic)
open Basic.Sequence (TokenKernel before)

universe u

variable {V : Type u} {K : TokenKernel V} {T : ℕ} {s : Fin T → V} {t : Fin T} {a : V}

/-- The histories that can be reached in the replay with `a` at step `t`. Up to step `t` they are
the histories of the run, followed by `a`. After step `t` every token is possible for the
kernel. -/
def reachedInReplay (K : TokenKernel V) (s : Fin T → V) (t : Fin T) (a : V) : Set (List V) :=
  {g | OnReplay s t a g ∧ (t.val < g.length → Reaches K (before [] s t ++ [a]) g)}

/-- The mass of the part of its law that a step of the replay may draw from: everything up to
step `t`, and later the probability that the step gave to the token of the run. -/
noncomputable def replayPart (K : TokenKernel V) (s : Fin T → V) (t : Fin T) (n : ℕ) : ℝ :=
  if n ≤ t then 1 else taken K s n

/-- In a run of positive probability the part has a positive mass. -/
theorem replayPart_pos (pos : ∀ r, 0 < K (before [] s r) (s r)) (n : ℕ) :
    0 < replayPart K s t n := by
  unfold replayPart
  split
  · exact one_pos
  · exact taken_pos pos n

variable [Fintype V]

/-- The part has a mass of at most one. -/
theorem replayPart_le_one (hK : IsRowStochastic K) (n : ℕ) : replayPart K s t n ≤ 1 := by
  unfold replayPart
  split
  · exact le_rfl
  · exact taken_le_one hK s n

variable [DecidableEq V]

/-- The law that a step of the replay takes its part from: one token up to step `t`, and later the
law of the kernel. -/
noncomputable def replayLaw (K : TokenKernel V) (s : Fin T → V) (t : Fin T) (a : V) (g : List V) :
    V → ℝ :=
  if hr : g.length < t then Pi.single (s ⟨g.length, hr.trans t.isLt⟩) 1
  else if g.length = t then Pi.single a 1 else K g

/-- The law is a probability vector. -/
theorem isProbVec_replayLaw (hK : IsRowStochastic K) (g : List V) :
    IsProbVec (replayLaw K s t a g) := by
  unfold replayLaw
  split
  · exact isProbVec_single _
  · split
    · exact isProbVec_single _
    · exact hK g

omit [Fintype V] in
/-- After step `t` the law is the law of the kernel. -/
theorem replayLaw_of_lt {g : List V} (lt : t.val < g.length) : replayLaw K s t a g = K g := by
  rw [replayLaw, dite_eq_right (by omega), ite_eq_right (by omega)]

/-- The laws that a step of the replay can have are the parts of one law. -/
theorem replayRows_eq_rowEnvelope (g : List V) :
    replayRows K s t a g = rowEnvelope (replayLaw K s t a g) (replayPart K s t g.length) := by
  by_cases lt : g.length < t
  · rw [replayRows, dite_eq_left lt, replayLaw, dite_eq_left lt, replayPart, ite_eq_left lt.le,
      rowEnvelope_one (isProbVec_single _)]
  · by_cases eq : g.length = t
    · rw [replayRows, dite_eq_right lt, ite_eq_left eq, replayLaw, dite_eq_right lt,
        ite_eq_left eq, replayPart, ite_eq_left eq.le, rowEnvelope_one (isProbVec_single _)]
    · rw [replayRows, dite_eq_right lt, ite_eq_right eq, replayLaw, dite_eq_right lt,
        ite_eq_right eq, replayPart, ite_eq_right (by omega)]

/-- An allowed token leads to a history that can be reached. -/
private theorem reachedInReplay_next (hK : IsRowStochastic K) {g : List V}
    (hg : g ∈ reachedInReplay K s t a) {b : V} (hb : replayLaw K s t a g b ≠ 0) :
    g ++ [b] ∈ reachedInReplay K s t a := by
  have on : OnReplay s t a (g ++ [b]) := by
    by_cases le : g.length ≤ t
    · refine hg.1.next (K := K) (p := replayLaw K s t a g) ?_ hb
      rw [replayRows_eq_rowEnvelope, replayPart, ite_eq_left le,
        rowEnvelope_one (isProbVec_replayLaw hK g)]
      exact mem_singleton _
    · exact .inr ((hg.1.changed_prefix (not_le.mp le)).trans (List.prefix_append _ _))
  refine ⟨on, fun lt => ?_⟩
  by_cases after : t.val < g.length
  · rw [replayLaw_of_lt after] at hb
    exact (hg.2 after).next_of_ne_zero hK hb
  · rw [← (on.changed_prefix lt).eq_of_length (by
      simp only [List.length_append, List.length_singleton, length_before_nil] at lt ⊢
      omega)]
    exact .start

/-- Ordered chances after the change are ordered chances in the replay: up to step `t` the replay
has one history of each length. -/
private theorem orderedBy_replay {g : List V → ℝ} {q : ℕ}
    (order : OrderedChances K g T {w | Reaches K (before [] s t ++ [a]) w} q) :
    OrderedBy (replayLaw K s t a) (chance K g T) (reachedInReplay K s t a) q T := by
  intro w hw k hk len hq hN le z
  by_cases after : t.val < w.length
  · rw [replayLaw_of_lt after, replayLaw_of_lt (len ▸ after)]
    exact orderedChances_iff.mp order w (hw.2 after) k (hk.2 (len ▸ after)) len hq hN le z
  · obtain rfl : w = k := (hw.1.eq_before ⟨w.length, hN⟩ rfl (not_lt.mp after)).trans
      (hk.1.eq_before ⟨w.length, hN⟩ len.symm (not_lt.mp after)).symm
    exact le_rfl

/-- **Two changes in one run, any number of steps.** Fix a row-stochastic kernel, a run of positive
probability and an outcome with the values `0` and `1`. Take two different changes, each to a
token that the run does not have, the first at step `t` and the second at the same step or later.
If the chance of success orders the histories after each change from the third token after step `t`
on, then every number between `pairLow` and `pairHigh` is the chance, given the run, that the
first replay fails and the second succeeds, under some sampler with this kernel. For at most three
steps after step `t` the condition always holds (`orderedChances_last`). -/
theorem twoChangesRangeOfOrderedChances : TwoChangesRangeOfOrderedChances.{u} := by
  intro V _ _ K hK g hg T s pos t t' a a' ha ha' ne le order order' r hr
  have rows := hasBestLaws_replayRows hK pos t a
  have rows' := hasBestLaws_replayRows hK pos t' a'
  have start (t : Fin T) (a : V) : [] ∈ reachedInReplay K s t a :=
    ⟨.inl List.nil_prefix, fun lt => absurd lt (Nat.not_lt_zero _)⟩
  have closed (t : Fin T) (a : V) : ∀ w ∈ reachedInReplay K s t a, ∀ p ∈ replayRows K s t a w,
      ∀ b, p b ≠ 0 → w ++ [b] ∈ reachedInReplay K s t a := by
    intro w hw p hp b hb
    refine reachedInReplay_next hK hw fun zero => hb ?_
    rw [replayRows_eq_rowEnvelope] at hp
    have h := hp.1 b
    rw [zero, zero_div] at h
    exact le_antisymm h.2 h.1
  obtain ⟨⟨e, e', he, he', low⟩, d, d', hd, hd', high⟩ := exists_ranking_of_orderedBy
    (isProbVec_replayLaw hK) (isProbVec_replayLaw hK) (replayPart_pos pos) (replayPart_pos pos)
    (replayPart_le_one hK) (replayPart_le_one hK) (replayRows_eq_rowEnvelope)
    (replayRows_eq_rowEnvelope) (fun w hw b hb => reachedInReplay_next hK hw hb)
    (fun w hw b hb => reachedInReplay_next hK hw hb)
    (fun w => by rcases hg w with e | e <;> rw [e] <;> norm_num)
    (fun w hw => chance_of_length_eq hw) (orderedBy_replay order) (orderedBy_replay order')
  obtain ⟨U₀, _, μ₀, f₀, _, sampler₀, low⟩ := exists_sampler_of_ranked_steps hK pos ha ha' ne le
    (v := pairLow (replayRows K s t a) (replayRows K s t' a') (rescues g))
    (start t a) (start t' a') (fun _ hg => hg.1) (fun _ hg => hg.1) (closed t a) (closed t' a')
    (fun n g₁ g₂ => exists_coupling_pairLow (isCompact_replayRows K s t a g₁)
      (isCompact_replayRows K s t' a' g₂) (replayRows_nonempty hK pos t a g₁)
      (replayRows_nonempty hK pos t' a' g₂) (rows g₁).prob (rows' g₂).prob _ n)
    ⟨e, e', he, he', fun n w hw w' hw' late l l' => low n w hw w' hw' l l' (by omega)⟩
  obtain ⟨U₁, _, μ₁, f₁, _, sampler₁, high⟩ := exists_sampler_of_ranked_steps hK pos ha ha' ne le
    (v := pairHigh (replayRows K s t a) (replayRows K s t' a') (rescues g))
    (start t a) (start t' a') (fun _ hg => hg.1) (fun _ hg => hg.1) (closed t a) (closed t' a')
    (fun n g₁ g₂ => exists_coupling_pairHigh (isCompact_replayRows K s t a g₁)
      (isCompact_replayRows K s t' a' g₂) (replayRows_nonempty hK pos t a g₁)
      (replayRows_nonempty hK pos t' a' g₂) (rows g₁).prob (rows' g₂).prob _ n)
    ⟨d, d', hd, hd', fun n w hw w' hw' late l l' => high n w hw w' hw' l l' (by omega)⟩
  exact exists_sampler_between_replays sampler₀ sampler₁ (rescues g) t a t' a' (by
    rwa [show pairBlame μ₀ f₀ (rescues g) s t a t' a' = _ from low,
      show pairBlame μ₁ f₁ (rescues g) s t a t' a' = _ from high])

end WhichStep.Replay
