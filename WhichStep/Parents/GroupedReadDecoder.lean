module

public import WhichStep.Parents.GroupedRead
public import WhichStep.Parents.ParentDecoderRun

/-! # Recovering pivotal switches from incomplete and misreported decoder replays

A single decoding tape is held fixed across the available settings. Errors may replace
arbitrary recorded decisions. The underlying run must use the same tape on every replay.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset Basic.Transformer

open Classical in
/-- One rule for all runs, checkpoints, prompts, tools and tapes. If at most `r` switches
are pivotal on this tape, the rule finds exactly those switches despite unavailable settings
and wrong answers. This is a statement about the given tape, even if its probability is zero. -/
theorem switches_of_missing {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (Y : Type*) [DecidableEq Y] {r e : ℕ} (rows : J → I → Bool)
    (small : 2 * e + #(univ \ univ.image rows) < 2 ^ (Fintype.card I - r)) :
    ∃ decode : (J → Y) → Finset I,
      ∀ {V : Type*} [Fintype V] [DecidableEq V] {d h q f l : ℕ} {U B Q Ω : Type*}
      [MeasurableSpace Ω] (R : DecoderRun V d h q f l U B Q Ω)
      (s : U) (E : SwitchedLoop V I Y) (tape : Fin E.length → Ω),
      let S := univ.filter fun i => Pivotal (E.decision R s tape) i
      #S ≤ r → ∀ y, hammingDist y (E.decision R s tape ∘ rows) ≤ e → decode y = S := by
  obtain ⟨decode, ok⟩ := readCorrects_of_missing Y small
  refine ⟨decode, ?_⟩
  intro V _ _ d h q f l U B Q Ω _ R s E tape S size
  exact ok _ S size (fun i => by simp [S])

end WhichStep.Parents
