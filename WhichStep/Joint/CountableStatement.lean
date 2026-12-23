module

public import WhichStep.Joint.NessRateStatement
public import WhichStep.Replay.LinkedNoises

/-! # Certainty with countably many tokens

The run is finite and the alphabet is countable. The finite test `Force` asks for one changed
token after which success is certain. With infinitely many tokens it is too strict. Each single
change can fail with positive probability while it is almost sure that one of them works.

A number replaces the mark. `bestChance` is computed backward from the grade. It takes the best
of holding the recorded token, paying for any token, and averaging over the natural answers. The
average uses the rows of the kernel, except that a prefix of the recorded run is answered by the
recorded token.

* `CountableCertainty`: some subset of the group within the budget passes almost surely given the
  run exactly if this number is one. This holds for independent noises and for all noises that
  satisfy the chain condition. If the number is smaller, one sampler with independent steps leaves
  a stated positive chance that no such subset passes. The test for a positive chance of a pass is
  `Can`, as for a finite alphabet.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence
open Replay

variable {V : Type} {T : ℕ}

/-- Every row of the kernel is a probability law on a countable alphabet. -/
structure CountableRows (K : TokenKernel V) : Prop where
  nonneg : ∀ h a, 0 ≤ K h a
  total : ∀ h, HasSum (K h) 1

open Classical in
/-- The law of the answer of step `i` to the history `h` in the auxiliary experiment. If `h` is
the recorded prefix, the recorded token has probability one. Any other history keeps its row. -/
noncomputable def pinnedRow (K : TokenKernel V) (s : Fin T → V) (i : Fin T) (h : List V)
    (b : V) : ℝ :=
  if h = before [] s i then if b = s i then 1 else 0 else K h b

open Classical in
/-- The value `R_D(h, k)` with `n` steps left after the history `h` and `k` paid edits left in the
group `D`. A complete history has its grade. Before step `r` the value is the greatest of
the value after the recorded token, the supremum over all tokens after paying for one edit, and
the mean over the answers of the auxiliary experiment. The supremum is left out if `r` is not in
`D` or no edit is left. -/
noncomputable def bestChance (K : TokenKernel V) (s : Fin T → V) (g : List V → Bool)
    (D : Finset (Fin T)) : ℕ → List V → ℕ → ℝ
  | 0, h, _ => if g h then 1 else 0
  | n + 1, h, k =>
    if lt : h.length < T then
      let r : Fin T := ⟨h.length, lt⟩
      let hold := bestChance K s g D n (h ++ [s r]) k
      let mean := ∑' b, pinnedRow K s r h b * bestChance K s g D n (h ++ [b]) k
      if r ∈ D ∧ 0 < k then
        max (max hold (⨆ a, bestChance K s g D n (h ++ [a]) (k - 1))) mean
      else max hold mean
    else 0

variable [Inhabited V]

/-- Conditional certainty given the run under every sampler that satisfies the chain condition.
The noises of the steps have any joint law `P`. Along every chain of nested histories the
answers are independent and have the laws of the kernel. -/
def ChainSure (K : TokenKernel V) (s : Fin T → V) (E : (List V → V) → Prop) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure (Fin T → Ω)} [IsProbabilityMeasure P]
    {f : List V → Ω → V}, LooksRight K 0 P f →
      ∀ᵐ w ∂ProbabilityTheory.cond P {w | rollout f [] T w = s}, E (response f w)

/-- Positive conditional probability given the run for at least one sampler that satisfies the
chain condition. -/
def ChainPossible (K : TokenKernel V) (s : Fin T → V) (E : (List V → V) → Prop) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure (Fin T → Ω)) (f : List V → Ω → V),
    IsProbabilityMeasure P ∧ LooksRight K 0 P f ∧
    0 < ProbabilityTheory.cond P {w | rollout f [] T w = s} {w | E (response f w)}

/-- **Certainty with countably many tokens.** Let every row of the kernel be a law on a countable
alphabet. Let the recorded run have positive probability and fail. Take a group `D` and a budget
`k`, and let `R` be the value `bestChance` before the first step.

* A subset of `D` of at most `k` steps passes the modified test almost surely given the run, under
  every sampler with independent steps, exactly if `R = 1`.
* The same holds for all samplers that satisfy the chain condition.
* If `δ = 1 - R` is positive, some sampler with independent steps leaves no such subset with
  conditional probability at least `∏ r, min 1 (δ / (T * α r))`. Here `α r` is the probability of
  the recorded token at step `r`.
* Such a subset has positive conditional probability for some sampler exactly if the test `Can`
  succeeds. Both classes of samplers give the same answer. -/
def CountableCertainty : Prop :=
  ∀ {V : Type} [Countable V] [Inhabited V] {T : ℕ} {K : TokenKernel V}, CountableRows K →
  ∀ {s : Fin T → V}, Observed K s → ∀ {g : List V → Bool}, g (List.ofFn s) = false →
  ∀ (D : Finset (Fin T)) (k : ℕ),
    (Sure K s (Within g D k) ↔ bestChance K s g D T [] k = 1) ∧
    (ChainSure K s (Within g D k) ↔ bestChance K s g D T [] k = 1) ∧
    (∀ δ : ℝ, δ = 1 - bestChance K s g D T [] k → 0 < δ →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (f : List V → Ω → V),
        IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧
          ∏ r : Fin T, min 1 (δ / (T * K (before [] s r) (s r))) ≤
            onRun μ f s fun u => ¬ Within g D k u) ∧
    (PossibleOnRun K s (Within g D k) ↔ Can K s g D T [] k) ∧
    (ChainPossible K s (Within g D k) ↔ Can K s g D T [] k)

end WhichStep.Joint
