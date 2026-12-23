module

public import WhichStep.Joint.Statement
public import WhichStep.Replay.LinkedNoises

/-! # Blame and rescues when all steps may share randomness

Here the noises of all `T` steps have any joint law. The agent only has to look right, also when
tokens are overwritten: on every chain of histories, each one a beginning of the next, the answers
are independent and have the laws of the kernel. This is `LooksRight K 0 P f`, and such a sampler is
called *linked*. The noises of the steps before the change may depend on each other and on the later
ones, too.

`LinkedBlame` gives the exact ranges of two chances over all linked samplers. One is the chance that
a change of one step rescues a run that fails. The other is the blame of the step, given the whole
run.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence
open Basic.Probability (IsRowStochastic)
open Replay

namespace Linked

section Quantities

variable {V : Type} {T : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- **The blame of a step**, if the noises of the steps have the joint law `P`. It is the expected
outcome of the replay that has the token `a` at step `t` and keeps all noises, given that the run is
`s`. For independent noises this is `blame`. -/
noncomputable def linkedBlame (P : Measure (Fin T → Ω)) (f : List V → Ω → V) (g : List V → ℝ)
    (s : Fin T → V) (t : Fin T) (a : V) : ℝ :=
  ∫ u, g (List.ofFn (rollout (changed f t a) [] T u))
    ∂ProbabilityTheory.cond P {u | rollout f [] T u = s}

/-- **The chance of a rescue, given the run up to the change.** The run fails and its replay with
the token `a` at step `t` succeeds. It is given that the run has the tokens of `s` up to step
`t`. -/
noncomputable def linkedRescue (P : Measure (Fin T → Ω)) (f : List V → Ω → V) (g : List V → ℝ)
    (s : Fin T → V) (t : Fin T) (a : V) : ℝ :=
  ∫ u, rescues g (List.ofFn (rollout f [] T u)) (List.ofFn (rollout (changed f t a) [] T u))
    ∂ProbabilityTheory.cond P {u | ∀ r ≤ t, rollout f [] T u r = s r}

/-- **The chance of a rescue over the later noises alone.** One run goes on from the history that
`s` has after step `t`, and the other from the same history with `a` in place of `s t`. Both use the
noises of the later steps. Nothing is given about the noises up to step `t`. For independent noises
this is `pairMean`. -/
noncomputable def laterRescue (P : Measure (Fin T → Ω)) (f : List V → Ω → V) (g : List V → ℝ)
    (s : Fin T → V) (t : Fin T) (a : V) : ℝ :=
  let go (h : List V) (u : Fin T → Ω) : List V :=
    h ++ List.ofFn (rollout f h (T - (t + 1)) fun r => u ⟨t + 1 + r, by omega⟩)
  ∫ u, rescues g (go (before [] s t ++ [s t]) u) (go (before [] s t ++ [a]) u) ∂P

end Quantities

/-- The values that a quantity takes over all linked samplers with the kernel `K`. -/
def overLinked {V : Type} {T : ℕ} (K : TokenKernel V)
    (q : ∀ {Ω : Type} [MeasurableSpace Ω], Measure (Fin T → Ω) → (List V → Ω → V) → ℝ) : Set ℝ :=
  {p | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure (Fin T → Ω)) (f : List V → Ω → V),
    IsProbabilityMeasure P ∧ LooksRight K 0 P f ∧ q P f = p}

end Linked

open Linked

/-- **Linked noises in all steps.** Take a finite alphabet, a kernel, an outcome with the values `0`
and `1`, a run `s`, a step `t` and a token `a` other than `s t`. Let `stay` be the chance of success
after the history that the run has after step `t`, and `change` the one after the same history with
`a` in place of `s t`. Let `later` be the probability of the later tokens of the run. The sampler is
only known to be linked.

* The chance that the run fails and its replay succeeds, over the noises of the later steps, takes
  every value from `max 0 (change - stay)` to `min (1 - stay) change`, and no other.
* The same holds for this chance given the run up to step `t`, if this part of the run has positive
  probability.
* The blame takes every value from `max 0 (1 - (1 - change) / later)` to `min 1 (change / later)`,
  and no other, if the run has positive probability. -/
def LinkedBlame : Prop :=
  ∀ {V : Type} [Fintype V] {T : ℕ} {K : TokenKernel V}, IsRowStochastic K →
  ∀ {g : List V → ℝ}, (∀ h, g h = 0 ∨ g h = 1) →
  ∀ (s : Fin T → V) (t : Fin T) {a : V}, a ≠ s t →
    let stay := value K g (T - (t + 1)) (before [] s t ++ [s t])
    let change := value K g (T - (t + 1)) (before [] s t ++ [a])
    let later := ∏ r with t < r, K (before [] s r) (s r)
    overLinked K (fun P f => laterRescue P f g s t a) =
      Set.Icc (max 0 (change - stay)) (min (1 - stay) change) ∧
    ((∀ r ≤ t, 0 < K (before [] s r) (s r)) →
      overLinked K (fun P f => linkedRescue P f g s t a) =
        Set.Icc (max 0 (change - stay)) (min (1 - stay) change)) ∧
    (Observed K s →
      overLinked K (fun P f => linkedBlame P f g s t a) =
        Set.Icc (max 0 (1 - (1 - change) / later)) (min 1 (change / later)))

end WhichStep.Joint
