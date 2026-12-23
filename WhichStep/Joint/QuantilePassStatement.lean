module

public import WhichStep.Joint.RowLawStatement

/-! # The smallest probability when at most two steps can vary

A step outside the group `D` can vary if one of its answers, after some history other than the
recorded one, is not certain. If at most one step can vary, the cheap recursion `passBound` gives
the smallest probability that `D` passes. If two steps can vary, the smallest probability is an
integral of a maximum of quantile functions, one for each history that can be reached before the
first of the two steps.

* `Varies`: the steps that can vary.
* `allStarts`: the histories that can be reached from the empty history.
* `answerScore`: the value of an answer, if the recorded token may be used instead.
* `scoreQuantile`, `rowQuantile`: the quantile function of the score of an answer under the lowest
  part of its law. `LowestPart` says what this part is and why its quantiles are those of the whole
  law at smaller levels.
* `quantileValue`: the integral.
* `QuantilePass`: the smallest probability in these cases.
* `ThreeSteps`: the smallest probability for every group in a run of three steps.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Basic.Bounds

variable {V : Type} {T : ℕ}

/-- Step `r` can vary: it is not in `D`, and after some history of its length other than the
recorded one, two different answers have positive probability. -/
def Varies (K : TokenKernel V) (s : Fin T → V) (D : Finset (Fin T)) (r : Fin T) : Prop :=
  r ∉ D ∧ ∃ h : List V, h.length = r.val ∧ h ≠ before [] s r ∧
    ∃ a b, a ≠ b ∧ 0 < K h a ∧ 0 < K h b

variable [Fintype V]

open Classical in
/-- The histories of length `n` that can be reached. On the way every step of `D` takes any token,
and every other step takes its recorded token or an answer that is possible after the recorded
run. -/
noncomputable def allStarts (K : TokenKernel V) (s : Fin T → V) (D : Finset (Fin T)) (n : ℕ) :
    Finset (Fin n → V) :=
  Finset.univ.filter fun x => ∀ (i : Fin T) (lt : i.val < n),
    i ∈ D ∨ x ⟨i, lt⟩ = s i ∨ Allowed K s ((List.ofFn x).take i) (x ⟨i, lt⟩)

/-- The recorded history can be reached. -/
theorem past_mem_allStarts (K : TokenKernel V) (s : Fin T → V) (D : Finset (Fin T)) (r : Fin T) :
    past s r ∈ allStarts K s D r := by
  simp [allStarts, past]

/-- The quantile of the score at the level `y`, for `0 < y ≤ 1`: the smallest number `x` such that
the answers with score at most `x` have at least the total probability `y`. -/
noncomputable def scoreQuantile (p score : V → ℝ) (y : ℝ) : ℝ :=
  sInf {x | y ≤ ∑ b with score b ≤ x, p b}

/-- **The lowest part of a law.** Take the answers with the lowest scores until their total mass is
`α`, split an answer if needed, and divide by `α`. This gives a law `e` with `e b ≤ p b / α` for
every answer `b`.

* If the scores up to `x` have the total mass `P` under `p`, then they have the mass `min 1 (P / α)`
  under `e`.
* The quantile of the score under `e` at the level `t` is the quantile under `p` at the level
  `α * t`.
* The mean of the score under `e` is `lowerTail`, the smallest mean under all laws with these
  caps. -/
def LowestPart : Prop :=
  ∀ {V : Type} [Fintype V] {p : V → ℝ}, IsProbVec p → ∀ {α : ℝ}, 0 < α → α ≤ 1 →
  ∀ score : V → ℝ, ∃ e ∈ rowEnvelope p α,
    (∀ x, ∑ b with score b ≤ x, e b = min 1 ((∑ b with score b ≤ x, p b) / α)) ∧
    (∀ t ∈ Set.Ioc (0 : ℝ) 1, scoreQuantile e score t = scoreQuantile p score (α * t)) ∧
    ∑ b, e b * score b = lowerTail p α score

open Classical in
/-- The quantile function of the score of the answer to the history `x` at step `r`, under the part
of its law with the lowest scores and mass `α`, where `α` is the probability of the recorded token.
Its value at `t` is the quantile of the whole law at `α * t`. The answer to the recorded history is
the recorded token. -/
noncomputable def rowQuantile (K : TokenKernel V) (s : Fin T → V) (r : Fin T)
    (score : (Fin r → V) → V → ℝ) (x : Fin r → V) (t : ℝ) : ℝ :=
  if x = past s r then score x (s r)
  else scoreQuantile (K (List.ofFn x)) (score x) (K (before [] s r) (s r) * t)

variable [Nonempty V]

/-- The value of the answer `b` to the history `x` at step `r`: the better of the bounds after the
recorded token and after `b`. -/
noncomputable def answerScore (K : TokenKernel V) (s : Fin T → V) (g : List V → Bool)
    (D : Finset (Fin T)) (r : Fin T) (x : Fin r → V) (b : V) : ℝ :=
  max (passBound K s g D (T - (r + 1)) (List.ofFn x ++ [s r]))
    (passBound K s g D (T - (r + 1)) (List.ofFn x ++ [b]))

/-- The integral over `t` from zero to one of the largest quantile at `t` among the histories that
can be reached before step `r`. -/
noncomputable def quantileValue (K : TokenKernel V) (s : Fin T → V) (g : List V → Bool)
    (D : Finset (Fin T)) (r : Fin T) : ℝ :=
  ∫ t in (0 : ℝ)..1, (allStarts K s D r).sup' ⟨_, past_mem_allStarts K s D r⟩ fun x =>
    rowQuantile K s r (answerScore K s g D r) x t

/-- **The smallest probability when at most two steps can vary.** Let the recorded run have positive
probability and fail. The probabilities are those that `D` passes given the run, over all samplers
with independent steps.

* If at most one step can vary, the smallest one is `passBound`.
* If exactly two steps can vary and `r` is the first of them, the smallest one is `quantileValue` at
  `r`.
* The same formula holds at every step `r` outside `D`, whether it can vary or not, if no step
  before `r` and at most one step after `r` can vary. -/
def QuantilePass : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V}, IsRowStochastic K →
  ∀ {s : Fin T → V}, Observed K s → ∀ {g : List V → Bool}, g (List.ofFn s) = false →
  ∀ D : Finset (Fin T),
    ((∀ i j, Varies K s D i → Varies K s D j → i = j) →
      IsLeast (attainable K s (Pass g D)) (passBound K s g D T [])) ∧
    (∀ r r', r < r' → (∀ i, Varies K s D i ↔ i = r ∨ i = r') →
      IsLeast (attainable K s (Pass g D)) (quantileValue K s g D r)) ∧
    ∀ r, r ∉ D → (∀ i < r, ¬ Varies K s D i) →
      (∀ i j, r < i → r < j → Varies K s D i → Varies K s D j → i = j) →
      IsLeast (attainable K s (Pass g D)) (quantileValue K s g D r)

open Classical in
/-- **Runs of three steps.** The first step cannot vary, since the empty history is a recorded one.
So at most two steps can vary, and for every group the smallest probability is given by one of the
two formulas: `passBound` if the second step is in the group, and `quantileValue` at the second step
otherwise. -/
def ThreeSteps : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {K : TokenKernel V}, IsRowStochastic K →
  ∀ {s : Fin 3 → V}, Observed K s → ∀ {g : List V → Bool}, g (List.ofFn s) = false →
  ∀ D : Finset (Fin 3),
    (Finset.univ.filter (Varies K s D)).card ≤ 2 ∧
    IsLeast (attainable K s (Pass g D))
      (if 1 ∈ D then passBound K s g D 3 [] else quantileValue K s g D 1)

end WhichStep.Joint
