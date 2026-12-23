module

public import WhichStep.Joint.BackwardPassStatement

/-! # Minimizing every entry on its own

The pass for the minimum keeps several vectors. It is tempting to keep only one, with the smallest
value of every entry (`separateVector`). This gives a lower bound for the probability that a group
passes. The bound is not exact in general: laws of the later rows that are best for one set of
histories need not be best for another. The smallest entries let the later laws depend on the
earlier answers, and independent steps do not allow that.

The example has five steps, the tokens `0` to `3`, the recorded run `00000`, and edits at the first
step only. There is a fair trial at the fourth step and another one at the fifth. A mark decides
which of them count: `1` the first, `2` the second, `3` both, and `0` none. An edit wins if a trial
that counts gives `1`.

* After the first token `1` the third token is the mark, `0` or `3`.
* After the first token `2` the third token is the mark, `1` or `2`.
* After the first token `3` the second token is the mark, `1` or `2`.

All choices are fair. Let `k` be the mark after `3`. It is best to join the mark `0` after `1` with
the mark `k` after `2`. Then only one trial counts with probability `1 / 2`, and the edit wins with
probability `5 / 8`. But the marks after `1` and `2` are drawn at the third step, independently of
`k`, and no single law joins `0` with both values of `k`. So the smallest probability is `11 / 16`.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Replay

/-- **Minimize every entry on its own.** Before each step take, separately for every set of
histories, the smallest value of the update over all possible laws of the row. -/
noncomputable def separateVector {V : Type} [Fintype V] {T : ℕ} (K : TokenKernel V)
    (s : Fin T → V) (g : List V → Bool) (D : Finset (Fin T)) (n : ℕ) : StartVector V n :=
  if lt : n < T then fun B =>
    sInf {p | ∃ q, PosteriorRow K s ⟨n, lt⟩ q ∧
      stepBack s D ⟨n, lt⟩ q (separateVector K s g D (n + 1)) B = p}
  else gradeVector g n
termination_by T - n

/-- One can start at some history of `B` and finish with a success. Every step of `D` may take any
token, and every other step takes the recorded or the natural token. -/
def FromSome {V : Type} {T : ℕ} (s : Fin T → V) (g : List V → Bool) (D : Finset (Fin T)) {n : ℕ}
    (B : Finset (Fin n → V)) (u : List V → V) : Prop :=
  ∃ x ∈ B, Play u s g D (T - n) (List.ofFn x) D.card

namespace TwoMarks

/-- The recorded run `00000`. -/
def zeros : Fin 5 → Fin 4 := fun _ => 0

/-- The first of the two answers to a history. -/
def low (h : List (Fin 4)) : Fin 4 := if h = [3] ∨ h = [2, 0] then 1 else 0

/-- The second of the two answers to a history. After most histories it equals the first. The
trials follow every edited first token. -/
def high (h : List (Fin 4)) : Fin 4 :=
  if h = [3] ∨ h = [2, 0] then 2
  else if h = [1, 0] then 3
  else if 3 ≤ h.length ∧ h.headD 0 ≠ 0 then 1
  else 0

/-- Each of the two answers has probability `1 / 2`. If they are equal, the answer is certain. -/
noncomputable def agent : TokenKernel (Fin 4) := fun h a =>
  (if low h = a then 1 / 2 else 0) + if high h = a then 1 / 2 else 0

/-- The mark of a history: the second token plus the third one. One of the two is `0`. -/
def mark (h : List (Fin 4)) : Fin 4 := h.getD 1 0 + h.getD 2 0

/-- The marks for which the trial at the fourth step counts. -/
def firstCounts (m : Fin 4) : Bool := m == 1 || m == 3

/-- The marks for which the trial at the fifth step counts. -/
def secondCounts (m : Fin 4) : Bool := m == 2 || m == 3

/-- A history wins if a trial that counts gives `1`. -/
def wins (h : List (Fin 4)) : Bool :=
  (firstCounts (mark h) && h.getD 3 0 == 1) || (secondCounts (mark h) && h.getD 4 0 == 1)

/-- The group that consists of the first step. -/
abbrev first : Finset (Fin 5) := {0}

/-- The answers to the first token, if the answer to `3` is `k` and all others are `0`. -/
def marked (k : Fin 4) : StepRow (Fin 4) (1 : Fin 5) := fun x => if List.ofFn x = [3] then k else 0

/-- The set of histories before the third step, if the answer to `3` is `k`. -/
noncomputable def starts (k : Fin 4) : Finset (Fin 2 → Fin 4) :=
  nextStarts zeros first 1 (marked k) Finset.univ

end TwoMarks

open TwoMarks in
/-- **Minimizing every entry on its own gives a lower bound that can be too small.**

* For every agent the entry at the empty history is at most the conditional probability that `D`
  passes, for every sampler with independent steps.
* In the example take the histories before the third step if the answer to `3` is `1`, and the ones
  if it is `2`. For each of the two sets the smallest probability of a success is `5 / 8`. But for
  every sampler with independent steps the two probabilities add up to at least `11 / 8`. So no
  sampler is best for both sets.
* Minimizing every entry on its own gives `5 / 8`. The smallest conditional probability that the
  first step passes is `11 / 16`. -/
def SeparateMinima : Prop :=
  (∀ {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V}, IsRowStochastic K →
    ∀ {s : Fin T → V}, Observed K s → ∀ {g : List V → Bool}, g (List.ofFn s) = false →
    ∀ (D : Finset (Fin T)), ∀ p ∈ attainable K s (Pass g D),
      separateVector K s g D 0 {Fin.elim0} ≤ p) ∧
  (IsRowStochastic agent ∧ Observed agent zeros ∧ wins (List.ofFn zeros) = false) ∧
  (∀ k : Fin 4, k = 1 ∨ k = 2 →
    IsLeast (attainable agent zeros (FromSome zeros wins first (starts k))) (5 / 8)) ∧
  (∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : List (Fin 4) → Ω → Fin 4}, IsSampler agent 5 μ f →
      11 / 8 ≤ onRun μ f zeros (FromSome zeros wins first (starts 1)) +
        onRun μ f zeros (FromSome zeros wins first (starts 2))) ∧
  separateVector agent zeros wins first 0 {Fin.elim0} = 5 / 8 ∧
  IsLeast (attainable agent zeros (Pass wins first)) (11 / 16)

end WhichStep.Joint
