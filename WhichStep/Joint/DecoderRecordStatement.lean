module

public import WhichStep.Joint.FrequencyGapStatement
public import WhichStep.Joint.LinkedPathsStatement

/-! # One failed record of a pretrained decoder

Pythia-14M continues `6 5 4` by three of the numbers `3`, `2`, `1` and `0`. A run succeeds if its
numbers keep falling. After every history the two most likely tokens are kept, and their
probabilities are rounded to millionths. The record `0 0 0` fails.

* `falling`: the success test.
* `publishedRow`: the 21 rounded rows in millionths, and `published`: the kernel with these rows.
* `RecordedRows`: the six entries that matter for the first step of this record.
* `DecoderRecord`: how seldom the first step can be blamed. The answer is `64708 / 363361` for
  samplers with independent steps, and zero for linked samplers.

The 21 rows here give the probabilities for this prompt after the truncation and rounding
described in the paper. The Lean proof takes these rows as data. The separate numerical
programs check the underlying logits against the model weights.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability
open Structural

namespace CountDown

/-- The recorded run `0 0 0`. -/
def record : Fin 3 → Fin 4 := fun _ => 0

/-- The group that consists of the first step alone. -/
abbrev start : Finset (Fin 3) := {0}

/-- A run succeeds if each of its numbers is smaller than the one before. The first number is
always smaller than the `4` of the prompt. -/
def falling : List (Fin 4) → Bool
  | [a, b, c] => decide (b < a) && decide (c < b)
  | _ => false

/-- The published rows after `6 5 4`, in millionths. A row lists the tokens `0`, `1`, `2`, `3`. The
value at histories of three or more tokens plays no role. -/
def publishedRow : List (Fin 4) → Fin 4 → ℕ
  | [] => ![597372, 0, 402628, 0]
  | [0] => ![726722, 273278, 0, 0]
  | [1] => ![607043, 392957, 0, 0]
  | [2] => ![597306, 402694, 0, 0]
  | [3] => ![633805, 0, 366195, 0]
  | [0, 0] => ![783432, 216568, 0, 0]
  | [0, 1] => ![694314, 305686, 0, 0]
  | [0, 2] => ![693173, 306827, 0, 0]
  | [0, 3] => ![717623, 282377, 0, 0]
  | [1, 0] => ![855421, 144579, 0, 0]
  | [1, 1] => ![641514, 358486, 0, 0]
  | [1, 2] => ![449451, 550549, 0, 0]
  | [1, 3] => ![504710, 495290, 0, 0]
  | [2, 0] => ![695296, 304704, 0, 0]
  | [2, 1] => ![578709, 421291, 0, 0]
  | [2, 2] => ![613040, 386960, 0, 0]
  | [2, 3] => ![651558, 348442, 0, 0]
  | [3, 0] => ![678355, 321645, 0, 0]
  | [3, 1] => ![539388, 460612, 0, 0]
  | [3, 2] => ![588562, 411438, 0, 0]
  | [3, 3] => ![624231, 375769, 0, 0]
  | _ => ![1000000, 0, 0, 0]

/-- The kernel with the published rows. -/
noncomputable def published : TokenKernel (Fin 4) := fun h a => publishedRow h a / 1000000

/-- The entries that matter if only the first token of the record `0 0 0` may be edited. -/
structure RecordedRows (K : TokenKernel (Fin 4)) : Prop where
  /-- The first recorded zero is possible. -/
  first : 0 < K [] 0
  /-- The probability of the second recorded zero. -/
  second : K [0] 0 = 0.726722
  /-- The probability of the third recorded zero. -/
  third : K [0, 0] 0 = 0.783432
  /-- After `3` the next number is `2` with this probability. -/
  two_after_three : K [3] 2 = 0.366195
  /-- After `3` the next number is never `1`. -/
  one_after_three : K [3] 1 = 0
  /-- After `2` the next number is `1` with this probability. -/
  one_after_two : K [2] 1 = 0.402694

end CountDown

open CountDown Linked

/-- **How seldom the first step can be blamed.** The published rows form a kernel, the record
`0 0 0` has positive probability, and the entries are those of `RecordedRows`. For every kernel with
these entries the following holds.

* The record fails. The first step passes exactly if `3` would be followed by `2`, or `2` by `1`.
* Over all samplers with independent steps, the least probability that the first step passes, given
  the record, is `(0.402694 + 0.726722 - 1) / 0.726722 = 64708 / 363361`, about `0.1781`. It is also
  the least probability that the first step is blamed, over these samplers and all refinements,
  under each of the three definitions.
* Under every linked sampler the last two zeros of the record have the joint mass
  `0.726722 * 0.783432`. This leaves more than `0.402694`, so both good answers fit beside them.
  Over all linked samplers both least probabilities are zero. -/
def DecoderRecord : Prop :=
  (IsRowStochastic published ∧ Observed published record ∧ RecordedRows published) ∧
  ((0.402694 + 0.726722 - 1) / 0.726722 = (64708 / 363361 : ℝ) ∧
    |(64708 / 363361 : ℝ) - 0.1781| < 0.00005) ∧
  ∀ {K : TokenKernel (Fin 4)}, IsRowStochastic K → RecordedRows K →
    falling (List.ofFn record) = false ∧
    (∀ u, Legal K record u → (Pass falling CountDown.start u ↔ u [3] = 2 ∨ u [2] = 1)) ∧
    IsLeast (attainable K record (Pass falling CountDown.start)) (64708 / 363361) ∧
    (recordMass K record [0] = 0.726722 * 0.783432 ∧ 0.402694 < 1 - recordMass K record [0]) ∧
    IsLeast (linkedValues K record (Pass falling CountDown.start)) 0 ∧
    ∀ v : Version,
      IsLeast (blameChances K record falling CountDown.start v) (64708 / 363361) ∧
      IsLeast (refinedValues K record falling fun N u => 0 ∈ members N v u) 0

end WhichStep.Joint
