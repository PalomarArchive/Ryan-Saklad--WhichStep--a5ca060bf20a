module

public import WhichStep.Basic.Attention
public import WhichStep.Basic.Numerics
public import WhichStep.Basic.Optimization
public import WhichStep.Basic.Sequence
public import WhichStep.Basic.Truncation

/-! # A finite causal decoder with pre-normalization -/

@[expose] public section

section

/-! ## A finite pre-norm causal decoder language model

A shared matrix-parameterized block is evaluated at every position. Each
head has distinct query, key, value and output matrices. RoPE acts on the
projected queries and keys in pairs of real coordinates. The feed-forward
write is a bias-free SwiGLU. The same parameter tables evaluate every finite
context, with position indices starting at zero.

[Su et al., §3.2.2](https://arxiv.org/html/2104.09864v5#S3.SS2) ·
[Zhang and Sennrich, §3](https://arxiv.org/abs/1910.07467) ·
[Shazeer, §2](https://arxiv.org/pdf/2002.05202#page=2)
-/

namespace WhichStep.Basic.Transformer

open Architecture
open Attention.Analytic (preNormAttentionMLPLayer)
open Numerics (roFormerFrequency)
open scoped BigOperators RealInnerProductSpace

noncomputable section

/-- The residual coordinates of one token. -/
abbrev DecoderState (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Head coordinates are ordered by rotary plane and then by real coordinate. -/
abbrev DecoderHeadCoord (r : ℕ) := Fin r × Fin 2

abbrev DecoderHeadState (r : ℕ) := EuclideanSpace ℝ (DecoderHeadCoord r)

/-- Learned data of one shared residual block. All projections are bias-free. -/
structure CausalDecoderBlock (d h r f : ℕ) where
  attentionGain : Fin d → ℝ
  feedForwardGain : Fin d → ℝ
  query : Fin h → Matrix (DecoderHeadCoord r) (Fin d) ℝ
  key : Fin h → Matrix (DecoderHeadCoord r) (Fin d) ℝ
  value : Fin h → Matrix (DecoderHeadCoord r) (Fin d) ℝ
  output : Fin h → Matrix (Fin d) (DecoderHeadCoord r) ℝ
  up : Matrix (Fin f) (Fin d) ℝ
  gate : Matrix (Fin f) (Fin d) ℝ
  down : Matrix (Fin d) (Fin f) ℝ

/-- All trainable data of a finite decoder. Choosing the same rows for
`embedding` and `unembedding` gives tied token weights. -/
structure CausalDecoderLM (V : Type*) (d h r f l : ℕ) where
  embedding : Matrix V (Fin d) ℝ
  blocks : Fin l → CausalDecoderBlock d h r f
  finalGain : Fin d → ℝ
  unembedding : Matrix V (Fin d) ℝ

/-- The Euclidean linear operator of a real matrix. -/
def decoderMatrixMap {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (M : Matrix I J ℝ) : EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ I :=
  M.toEuclideanLin.toContinuousLinearMap

/-- Apply the learned diagonal gain to the shared smoothed RMS normalizer. -/
def decoderRMSNorm {d : ℕ} (gain : Fin d → ℝ) (ε : ℝ) (x : DecoderState d) : DecoderState d :=
  WithLp.toLp 2 fun i => gain i * rmsNorm (d : ℝ) ε x i

/-- Block diagonal position rotation for a finite table of angular
frequencies. A zero frequency leaves its coordinate pair unrotated. -/
abbrev decoderHeadRotationMatrixWithRotary {r : ℕ} (ω : Fin r → ℝ) (pos : ℕ) :
    Matrix (DecoderHeadCoord r) (DecoderHeadCoord r) ℝ :=
  fun i j =>
    if i.1 = j.1 then
      let angle := (pos : ℝ) * ω i.1
      if i.2 = j.2 then Real.cos angle
      else if i.2 = 0 then -Real.sin angle else Real.sin angle
    else 0

/-- The default real rotation matrix uses the original RoFormer frequencies. -/
def decoderHeadRotationMatrix (r pos : ℕ) :
    Matrix (DecoderHeadCoord r) (DecoderHeadCoord r) ℝ :=
  decoderHeadRotationMatrixWithRotary (@roFormerFrequency r) pos

/-- The default real rotation applied to each projected query and key. -/
def decoderHeadRotation (r pos : ℕ) : DecoderHeadState r →L[ℝ] DecoderHeadState r :=
  decoderMatrixMap (decoderHeadRotationMatrix r pos)

/-- A decoder hidden projection viewed in the coordinate space used by the
shared gated MLP evaluator. -/
def decoderMLPRead {d f : ℕ} (M : Matrix (Fin f) (Fin d) ℝ) :
    DecoderState d →L[ℝ] (Fin f → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin f => ℝ)).toContinuousLinearMap.comp
    (decoderMatrixMap M)

/-- A decoder MLP down projection from its gated channel coordinates. -/
def decoderMLPWrite {d f : ℕ} (M : Matrix (Fin d) (Fin f) ℝ) :
    (Fin f → ℝ) →L[ℝ] DecoderState d :=
  (decoderMatrixMap M).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin f => ℝ)).symm.toContinuousLinearMap

/-- Scaled dot-product attention divides by the square root of the real head width. -/
def decoderAttentionScale (r : ℕ) : ℝ := Real.sqrt (2 * (r : ℝ))

namespace CausalDecoderBlock

variable {d h r f n : ℕ}

/-- Query projection followed by the default rotation at its token position. -/
def projectQuery (B : CausalDecoderBlock d h r f) (head : Fin h) (pos : ℕ) :
    DecoderState d →L[ℝ] DecoderHeadState r :=
  (decoderHeadRotation r pos).comp (decoderMatrixMap (B.query head))

/-- Key projection followed by the default rotation at its token position. -/
def projectKey (B : CausalDecoderBlock d h r f) (head : Fin h) (pos : ℕ) :
    DecoderState d →L[ℝ] DecoderHeadState r :=
  (decoderHeadRotation r pos).comp (decoderMatrixMap (B.key head))

/-- Values are projected in the head coordinates without positional rotation. -/
def projectValue (B : CausalDecoderBlock d h r f) (head : Fin h) :
    DecoderState d →L[ℝ] DecoderHeadState r :=
  decoderMatrixMap (B.value head)

/-- The head output projects back into the residual stream. -/
def projectOutput (B : CausalDecoderBlock d h r f) (head : Fin h) :
    DecoderHeadState r →L[ℝ] DecoderState d :=
  decoderMatrixMap (B.output head)

/-- The common shared-layer evaluator instantiates relative position through
positive position rotations on both Q and K. The separate per-head value
and output maps are composed before summation by linearity. -/
def layer (B : CausalDecoderBlock d h r f) (ε : ℝ) :
    TransformerLayer (Fin n → DecoderState d) :=
  preNormAttentionMLPLayer causalMask (decoderAttentionScale r)
    (decoderRMSNorm B.attentionGain ε) (decoderRMSNorm B.feedForwardGain ε)
    (fun head i => B.projectQuery head i.val) (fun head i => B.projectKey head i.val)
    (fun head _ => (B.projectOutput head).comp (B.projectValue head))
    true silu (decoderMLPRead B.up) (decoderMLPRead B.gate) 0 0 (decoderMLPWrite B.down) 0

end CausalDecoderBlock

namespace CausalDecoderLM

variable {V : Type*} {d h r f l n : ℕ}

/-- The initial residual stream reads one learned token row per position. -/
def initial (M : CausalDecoderLM V d h r f l) (tokens : Fin n → V) :
    Fin n → DecoderState d :=
  fun i => WithLp.toLp 2 (M.embedding (tokens i))

/-- Evaluate the shared layers on an embedded input stream with the default schedule. -/
def residualFromStream (M : CausalDecoderLM V d h r f l) (ε : ℝ)
    (x : Fin n → DecoderState d) : Fin n → DecoderState d :=
  transformerForward ((List.finRange l).map fun k => (M.blocks k).layer ε) x

/-- Final learned-gain RMS normalization of a residual row. -/
def normalizedRow (M : CausalDecoderLM V d h r f l) (ε : ℝ) (x : DecoderState d) : DecoderState d :=
  decoderRMSNorm M.finalGain ε x

/-- The linear unembedding pairs the normalized row against each vocabulary row. -/
def unembed (M : CausalDecoderLM V d h r f l) (x : DecoderState d) : V → ℝ :=
  fun v => ⟪(WithLp.toLp 2 (M.unembedding v) : DecoderState d), x⟫

/-- Logits from a residual row include final normalization. -/
def hiddenLogits (M : CausalDecoderLM V d h r f l) (ε : ℝ) (x : DecoderState d) : V → ℝ :=
  M.unembed (M.normalizedRow ε x)

/-- Evaluate the logits at one embedded row with the default schedule. -/
def logitsFromStream (M : CausalDecoderLM V d h r f l) (ε : ℝ)
    (x : Fin n → DecoderState d) (i : Fin n) : V → ℝ :=
  M.hiddenLogits ε (M.residualFromStream ε x i)

/-- The logits at a specified token position with the default schedule. -/
def logits (M : CausalDecoderLM V d h r f l) (ε : ℝ) (tokens : Fin n → V) (i : Fin n) : V → ℝ :=
  M.logitsFromStream ε (M.initial tokens) i

/-- The next-token logits of a nonempty prompt with the default schedule. -/
def nextLogits (M : CausalDecoderLM V d h r f l) (ε : ℝ) (tokens : Fin (n + 1) → V) : V → ℝ :=
  M.logits ε tokens (Fin.last n)

end CausalDecoderLM

end

end WhichStep.Basic.Transformer

end

section

/-! ## All trainable coordinates of the finite causal decoder -/

namespace WhichStep.Basic.Transformer

/-- Every trainable scalar of a decoder block, including the two gain vectors. -/
inductive CausalDecoderBlockCoord (d h r f : ℕ)
  | attentionGain (i : Fin d)
  | feedForwardGain (i : Fin d)
  | query (head : Fin h) (j : Fin r × Fin 2) (i : Fin d)
  | key (head : Fin h) (j : Fin r × Fin 2) (i : Fin d)
  | value (head : Fin h) (j : Fin r × Fin 2) (i : Fin d)
  | output (head : Fin h) (i : Fin d) (j : Fin r × Fin 2)
  | up (j : Fin f) (i : Fin d)
  | gate (j : Fin f) (i : Fin d)
  | down (i : Fin d) (j : Fin f)
  deriving DecidableEq, Fintype

/-- The embedding, full block stack, final gain, and untied unembedding each
supply their own coordinates to the optimizer. -/
inductive CausalDecoderCoord (V : Type*) (d h r f l : ℕ)
  | embedding (a : V) (i : Fin d)
  | block (layer : Fin l) (coordinate : CausalDecoderBlockCoord d h r f)
  | finalGain (i : Fin d)
  | unembedding (a : V) (i : Fin d)
  deriving DecidableEq, Fintype

variable {V : Type*} {d h r f l : ℕ}

/-- Reconstruct the exact block tensors from their scalar coordinates. -/
def CausalDecoderBlock.ofCoordinates (w : CausalDecoderBlockCoord d h r f → ℝ) :
    CausalDecoderBlock d h r f where
  attentionGain i := w (.attentionGain i)
  feedForwardGain i := w (.feedForwardGain i)
  query a j i := w (.query a j i)
  key a j i := w (.key a j i)
  value a j i := w (.value a j i)
  output a i j := w (.output a i j)
  up j i := w (.up j i)
  gate j i := w (.gate j i)
  down i j := w (.down i j)

/-- Read each existing block tensor entry at its optimizer coordinate. -/
def CausalDecoderBlock.coordinates (b : CausalDecoderBlock d h r f) :
    CausalDecoderBlockCoord d h r f → ℝ
  | .attentionGain i => b.attentionGain i
  | .feedForwardGain i => b.feedForwardGain i
  | .query a j i => b.query a j i
  | .key a j i => b.key a j i
  | .value a j i => b.value a j i
  | .output a i j => b.output a i j
  | .up j i => b.up j i
  | .gate j i => b.gate j i
  | .down i j => b.down i j

/-- Reconstruct the actual causal decoder from the optimizer's real coordinates. -/
def CausalDecoderLM.ofCoordinates (w : CausalDecoderCoord V d h r f l → ℝ) :
    CausalDecoderLM V d h r f l where
  embedding a i := w (.embedding a i)
  blocks k := CausalDecoderBlock.ofCoordinates (fun i => w (.block k i))
  finalGain i := w (.finalGain i)
  unembedding a i := w (.unembedding a i)

/-- Read the actual decoder tensors at the corresponding optimizer coordinates. -/
def CausalDecoderLM.coordinates (m : CausalDecoderLM V d h r f l) :
    CausalDecoderCoord V d h r f l → ℝ
  | .embedding a i => m.embedding a i
  | .block k i => (m.blocks k).coordinates i
  | .finalGain i => m.finalGain i
  | .unembedding a i => m.unembedding a i

end WhichStep.Basic.Transformer

end

section

/-! ## One composed run of the reference decoder

A `DecoderRun` is one training-and-use pipeline of `CausalDecoderLM` as a single
term. Its fields are the layers of the run:

* `initial`: the seed fixes the initial decoder;
* `loader`: the seed fixes the batch presented at each step;
* `gradient`: the gradient field of the loss on a presented batch, at flat
  decoder coordinates; it may read the seed and the step, as a
  `Training.ofOptimizer` gradient does;
* `horizon`: the number of updates before the checkpoint is read;
* `store`: the map applied to the weights before they are read as a decoder,
  the identity unless a storage format or a weight edit is applied;
* `decoding`: the noise law, the ordered logit stages and the sampling map.
-/

namespace WhichStep.Basic.Transformer

open MeasureTheory
open Optimization
open Sequence
open Truncation

noncomputable section

/-- A decoding rule over tokens `V` with noise space `Ω`: each emitted token
reads one noise coordinate of law `noise`, the decoder's logits pass through the
ordered `stages`, and `sample` maps the resulting token law and the noise
coordinate to a token. -/
structure DecodingRule (V Ω : Type*) [MeasurableSpace Ω] where
  /-- The law of one noise coordinate. -/
  noise : Measure Ω
  /-- The ordered logit stages applied before sampling. -/
  stages : List (LogitStage V)
  /-- The token drawn from a token law and one noise coordinate. -/
  sample : (V → ℝ) → Ω → V

/-- One run of the reference decoder with seeds `U`, batches `B`, optimizer state
`S` and decoding noise `Ω`, in exact real arithmetic. -/
structure DecoderRun (V : Type*) (d h r f l : ℕ) (U B S Ω : Type*) [MeasurableSpace Ω] where
  /-- The RMS-normalization stabilizer of the decoder's forward pass. -/
  rmsEpsilon : ℝ
  /-- The initial decoder drawn by each seed. -/
  initial : U → CausalDecoderLM V d h r f l
  /-- The batch presented by each seed at each step. -/
  loader : U → ℕ → B
  /-- The gradient field of the loss on a batch at flat decoder coordinates, at a
  seed and a step. -/
  gradient : U → ℕ → B → (CausalDecoderCoord V d h r f l → ℝ) → CausalDecoderCoord V d h r f l → ℝ
  /-- The optimizer on flat decoder coordinates. -/
  optimizer : Optimizer (CausalDecoderCoord V d h r f l → ℝ) S
  /-- The number of updates before the checkpoint is read. -/
  horizon : ℕ
  /-- The map applied to the trained weights before they are read as a decoder. -/
  store : (CausalDecoderCoord V d h r f l → ℝ) → CausalDecoderCoord V d h r f l → ℝ := id
  /-- The next-token logits of a decoder at a first token and the following history. -/
  forward : CausalDecoderLM V d h r f l → V → List V → V → ℝ :=
    fun M first history => M.nextLogits rmsEpsilon (Fin.cons first history.get)
  /-- The decoding rule. -/
  decoding : DecodingRule V Ω

namespace DecoderRun

variable {V : Type*} {d h r f l : ℕ} {U B S Ω : Type*} [MeasurableSpace Ω]
variable (R : DecoderRun V d h r f l U B S Ω)

/-- The seeded training run: the optimizer started from the coordinates of the
initial decoder, updated at step `t` on the gradient field of the `t`-th batch. -/
def training : Training U B S :=
  Training.ofOptimizer R.optimizer (fun u => R.optimizer.start (R.initial u).coordinates)
    R.loader R.gradient

/-- The weights of the run with seed `u` after `t` updates. -/
def weights (u : U) (t : ℕ) : CausalDecoderCoord V d h r f l → ℝ :=
  R.optimizer.weights (R.training.iterates u t)

/-- The trained decoder of seed `u`: the stored weights after `horizon` updates. -/
def checkpoint (u : U) : CausalDecoderLM V d h r f l :=
  CausalDecoderLM.ofCoordinates (R.store (R.weights u R.horizon))

variable [Fintype V] [DecidableEq V]

/-- The checkpoint scores after all logit stages, converted to weights by masked softmax.
These weights give a probability law whenever the final menu is nonempty. -/
def kernel (u : U) (first : V) (tail : List V) : TokenKernel V :=
  fun output => (runLogitPipeline R.decoding.stages ⟨first :: tail, output⟩
    ⟨R.forward (R.checkpoint u) first (tail ++ output), Finset.univ⟩).law

/-- Generate the transcript one token at a time. When the environment supplies a token, use it.
Otherwise apply the sampling rule to the current kernel row and the next noise coordinate. -/
def agentTranscript (u : U) (first : V) (tail : List V) (env : List V → Option V) (n : ℕ)
    (tape : Fin n → Ω) : Fin n → V :=
  rollout (fun output ω =>
    clampStep (fun g => R.decoding.sample (R.kernel u first tail g) ω) output (env output)) [] n tape

end DecoderRun

end

end WhichStep.Basic.Transformer

end
