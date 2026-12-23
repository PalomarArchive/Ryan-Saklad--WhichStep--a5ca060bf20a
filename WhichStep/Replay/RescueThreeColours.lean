module

public import WhichStep.Replay.LastTwoSteps
public import WhichStep.Replay.RescueColouringStatement

/-! # How often a change saves the run: five later steps encode three colours

A change saves the run if the run fails and its replay on the same noise succeeds. The chance of
this depends on the sampler. If at most four tokens follow the change, a recursion computes the
least chance over all samplers with a given kernel (`RescueAttained.lean`). If five tokens follow,
even the question whether the chance is zero for some sampler can encode a question about a graph:
does it have a proper colouring with three colours (`exists_sampler_iff_colorable_three`)?

Let `G` be a graph on the vertices `0, …, n - 1` with `k ≥ 1` edges. Call one end of each edge its
first end and the other its second end. Let `q` be the number of colours. The run starts with the
bit `0`, and the change makes this bit `1`. Five tokens follow.

| step | the run, after the bit `0` | the replay, after the bit `1` |
|---|---|---|
| 1 | a uniform vertex `v` | a blank token |
| 2 | a blank token | a uniform edge `e` |
| 3 | a uniform colour `x` | a uniform ordered pair `(y, y')` of different colours |
| 4 | a uniform pair `(u, c)` of a vertex and a colour | the same |
| 5 | success with probability `(r + φ) / (n q)` | success with probability `(r + φ') / (n q)` |

The pairs `(u, c)` have the numbers `r = 0, …, n q - 1`. The marks `φ` and `φ'` are bits. In the run
`φ = 0` if `u = v` and `c ≠ x`, and `φ = 1` otherwise. In the replay `φ' = 1` if `u` is the first
end of `e` and `c = y`, or if `u` is the second end and `c = y'`, and `φ' = 0` otherwise.

So the run claims that `v` has the colour `x`. The replay claims that the ends of `e` have the
colours `y` and `y'`. Two claims that give one vertex different colours have a price.

*Proof.* Under every joint law of the last two steps, each `(u, c)` with `φ = 0` and `φ' = 1` adds
at least `1 / (n q) ^ 2` to the chance (`card_div_sq_le_lastTwo`). There is such a pair exactly when
`v` is an end of `e` to which `e` gives another colour than `x`. At step 3 one noise gives every
vertex its colour and every edge its two colours. If the ends of an edge have the same colour, then
the edge gives one of them another colour, because its two colours differ. So the chance is at least
`b / (q ^ 2 n ^ 3 k)` if every colouring leaves at least `b` edges with two ends of the same colour
(`le_rescue_of_le_badEdges`). To attain this for a given colouring, let every edge take the colours
of its ends if they differ, and otherwise the colour of its first end and any other colour. Then
permute all colours with a uniform permutation (`exists_sampler_rescue_eq_badEdges`).

The other extreme is that the change saves all failed runs. Turn the outcome into its opposite for
all transcripts that start with the bit `1` (`oppositeOutcome`). Then the change saves exactly those
failed runs that it did not save before. So with this outcome some sampler lets the change save all
failed runs if and only if the graph has a proper colouring
(`exists_sampler_saves_all_iff_colorable`).

This file proves these equalities and equivalences for a kernel that is written down explicitly. It
has no machine model and says nothing about running times.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open scoped Finset
open Basic.Probability (IsRowStochastic bernoulliVec fairCoin fairCoin_eq_uniformVec
  isProbVec_bernoulliVec isProbVec_fairCoin isProbVec_pushMass isProbVec_uniformVec pushMass
  permuteDistinctPair pushMass_fst_uniformVec pushMass_id pushMass_part pushMass_perm
  pushMass_perm_pair pushMass_snd_uniformVec toMeasure uniformVec uniformVec_apply)
open Basic.Sampling (IsCalibrated sharedNoiseTable)
open Basic.Sequence (TokenKernel)

universe u v

/-! ### The kernel built from a graph -/

/-- The tokens of the construction for `n` vertices, `q` colours and the edges `E`: a token without
information, a vertex, an edge, a colour, an ordered pair of colours, a pair of a vertex and a
colour, or a bit. -/
inductive ColourToken (n q : ℕ) (E : Type u) : Type u
  | blank
  | vertex (v : Fin n)
  | edge (e : E)
  | colour (x : Fin q)
  | colours (y : Fin q × Fin q)
  | pair (p : Fin n × Fin q)
  | bit (b : Bool)
  deriving DecidableEq, Fintype

open ColourToken

section Construction

variable {n q : ℕ} {E : Type u} [DecidableEq E]

/-- The mark of the pair `p` of a vertex and a colour, after three later steps with the tokens `a`,
`b` and `c`.

* After a vertex `v` with the colour `x`, the pair `(v, c)` has the mark `0` if `c ≠ x`. All other
  pairs have the mark `1`.
* After an edge `e` with the colours `(y, y')`, the pairs `(first e, y)` and `(second e, y')` have
  the mark `1`. All other pairs have the mark `0`. -/
def colourMark (first second : E → Fin n) :
    ColourToken n q E → ColourToken n q E → ColourToken n q E → Fin n × Fin q → Bool
  | vertex v, blank, colour x, p => decide (p.1 = v → p.2 = x)
  | blank, edge e, colours y, p => decide (p = (first e, y.1) ∨ p = (second e, y.2))
  | _, _, _, _ => false

variable [Fintype E]

/-- The kernel of the construction. The first token is a fair bit.

* After the bit `0` come a uniform vertex, a blank token and a uniform colour.
* After the bit `1` come a blank token, a uniform edge and a uniform ordered pair of different
  colours.

In both cases a uniform pair `p` of a vertex and a colour comes next. It has a number `r` between
`0` and `n q - 1` (`finProdFinEquiv`). The last token is the bit `1` with probability
`(r + φ) / (n q)`, where `φ` is the mark of `p` (`colourMark`), and otherwise the bit `0`. -/
noncomputable def colourKernel (first second : E → Fin n) : TokenKernel (ColourToken n q E)
  | [] => pushMass bit fairCoin
  | [bit false] => pushMass vertex (uniformVec (Fin n))
  | [bit true, _] => pushMass edge (uniformVec E)
  | [_, vertex _, _] => pushMass colour (uniformVec (Fin q))
  | [_, _, edge _] =>
      pushMass (fun y => colours y.1) (uniformVec {y : Fin q × Fin q // y.1 ≠ y.2})
  | [_, _, _, _] => pushMass pair (uniformVec (Fin n × Fin q))
  | [_, a, b, c, pair p] =>
      pushMass bit (bernoulliVec
        ((finProdFinEquiv p + (colourMark first second a b c p).toNat) / (n * q)))
  | _ => Pi.single blank 1

/-- The outcome with the opposite meaning after the change. A transcript that starts with the bit
`1` succeeds if its last token is not the bit `1`. Every other transcript succeeds if its last token
is the bit `1`. -/
def oppositeOutcome (h : List (ColourToken n q E)) : ℝ :=
  if h.head? = some (bit true) then 1 - lastIs (bit true) h else lastIs (bit true) h

variable {first second : E → Fin n}

omit [DecidableEq E] [Fintype E] in
/-- With at least two colours there is an ordered pair of different colours. -/
theorem nonempty_colours [Nontrivial (Fin q)] :
    Nonempty {y : Fin q × Fin q // y.1 ≠ y.2} :=
  let ⟨a, b, ne⟩ := exists_pair_ne (Fin q)
  ⟨⟨(a, b), ne⟩⟩

omit [DecidableEq E] [Fintype E] in
/-- The number of a pair with its mark is at most the number of all pairs. -/
theorem number_add_mark_le (a b c : ColourToken n q E) (p : Fin n × Fin q) :
    (finProdFinEquiv p : ℕ) + (colourMark first second a b c p).toNat ≤ n * q := by
  have := (colourMark first second a b c p).toNat_le
  have := (finProdFinEquiv p).isLt
  omega

/-- The kernel gives a probability vector after every history. -/
theorem isRowStochastic_colourKernel [Nonempty (Fin n)] [Nontrivial (Fin q)] [Nonempty E] :
    IsRowStochastic (colourKernel (q := q) first second) := by
  have _ := nonempty_colours (q := q)
  intro h
  unfold colourKernel
  split
  · exact isProbVec_pushMass _ isProbVec_fairCoin
  · exact isProbVec_pushMass _ isProbVec_uniformVec
  · exact isProbVec_pushMass _ isProbVec_uniformVec
  · exact isProbVec_pushMass _ isProbVec_uniformVec
  · exact isProbVec_pushMass _ isProbVec_uniformVec
  · exact isProbVec_pushMass _ isProbVec_uniformVec
  · rename_i x a b c p
    refine isProbVec_pushMass _ (isProbVec_bernoulliVec (by positivity) ?_)
    exact div_le_one_of_le₀ (by exact_mod_cast number_add_mark_le a b c p) (by positivity)
  · exact Basic.Decision.isProbVec_single _

/-! ### Every sampler -/

section Sampler

variable {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
  {f : List (ColourToken n q E) → U → ColourToken n q E}

/-- The run after two later steps. It drew the vertex `v`. -/
abbrev runAt (v : Fin n) : List (ColourToken n q E) := [bit false, vertex v, blank]

/-- The replay after two later steps. It drew the edge `e`. -/
abbrev replayAt (e : E) : List (ColourToken n q E) := [bit true, blank, edge e]

/-- The first three later steps. They draw a vertex `v` in the run and, independently, an edge `e`
in the replay. Then one noise gives every vertex and every edge its answer. -/
private theorem mean_vertex_edge (hf : IsSampler (colourKernel first second) 6 μ f)
    (c : List (ColourToken n q E) → List (ColourToken n q E) → ℝ) :
    pairMean μ f c 5 [bit false] [bit true] =
      (∫ z, ∑ v, ∑ e, pairMean μ f c 2 (runAt v ++ [f (runAt v) z])
        (replayAt e ++ [f (replayAt e) z]) ∂μ) / (n * Fintype.card E) := by
  have third (v : Fin n) (e : E) :=
    integrable_pairMean (μ := μ) hf.fibres c 2 (runAt v) (replayAt e)
  have second_step (v : Fin n) : pairMean μ f c 4 [bit false, vertex v] [bit true, blank] =
      ∑ e, uniformVec E e * pairMean μ f c 3 (runAt v) (replayAt e) := by
    have certain := ae_eq_of_single (hf.fibres _) (hf.law [bit false, vertex v] (by simp))
    rw [pairMean_succ hf.fibres, ← integral_draw (hf.fibres _)
      (hf.law [bit true, blank] (by simp)) fun b => pairMean μ f c 3 (runAt v) [bit true, blank, b]]
    refine integral_congr_ae ?_
    filter_upwards [certain] with z hz
    rw [hz]
    rfl
  have first_step : pairMean μ f c 5 [bit false] [bit true] =
      ∑ v, uniformVec (Fin n) v * pairMean μ f c 4 [bit false, vertex v] [bit true, blank] := by
    have certain := ae_eq_of_single (hf.fibres _) (hf.law [bit true] (by simp))
    rw [pairMean_succ hf.fibres, ← integral_draw (hf.fibres _) (hf.law [bit false] (by simp))
      fun b => pairMean μ f c 4 [bit false, b] [bit true, blank]]
    refine integral_congr_ae ?_
    filter_upwards [certain] with z hz
    rw [hz]
    rfl
  rw [first_step, integral_finsetSum _ fun v _ => integrable_finsetSum _ fun e _ => third v e,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [second_step, integral_finsetSum _ fun e _ => third v e, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [pairMean_succ hf.fibres, uniformVec_apply, uniformVec_apply, Fintype.card_fin]
  ring

/-- The number of pairs with the mark `0` in the run and the mark `1` in the replay. The run drew
the vertex `v` and the colour `x`, and the replay drew the edge `e` and the colours `y`. -/
def marks (first second : E → Fin n) (v : Fin n) (e : E) (x : Fin q)
    (y : Fin q × Fin q) : ℕ :=
  #{p | colourMark first second (vertex v) blank (colour x) p = false ∧
    colourMark first second blank (edge e) (colours y) p = true}

omit [DecidableEq E] [Fintype E] in
/-- Let every vertex `v` have the colour `x v`. For one edge, the marks for all vertices count the
ends to which the edge gives another colour. -/
private theorem sum_marks (x : Fin n → Fin q) (e : E) (y : Fin q × Fin q) :
    ∑ v, marks first second v e (x v) y =
      #{p : Fin n × Fin q | p.2 ≠ x p.1 ∧ (p = (first e, y.1) ∨ p = (second e, y.2))} := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [marks, Finset.filter_filter]
  congr 1
  ext p
  simp only [colourMark, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not,
    decide_eq_true_eq, Classical.not_imp]
  constructor
  · rintro ⟨⟨rfl, ne⟩, h⟩
    exact ⟨⟨ne, h⟩, rfl⟩
  · rintro ⟨⟨ne, h⟩, rfl⟩
    exact ⟨⟨rfl, ne⟩, h⟩

omit [DecidableEq E] [Fintype E] in
/-- An edge whose two ends have the same colour gives another colour to at least one of them. -/
theorem one_le_sum_marks (x : Fin n → Fin q) (e : E) {y : Fin q × Fin q}
    (ne : y.1 ≠ y.2) (bad : x (first e) = x (second e)) :
    1 ≤ ∑ v, marks first second v e (x v) y := by
  rw [sum_marks, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
  by_cases h : y.1 = x (first e)
  · refine ⟨(second e, y.2), ?_⟩
    simpa [← bad, ← h] using ne.symm
  · exact ⟨(first e, y.1), by simp [h]⟩

omit [DecidableEq E] [Fintype E] in
/-- If the edge gives its first end the right colour, only the second end can count. -/
theorem sum_marks_of_first (x : Fin n → Fin q) (e : E) {y : Fin q × Fin q}
    (right : y.1 = x (first e)) :
    ∑ v, marks first second v e (x v) y = if y.2 = x (second e) then 0 else 1 := by
  rw [sum_marks]
  split_ifs with h
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro p - ⟨ne, rfl | rfl⟩
    · exact ne right
    · exact ne h
  · rw [Finset.card_eq_one]
    refine ⟨(second e, y.2), ?_⟩
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨ne, rfl | rfl⟩
      · exact (ne right).elim
      · rfl
    · rintro rfl
      exact ⟨h, .inr rfl⟩

omit [Fintype E] in
private theorem pushMass_bit_true (p : ℝ) :
    pushMass (bit (n := n) (q := q) (E := E)) (bernoulliVec p) (bit true) = p := by
  simp [pushMass, bernoulliVec]

/-- The last two steps, for every sampler. -/
private theorem marks_le (hf : IsSampler (colourKernel first second) 6 μ f) (v : Fin n) (e : E)
    (x : Fin q) (y : Fin q × Fin q) :
    (marks first second v e x y : ℝ) / (n * q) ^ 2 ≤
      pairMean μ f (rescues (lastIs (bit true))) 2 (runAt v ++ [colour x])
        (replayAt e ++ [colours y]) := by
  rw [pairMean_eq_coupledTrace_mean hf.fibres, ← Nat.cast_mul]
  refine card_div_sq_le_lastTwo (K := colourKernel first second) (lastIs_mem_Icc _)
    finProdFinEquiv (pick := pair)
    (φ := colourMark first second (vertex v) blank (colour x))
    (φ' := colourMark first second blank (edge e) (colours y))
    (J := fun g g' => sharedNoiseTable μ (f g) (f g')) rfl rfl (fun u => ?_) (fun u => ?_)
    ((hf.law _ (by simp)).isCoupling (hf.law _ (by simp)) (hf.fibres _) (hf.fibres _))
    fun b b' => (hf.law _ (by simp)).isCoupling (hf.law _ (by simp)) (hf.fibres _) (hf.fibres _)
  · rw [value_lastIs, Nat.cast_mul]
    exact pushMass_bit_true _
  · rw [value_lastIs, Nat.cast_mul]
    exact pushMass_bit_true _

/-- **Every sampler.** If every colouring of the vertices with `q` colours leaves at least `b` edges
with two ends of the same colour, then for every sampler with this kernel the change saves the run
with probability at least `b / (q ^ 2 n ^ 3 k)`, where `k` is the number of edges. -/
theorem le_rescue_of_le_badEdges (hf : IsSampler (colourKernel first second) 6 μ f) {b : ℕ}
    (bad : ∀ χ : Fin n → Fin q, b ≤ badEdges first second χ) :
    (b : ℝ) / (q ^ 2 * n ^ 3 * Fintype.card E) ≤
      pairMean μ f (rescues (lastIs (bit true))) 5 [bit false] [bit true] := by
  have bound : ∀ᵐ z ∂μ, (b : ℝ) / (n * q) ^ 2 ≤
      ∑ v, ∑ e, pairMean μ f (rescues (lastIs (bit true))) 2 (runAt v ++ [f (runAt v) z])
        (replayAt e ++ [f (replayAt e) z]) := by
    filter_upwards [ae_all_iff.mpr fun v => ae_exists_draw (hf.law (runAt v) (by simp)),
      ae_all_iff.mpr fun e => ae_exists_draw (hf.law (replayAt e) (by simp))] with z hz hz'
    choose x hx using hz
    choose y hy using hz'
    have count : b ≤ ∑ v, ∑ e, marks first second v e (x v) (y e).1 := by
      rw [Finset.sum_comm]
      refine (bad x).trans ?_
      rw [badEdges, Finset.card_filter]
      refine Finset.sum_le_sum fun e _ => ?_
      split_ifs with h
      · exact one_le_sum_marks x e (y e).2 h
      · exact Nat.zero_le _
    calc (b : ℝ) / (n * q) ^ 2
        ≤ (∑ v, ∑ e, (marks first second v e (x v) (y e).1 : ℝ)) / (n * q) ^ 2 := by
          gcongr
          exact_mod_cast count
      _ = ∑ v, ∑ e, (marks first second v e (x v) (y e).1 : ℝ) / (n * q) ^ 2 := by
          simp only [Finset.sum_div]
      _ ≤ _ := Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun e _ => by
          rw [hx, hy]
          exact marks_le hf v e _ _
  have mean := integral_mono_ae (integrable_const _) (integrable_finsetSum _ fun v _ =>
    integrable_finsetSum _ fun e _ => integrable_pairMean hf.fibres _ 2 (runAt v) (replayAt e))
      bound
  rw [integral_const, probReal_univ, one_smul] at mean
  rw [mean_vertex_edge hf]
  calc (b : ℝ) / (q ^ 2 * n ^ 3 * Fintype.card E)
      = b / (n * q) ^ 2 / (n * Fintype.card E) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right mean (by positivity)

end Sampler

/-! ### A sampler for every colouring -/

section Attained

/-- The noise of one step: a pair of a vertex and a colour, an edge, a permutation of the colours
and a coin. -/
abbrev ColourNoise (n q : ℕ) (E : Type u) : Type u :=
  (Fin n × Fin q) × E × Equiv.Perm (Fin q) × Bool

/-- A sampler for the kernel, for every colouring `χ` of the vertices and every choice `ψ` of two
different colours for each edge. The permutation in the noise moves all these colours together. The
last token is the bit `1` if the pair in the noise has a number below `r + φ`. -/
def colourSampler (first second : E → Fin n) (χ : Fin n → Fin q)
    (ψ : E → {y : Fin q × Fin q // y.1 ≠ y.2}) :
    List (ColourToken n q E) → ColourNoise n q E → ColourToken n q E
  | [], z => bit z.2.2.2
  | [bit false], z => vertex z.1.1
  | [bit true, _], z => edge z.2.1
  | [_, vertex v, _], z => colour (z.2.2.1 (χ v))
  | [_, _, edge e], z => colours (z.2.2.1 (ψ e).1.1, z.2.2.1 (ψ e).1.2)
  | [_, _, _, _], z => pair z.1
  | [_, a, b, c, pair p], z =>
      bit (decide ((finProdFinEquiv z.1 : ℕ) <
        finProdFinEquiv p + (colourMark first second a b c p).toNat))
  | _, _ => blank

variable [Nonempty (Fin n)] [Nonempty (Fin q)] [Nonempty E] [MeasurableSpace (ColourNoise n q E)]
  [MeasurableSingletonClass (ColourNoise n q E)] {χ : Fin n → Fin q}
  {ψ : E → {y : Fin q × Fin q // y.1 ≠ y.2}}

/-- After every history the answer of the sampler has the law of the kernel. -/
theorem colourSampler_calibrated (h : List (ColourToken n q E)) :
    IsCalibrated (toMeasure (uniformVec (ColourNoise n q E)) isProbVec_uniformVec)
      (colourSampler first second χ ψ h) (colourKernel first second h) := by
  have pairs := pushMass_fst_uniformVec (α := Fin n × Fin q) (β := E × Equiv.Perm (Fin q) × Bool)
  have rest := pushMass_snd_uniformVec (α := Fin n × Fin q) (β := E × Equiv.Perm (Fin q) × Bool)
  have last := pushMass_part rest pushMass_snd_uniformVec
  have perm := pushMass_part last pushMass_fst_uniformVec
  unfold colourKernel
  split
  · rw [fairCoin_eq_uniformVec]
    exact isCalibrated_part (pushMass_part last pushMass_snd_uniformVec) bit
  · exact isCalibrated_part (pushMass_part pairs pushMass_fst_uniformVec) vertex
  · exact isCalibrated_part (pushMass_part rest pushMass_fst_uniformVec) edge
  · rename_i x v b
    have eq : colourSampler first second χ ψ [x, vertex v, b] =
        fun z => colour (z.2.2.1 (χ v)) := by
      funext z
      rw [colourSampler]
    rw [eq]
    exact isCalibrated_part (pushMass_part perm (pushMass_perm (χ v))) colour
  · rename_i x a e ne
    have eq : colourSampler first second χ ψ [x, a, edge e] =
        fun z => colours (permuteDistinctPair (ψ e) z.2.2.1).1 := by
      funext z
      rw [colourSampler]
      · rfl
      · exact ne
    rw [eq]
    exact isCalibrated_part (pushMass_part perm (pushMass_perm_pair (ψ e))) fun y => colours y.1
  · rename_i x a b c
    have eq : colourSampler first second χ ψ [x, a, b, c] = fun z => pair z.1 := by
      funext z
      rw [colourSampler]
    rw [eq]
    exact isCalibrated_part pairs pair
  · rename_i x a b c p
    have eq : colourSampler first second χ ψ [x, a, b, c, pair p] = fun z =>
        bit (decide ((finProdFinEquiv z.1 : ℕ) <
          finProdFinEquiv p + (colourMark first second a b c p).toNat)) := by
      funext z
      rw [colourSampler]
    have law := pushMass_rank_lt finProdFinEquiv (finProdFinEquiv p).pos
      (number_add_mark_le (first := first) (second := second) a b c p)
    have cal := isCalibrated_part (pushMass_part pairs law) (bit (n := n) (q := q) (E := E))
    push_cast at cal
    rw [eq]
    exact cal
  · have eq : colourSampler first second χ ψ h = fun _ => blank := by
      funext z
      rw [colourSampler] <;> assumption
    rw [eq]
    exact isCalibrated_const _ _

/-- The sampler has the laws of the kernel at all six steps. -/
theorem isSampler_colourSampler :
    IsSampler (colourKernel first second) 6
      (toMeasure (uniformVec (ColourNoise n q E)) isProbVec_uniformVec)
      (colourSampler first second χ ψ) :=
  ⟨fun _ _ => (Set.toFinite _).measurableSet, fun h _ => colourSampler_calibrated h⟩

/-- Let every edge take the colour of its first end. Let it take the colour of its second end too,
unless this is the same colour. Then the chance counts the edges whose ends have the same colour. -/
theorem rescue_colourSampler (right : ∀ e, (ψ e).1.1 = χ (first e))
    (right' : ∀ e, (ψ e).1.2 = χ (second e) ↔ χ (first e) ≠ χ (second e)) :
    pairMean (toMeasure (uniformVec (ColourNoise n q E)) isProbVec_uniformVec)
      (colourSampler first second χ ψ) (rescues (lastIs (bit true))) 5 [bit false] [bit true] =
        badEdges first second χ / (q ^ 2 * n ^ 3 * Fintype.card E) := by
  have hf := isSampler_colourSampler (first := first) (second := second) (χ := χ) (ψ := ψ)
  have last (z : ColourNoise n q E) (v : Fin n) (e : E) :
      pairMean (toMeasure (uniformVec (ColourNoise n q E)) isProbVec_uniformVec)
        (colourSampler first second χ ψ) (rescues (lastIs (bit true))) 2
        (runAt v ++ [colourSampler first second χ ψ (runAt v) z])
        (replayAt e ++ [colourSampler first second χ ψ (replayAt e) z]) =
          (marks first second v e (z.2.2.1 (χ v)) (permuteDistinctPair (ψ e) z.2.2.1).1 : ℝ) / (n * q) ^ 2 := by
    have hx : colourSampler first second χ ψ (runAt v) z = colour (z.2.2.1 (χ v)) := rfl
    have hy : colourSampler first second χ ψ (replayAt e) z =
        colours (permuteDistinctPair (ψ e) z.2.2.1).1 := rfl
    have law := isCalibrated_part
      (pushMass_fst_uniformVec (α := Fin n × Fin q) (β := E × Equiv.Perm (Fin q) × Bool)) id
    rw [pushMass_id] at law
    rw [hx, hy, ← Nat.cast_mul]
    refine lastTwo_eq_card_div_sq (g := lastIs (bit true)) hf.fibres finProdFinEquiv (pick := pair)
      (φ := colourMark first second (vertex v) blank (colour (z.2.2.1 (χ v))))
      (φ' := colourMark first second blank (edge e) (colours (permuteDistinctPair (ψ e) z.2.2.1).1))
      (fun _ => (Set.toFinite _).measurableSet) law (fun _ => rfl) (fun _ => rfl)
      (fun u z' => ?_) (fun u z' => ?_)
    · rw [lastIs_append]
      change (if (bit (decide _) : ColourToken n q E) = bit true then (1 : ℝ) else 0) = _
      simp
    · rw [lastIs_append]
      change (if (bit (decide _) : ColourToken n q E) = bit true then (1 : ℝ) else 0) = _
      simp
  have total (τ : Equiv.Perm (Fin q)) :
      ∑ v, ∑ e, (marks first second v e (τ (χ v)) (permuteDistinctPair (ψ e) τ).1 : ℝ) / (n * q) ^ 2 =
        badEdges first second χ / (n * q) ^ 2 := by
    simp only [← Finset.sum_div]
    congr 1
    have count : ∑ v, ∑ e, marks first second v e (τ (χ v)) (permuteDistinctPair (ψ e) τ).1 =
        badEdges first second χ := by
      rw [Finset.sum_comm, badEdges, Finset.card_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [sum_marks_of_first (fun v => τ (χ v)) e (congrArg τ (right e))]
      have same : (permuteDistinctPair (ψ e) τ).1.2 = τ (χ (second e)) ↔ χ (first e) ≠ χ (second e) :=
        τ.injective.eq_iff.trans (right' e)
      by_cases h : χ (first e) = χ (second e)
      · rw [ite_eq_right fun eq => same.mp eq h, ite_eq_left h]
      · rw [ite_eq_left (same.mpr h), ite_eq_right h]
    exact_mod_cast count
  rw [mean_vertex_edge hf]
  simp_rw [last, total]
  rw [integral_const, probReal_univ, one_smul]
  ring

end Attained

/-- **One colouring.** Let there be an edge and at least two colours. For every colouring `χ` of the
vertices some sampler with this kernel makes the change save the run with probability exactly
`b / (q ^ 2 n ^ 3 k)`, where `k` is the number of edges and `b` the number of edges whose two ends
have the same colour. The proof takes the sampler `colourSampler`. -/
theorem exists_sampler_rescue_eq_badEdges [Nontrivial (Fin q)] [Nonempty E] (χ : Fin n → Fin q) :
    ∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U)
      (f : List (ColourToken n q E) → U → ColourToken n q E),
      IsProbabilityMeasure μ ∧ IsSampler (colourKernel first second) 6 μ f ∧
        pairMean μ f (rescues (lastIs (bit true))) 5 [bit false] [bit true] =
          badEdges first second χ / (q ^ 2 * n ^ 3 * Fintype.card E) := by
  have _ : Nonempty (Fin n) := ⟨first (Classical.arbitrary E)⟩
  let _ : MeasurableSpace (ColourNoise n q E) := ⊤
  have _ : MeasurableSingletonClass (ColourNoise n q E) := ⟨fun _ => trivial⟩
  have choice (e : E) : ∃ y : {y : Fin q × Fin q // y.1 ≠ y.2}, y.1.1 = χ (first e) ∧
      (y.1.2 = χ (second e) ↔ χ (first e) ≠ χ (second e)) := by
    by_cases h : χ (first e) = χ (second e)
    · obtain ⟨c, hc⟩ := exists_ne (χ (first e))
      exact ⟨⟨(χ (first e), c), hc.symm⟩, rfl, fun eq => (hc (eq.trans h.symm)).elim,
        fun ne => (ne h).elim⟩
    · exact ⟨⟨(χ (first e), χ (second e)), h⟩, rfl, fun _ => h, fun _ => rfl⟩
  choose ψ right right' using choice
  exact ⟨ColourNoise n q E, inferInstance,
    toMeasure (uniformVec (ColourNoise n q E)) isProbVec_uniformVec,
    colourSampler first second χ ψ, inferInstance, isSampler_colourSampler,
    rescue_colourSampler right right'⟩

/-- **Every sampler that rescues no run gives a colouring.** Let there be an edge. If for some
sampler with this kernel the change saves the run with probability zero, then some colouring of the
vertices gives the two ends of every edge different colours. -/
theorem exists_colouring_of_rescue_eq_zero [Nonempty E] {U : Type v} [MeasurableSpace U]
    {μ : Measure U} [IsProbabilityMeasure μ] {f : List (ColourToken n q E) → U → ColourToken n q E}
    (hf : IsSampler (colourKernel first second) 6 μ f)
    (zero : pairMean μ f (rescues (lastIs (bit true))) 5 [bit false] [bit true] = 0) :
    ∃ χ : Fin n → Fin q, ∀ e, χ (first e) ≠ χ (second e) := by
  by_contra! none
  have low := le_rescue_of_le_badEdges hf (b := 1) fun χ => by
    obtain ⟨e, he⟩ := none χ
    exact Finset.card_pos.mpr ⟨e, by simpa using he⟩
  have hn : 0 < n := (first (Classical.arbitrary E)).pos
  have hq : 0 < q := by
    obtain ⟨z, x, -⟩ := (ae_exists_draw (hf.law (runAt ⟨0, hn⟩) (by simp))).exists
    exact x.pos
  have hE : 0 < Fintype.card E := Fintype.card_pos
  rw [zero] at low
  exact absurd low (not_le.mpr (by positivity))

/-- **A sampler that rescues no run.** Let there be an edge. For some sampler with this kernel the
change saves the run with probability zero if and only if some colouring of the vertices gives the
two ends of every edge different colours. -/
theorem exists_sampler_iff_colouring [Nonempty E] :
    (∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U)
      (f : List (ColourToken n q E) → U → ColourToken n q E),
      IsProbabilityMeasure μ ∧ IsSampler (colourKernel first second) 6 μ f ∧
        pairMean μ f (rescues (lastIs (bit true))) 5 [bit false] [bit true] = 0) ↔
      ∃ χ : Fin n → Fin q, ∀ e, χ (first e) ≠ χ (second e) := by
  constructor
  · rintro ⟨U, _, μ, f, _, hf, zero⟩
    exact exists_colouring_of_rescue_eq_zero hf zero
  · rintro ⟨χ, proper⟩
    have _ : Nontrivial (Fin q) := ⟨_, _, proper (Classical.arbitrary E)⟩
    have none : badEdges first second χ = 0 := by simpa [badEdges] using proper
    have attained := exists_sampler_rescue_eq_badEdges (first := first) (second := second) χ
    simpa [none] using attained

end Construction

/-! ### Colourings of a graph -/

section Graph

variable {n q : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {first second : G.edgeSet → Fin n}

omit [DecidableRel G.Adj] in
/-- A graph has a proper colouring with `q` colours if and only if some colouring gives the first
and the second end of every edge different colours. -/
theorem colorable_iff_ends (ends : ∀ e, s(first e, second e) = e.1) :
    G.Colorable q ↔ ∃ χ : Fin n → Fin q, ∀ e, χ (first e) ≠ χ (second e) := by
  constructor
  · rintro ⟨χ⟩
    refine ⟨χ, fun e => χ.valid ?_⟩
    have mem := e.2
    rwa [← ends e, SimpleGraph.mem_edgeSet] at mem
  · rintro ⟨χ, proper⟩
    refine ⟨.mk χ fun {a b} adj => ?_⟩
    have ne := proper ⟨s(a, b), adj⟩
    rcases Sym2.eq_iff.mp (ends ⟨s(a, b), adj⟩) with ⟨h, h'⟩ | ⟨h, h'⟩
    · rwa [h, h'] at ne
    · rw [h, h'] at ne
      exact ne.symm

/-- **Five later steps encode a proper colouring.** Let `G` be a graph on the vertices
`0, …, n - 1` with at least one edge. Let every edge have a first and a second end, and let `q` be a
number of colours. The kernel `colourKernel` is built from these data. The run starts with the bit
`0`, the change makes this bit `1`, and five tokens follow. A transcript succeeds if its last token
is the bit `1`. Then for some sampler with this kernel the change saves the run with probability
zero if and only if `G` has a proper colouring with `q` colours. -/
theorem exists_sampler_iff_colorable (edge : G.edgeSet.Nonempty)
    (ends : ∀ e, s(first e, second e) = e.1) :
    (∃ (U : Type) (_ : MeasurableSpace U) (μ : Measure U)
      (f : List (ColourToken n q G.edgeSet) → U → ColourToken n q G.edgeSet),
      IsProbabilityMeasure μ ∧ IsSampler (colourKernel first second) 6 μ f ∧
        pairMean μ f (rescues (lastIs (bit true))) 5 [bit false] [bit true] = 0) ↔
      G.Colorable q := by
  have _ := edge.to_subtype
  rw [colorable_iff_ends ends]
  exact exists_sampler_iff_colouring

/-- **Five later steps encode three colours.** Let `G` be a graph on the vertices `0, …, n - 1` with
at least one edge, and let every edge have a first and a second end. The kernel `colourKernel` is
built from these data for three colours. The run starts with the bit `0`, the change makes this bit
`1`, and five tokens follow. A transcript succeeds if its last token is the bit `1`. Then for some
sampler with this kernel the change saves the run with probability zero if and only if `G` has a
proper colouring with three colours. -/
theorem exists_sampler_iff_colorable_three (edge : G.edgeSet.Nonempty)
    (ends : ∀ e, s(first e, second e) = e.1) :
    (∃ (U : Type) (_ : MeasurableSpace U) (μ : Measure U)
      (f : List (ColourToken n 3 G.edgeSet) → U → ColourToken n 3 G.edgeSet),
      IsProbabilityMeasure μ ∧ IsSampler (colourKernel first second) 6 μ f ∧
        pairMean μ f (rescues (lastIs (bit true))) 5 [bit false] [bit true] = 0) ↔
      G.Colorable 3 :=
  exists_sampler_iff_colorable edge ends

/-- **Saving all failed runs.** Take the graph, the kernel, the run and the change of
`exists_sampler_iff_colorable`, but the outcome `oppositeOutcome`. Then for some sampler with this
kernel the chance that the change saves the run is as large as the chance that the run fails, which
is `1 - value`, if and only if `G` has a proper colouring with `q` colours. -/
theorem exists_sampler_saves_all_iff_colorable (edge : G.edgeSet.Nonempty)
    (ends : ∀ e, s(first e, second e) = e.1) :
    (∃ (U : Type) (_ : MeasurableSpace U) (μ : Measure U)
      (f : List (ColourToken n q G.edgeSet) → U → ColourToken n q G.edgeSet),
      IsProbabilityMeasure μ ∧ IsSampler (colourKernel first second) 6 μ f ∧
        pairMean μ f (rescues oppositeOutcome) 5 [bit false] [bit true] =
          1 - value (colourKernel (q := q) first second) oppositeOutcome 5 [bit false]) ↔
      G.Colorable q := by
  rw [← exists_sampler_iff_colorable edge ends]
  refine exists_congr fun U => exists_congr fun _ => exists_congr fun μ => exists_congr fun f =>
    and_congr_right fun _ => and_congr_right fun hf => ?_
  have sum := pairMean_rescues_add_opposite hf (g := oppositeOutcome) (g' := lastIs (bit true)) 5
    (h := [bit false]) (h' := [bit true]) (by simp) (fun w => by simp [oppositeOutcome])
    fun w => by simp [oppositeOutcome]
  constructor <;> intro h <;> linarith

end Graph

end WhichStep.Replay
