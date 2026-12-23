module

public import WhichStep.Replay.RescuePadding

/-! # Colourings and rescues: a kernel whose laws tell the histories apart

`RescueThreeColours.lean` builds a kernel from a graph. A sampler for it gives colours to the
vertices. The kernel has the same next-token law after every vertex, so a sampler that reads only
the next-token law gives all vertices the same colour. Here is a kernel without this defect. Each
colour comes in two versions. After the vertex `v` the first version has the share `v / n`, and
after the edge `i` it has the share `i / k`, where `k` is the number of edges. So different vertices
have different next-token laws. Nothing later depends on the version.

A token is a pair of a token of the old kernel and a version. All tokens except colours have the
version `true` for certain.

* `ColourRow`, `colourRow`: what the next token is, for every history.
* `rowLaw`, `versionKernel`: the laws, and the kernel.
* `rowAnswer`, `versionSampler`: the sampler for a colouring.
* `rowAnswer_congr`: equal laws have equal answers.
* `exists_versionKernel_eq_div`, `versionKernel_congr_edge`: the size of the tables.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open scoped Finset
open Basic.Probability (IsProbVec IsRowStochastic isProbVec_pushMass isProbVec_uniformVec
  permuteDistinctPair pushMass pushMass_fst_uniformVec pushMass_id pushMass_part pushMass_perm
  pushMass_perm_pair pushMass_prodMap_mul pushMass_snd_uniformVec pushMass_uniformVec_apply
  toMeasure uniformVec uniformVec_prod_apply)
open Basic.Sampling (IsCalibrated)
open Basic.Sequence (TokenKernel)

variable {n q e : ℕ}

open ColourToken

/-! ### The kernel -/

/-- The kinds of next-token laws in the construction: a blank token, a uniform vertex, a uniform
edge, the colour of a vertex, the two colours of an edge, a uniform pair of a vertex and a colour,
or a bit that is `1` if a uniform pair has a number below `r`. -/
inductive ColourRow (n e : ℕ) : Type
  | blank
  | vertices
  | edges
  | colourOf (v : Fin n)
  | coloursOf (i : Fin e)
  | pairs
  | success (r : ℕ)

/-- The kind of the next token after a history, for tokens without versions. After the first token
this is the case distinction of `colourKernel`. The first token is the bit `0` for certain. -/
def colourRow (first second : Fin e → Fin n) : List (ColourToken n q (Fin e)) → ColourRow n e
  | [] => .success 0
  | [bit false] => .vertices
  | [bit true, _] => .edges
  | [_, vertex v, _] => .colourOf v
  | [_, _, edge i] => .coloursOf i
  | [_, _, _, _] => .pairs
  | [_, a, b, c, pair p] =>
      .success (finProdFinEquiv p + (colourMark first second a b c p).toNat)
  | _ => .blank

/-- The law of the next token, for every kind. The colour of the vertex `v` has the version `true`
if a uniform vertex is below `v`. The colours of the edge `i` have the version `true` if a uniform
edge is below `i`. -/
noncomputable def rowLaw : ColourRow n e → ColourToken n q (Fin e) × Bool → ℝ
  | .blank => Pi.single (blank, true) 1
  | .vertices => pushMass (fun v => (vertex v, true)) (uniformVec (Fin n))
  | .edges => pushMass (fun i => (edge i, true)) (uniformVec (Fin e))
  | .colourOf v =>
      pushMass (fun z => (colour z.2, decide (z.1 < v))) (uniformVec (Fin n × Fin q))
  | .coloursOf i =>
      pushMass (fun z => (colours z.2.1, decide (z.1 < i)))
        (uniformVec (Fin e × {y : Fin q × Fin q // y.1 ≠ y.2}))
  | .pairs => pushMass (fun p => (pair p, true)) (uniformVec (Fin n × Fin q))
  | .success r =>
      pushMass (fun p => (bit (decide ((finProdFinEquiv p : ℕ) < r)), true))
        (uniformVec (Fin n × Fin q))

/-- **The kernel with versions.** It reads the tokens without their versions. -/
noncomputable def versionKernel (first second : Fin e → Fin n) :
    TokenKernel (ColourToken n q (Fin e) × Bool) :=
  fun h => rowLaw (colourRow first second (h.map Prod.fst))

section Laws

variable [Nonempty (Fin n)] [Nontrivial (Fin q)] [Nonempty (Fin e)]

/-- The law of every kind is a probability vector. -/
theorem isProbVec_rowLaw (r : ColourRow n e) : IsProbVec (rowLaw (q := q) r) := by
  have _ := nonempty_colours (q := q)
  cases r with
  | blank => exact Basic.Decision.isProbVec_single _
  | _ => exact isProbVec_pushMass _ isProbVec_uniformVec

/-- The kernel gives a probability vector after every history. -/
theorem isRowStochastic_versionKernel {first second : Fin e → Fin n} :
    IsRowStochastic (versionKernel (q := q) first second) :=
  fun _ => isProbVec_rowLaw _

end Laws

/-! ### The sampler for a colouring -/

/-- The answers for every kind, for a colouring `χ` of the vertices and a choice `ψ` of two
different colours for each edge. The noise is that of `colourSampler`. Its vertex and its edge also
decide the versions. -/
def rowAnswer (χ : Fin n → Fin q) (ψ : Fin e → {y : Fin q × Fin q // y.1 ≠ y.2}) :
    ColourRow n e → ColourNoise n q (Fin e) → ColourToken n q (Fin e) × Bool
  | .blank, _ => (blank, true)
  | .vertices, z => (vertex z.1.1, true)
  | .edges, z => (edge z.2.1, true)
  | .colourOf v, z => (colour (z.2.2.1 (χ v)), decide (z.1.1 < v))
  | .coloursOf i, z => (colours (permuteDistinctPair (ψ i) z.2.2.1).1, decide (z.2.1 < i))
  | .pairs, z => (pair z.1, true)
  | .success r, z => (bit (decide ((finProdFinEquiv z.1 : ℕ) < r)), true)

/-- **The sampler with versions**, for a colouring `χ` and a choice `ψ`. -/
def versionSampler (first second : Fin e → Fin n) (χ : Fin n → Fin q)
    (ψ : Fin e → {y : Fin q × Fin q // y.1 ≠ y.2}) :
    List (ColourToken n q (Fin e) × Bool) → ColourNoise n q (Fin e) →
      ColourToken n q (Fin e) × Bool :=
  fun h => rowAnswer χ ψ (colourRow first second (h.map Prod.fst))

variable {first second : Fin e → Fin n} {χ : Fin n → Fin q}
  {ψ : Fin e → {y : Fin q × Fin q // y.1 ≠ y.2}}

/-- Without its version, the answer after a nonempty history is that of `colourSampler`. -/
theorem fst_versionSampler (h : List (ColourToken n q (Fin e) × Bool))
    (z : ColourNoise n q (Fin e)) (ne : h ≠ []) :
    (versionSampler first second χ ψ h z).1 =
      colourSampler first second χ ψ (h.map Prod.fst) z := by
  have ne' : h.map Prod.fst ≠ [] := by simpa using ne
  unfold versionSampler
  generalize h.map Prod.fst = g at ne'
  unfold colourRow
  split
  · exact (ne' rfl).elim
  · rfl
  · rw [colourSampler]
    rfl
  · rw [colourSampler]
    rfl
  · rename_i other
    rw [colourSampler]
    · rfl
    · exact other
  · rw [colourSampler]
    rfl
  · rw [colourSampler]
    rfl
  · rw [colourSampler] <;> first | rfl | assumption

/-- Independent parts of two independent uniform noises are uniform and independent. -/
private theorem pushMass_prodMap_uniformVec {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [DecidableEq C] [DecidableEq D] {π : A → C} {ρ : B → D}
    (left : pushMass π (uniformVec A) = uniformVec C)
    (right : pushMass ρ (uniformVec B) = uniformVec D) :
    pushMass (Prod.map π ρ) (uniformVec (A × B)) = uniformVec (C × D) := by
  have eq : uniformVec (A × B) = fun z => uniformVec A z.1 * uniformVec B z.2 :=
    funext uniformVec_prod_apply
  funext z
  rw [eq, pushMass_prodMap_mul, left, right, uniformVec_prod_apply]

/-- The answers for every kind have its law. -/
theorem rowAnswer_calibrated [Nonempty (Fin n)] [Nonempty (Fin q)] [Nonempty (Fin e)]
    [MeasurableSpace (ColourNoise n q (Fin e))] [MeasurableSingletonClass (ColourNoise n q (Fin e))]
    (r : ColourRow n e) :
    IsCalibrated (toMeasure (uniformVec (ColourNoise n q (Fin e))) isProbVec_uniformVec)
      (rowAnswer χ ψ r) (rowLaw r) := by
  have pairs := pushMass_fst_uniformVec (α := Fin n × Fin q)
    (β := Fin e × Equiv.Perm (Fin q) × Bool)
  have rest := pushMass_snd_uniformVec (α := Fin n × Fin q)
    (β := Fin e × Equiv.Perm (Fin q) × Bool)
  have perm := pushMass_part (pushMass_snd_uniformVec (α := Fin e)
    (β := Equiv.Perm (Fin q) × Bool)) pushMass_fst_uniformVec
  cases r with
  | blank => exact isCalibrated_const _ _
  | vertices => exact isCalibrated_part (pushMass_part pairs pushMass_fst_uniformVec) fun v =>
      (vertex v, true)
  | edges => exact isCalibrated_part (pushMass_part rest pushMass_fst_uniformVec) fun i =>
      (edge i, true)
  | colourOf v =>
    exact isCalibrated_part (pushMass_prodMap_uniformVec (pushMass_fst_uniformVec (α := Fin n))
      (pushMass_part perm (pushMass_perm (χ v)))) fun z : Fin n × Fin q =>
        (colour z.2, decide (z.1 < v))
  | coloursOf i =>
    have both := pushMass_prodMap_uniformVec (pushMass_id (uniformVec (Fin e)))
      (pushMass_part (pushMass_fst_uniformVec (β := Bool)) (pushMass_perm_pair (ψ i)))
    exact isCalibrated_part (pushMass_part rest both)
      fun z : Fin e × {y : Fin q × Fin q // y.1 ≠ y.2} => (colours z.2.1, decide (z.1 < i))
  | pairs => exact isCalibrated_part pairs fun p => (pair p, true)
  | success r => exact isCalibrated_part pairs fun p =>
      (bit (decide ((finProdFinEquiv p : ℕ) < r)), true)

/-! ### Equal laws have equal answers -/

/-- The kind of a token. -/
private def tokenKind : ColourToken n q (Fin e) → Fin 7
  | blank => 0
  | vertex _ => 1
  | edge _ => 2
  | colour _ => 3
  | colours _ => 4
  | pair _ => 5
  | bit _ => 6

/-- The kind of the tokens that a law allows. -/
private def rowKind : ColourRow n e → Fin 7
  | .blank => 0
  | .vertices => 1
  | .edges => 2
  | .colourOf _ => 3
  | .coloursOf _ => 4
  | .pairs => 5
  | .success _ => 6

private theorem tokenKind_of_ne_zero {r : ColourRow n e} {x : ColourToken n q (Fin e) × Bool}
    (ne : rowLaw r x ≠ 0) : tokenKind x.1 = rowKind r := by
  cases r with
  | blank =>
    have eq : x = (blank, true) := by
      by_contra h
      exact ne (Pi.single_eq_of_ne h 1)
    rw [eq]
    rfl
  | _ =>
    obtain ⟨y, rfl⟩ := exists_of_pushMass_ne_zero ne
    rfl

/-- **The law decides the answers.** If two kinds have the same law, the sampler gives them the same
answers. -/
theorem rowAnswer_congr [Nonempty (Fin n)] [Nontrivial (Fin q)] [Nonempty (Fin e)]
    {r r' : ColourRow n e} (eq : rowLaw (q := q) r = rowLaw r') :
    rowAnswer χ ψ r = rowAnswer χ ψ r' := by
  have _ := nonempty_colours (q := q)
  have kinds : rowKind r = rowKind r' := by
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      ((isProbVec_rowLaw (q := q) r).sum_eq_one.trans_ne one_ne_zero)
    rw [← tokenKind_of_ne_zero hx, tokenKind_of_ne_zero (eq ▸ hx)]
  have count {X : Type} [Fintype X] [Nonempty X] {a a' : X → ColourToken n q (Fin e) × Bool}
      (h : pushMass a (uniformVec X) = pushMass a' (uniformVec X)) (x) :
      #{z | a z = x} = #{z | a' z = x} := by
    have here := congrFun h x
    have ne : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [pushMass_uniformVec_apply, pushMass_uniformVec_apply, div_left_inj₀ ne] at here
    exact_mod_cast here
  cases r <;> cases r' <;> try first | rfl | (simp [rowKind] at kinds; done)
  · rename_i v v'
    have c : Fin q := Classical.arbitrary _
    have size (v : Fin n) : #{z : Fin n × Fin q |
        ((colour z.2, decide (z.1 < v)) : ColourToken n q (Fin e) × Bool) = (colour c, true)} =
          v := by
      have : ({z | ((colour z.2, decide (z.1 < v)) : ColourToken n q (Fin e) × Bool) =
          (colour c, true)} : Finset (Fin n × Fin q)) = Finset.Iio v ×ˢ {c} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, colour.injEq,
          decide_eq_true_eq, Finset.mem_product, Finset.mem_Iio, Finset.mem_singleton]
        exact and_comm
      rw [this, Finset.card_product, Fin.card_Iio, Finset.card_singleton, mul_one]
    have same := count eq (colour c, true)
    rw [size, size] at same
    rw [Fin.ext same]
  · rename_i i i'
    have y : {y : Fin q × Fin q // y.1 ≠ y.2} := Classical.arbitrary _
    have size (i : Fin e) : #{z : Fin e × {y : Fin q × Fin q // y.1 ≠ y.2} |
        ((colours z.2.1, decide (z.1 < i)) : ColourToken n q (Fin e) × Bool) =
          (colours y.1, true)} = i := by
      have : ({z | ((colours z.2.1, decide (z.1 < i)) : ColourToken n q (Fin e) × Bool) =
          (colours y.1, true)} : Finset (Fin e × {y : Fin q × Fin q // y.1 ≠ y.2})) =
            Finset.Iio i ×ˢ {y} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, colours.injEq,
          decide_eq_true_eq, Finset.mem_product, Finset.mem_Iio, Finset.mem_singleton,
          Subtype.ext_iff]
        exact and_comm
      rw [this, Finset.card_product, Fin.card_Iio, Finset.card_singleton, mul_one]
    have same := count eq (colours y.1, true)
    rw [size, size] at same
    rw [Fin.ext same]
  · rename_i r r'
    have same := count eq (bit true, true)
    simp only [Prod.mk.injEq, bit.injEq, decide_eq_true_eq, and_true] at same
    have below {r r' : ℕ} (le : r ≤ r') (same : #{p : Fin n × Fin q | (finProdFinEquiv p : ℕ) < r} =
        #{p : Fin n × Fin q | (finProdFinEquiv p : ℕ) < r'}) (p : Fin n × Fin q) :
        (finProdFinEquiv p : ℕ) < r ↔ (finProdFinEquiv p : ℕ) < r' := by
      have sets := Finset.eq_of_subset_of_card_le
        (Finset.monotone_filter_right (s := Finset.univ) (p := fun p : Fin n × Fin q =>
          (finProdFinEquiv p : ℕ) < r) (q := fun p => (finProdFinEquiv p : ℕ) < r')
          fun p _ hp => hp.trans_le le) same.ge
      simpa using Finset.ext_iff.mp sets p
    have all (p : Fin n × Fin q) :
        (finProdFinEquiv p : ℕ) < r ↔ (finProdFinEquiv p : ℕ) < r' := by
      rcases le_total r r' with le | le
      · exact below le same p
      · exact (below le same.symm p).symm
    funext z
    simp only [rowAnswer, all]

/-! ### The size of the tables -/

/-- **One denominator for all probabilities.** Every probability of the kernel is a multiple of
`1 / (n k q (q - 1))`, where `k` is the number of edges. -/
theorem exists_versionKernel_eq_div [Nontrivial (Fin q)] (pos : 0 < e)
    (first second : Fin e → Fin n) (h : List (ColourToken n q (Fin e) × Bool))
    (c : ColourToken n q (Fin e) × Bool) :
    ∃ j : ℕ, j ≤ n * e * (q * (q - 1)) ∧
      versionKernel first second h c = j / (n * e * (q * (q - 1)) : ℕ) := by
  have hn : 0 < n := (first ⟨0, pos⟩).pos
  have hq : 1 < q := by simpa using Fintype.one_lt_card (α := Fin q)
  have all : 0 < n * e * (q * (q - 1)) :=
    Nat.mul_pos (Nat.mul_pos hn pos) (Nat.mul_pos (by omega) (by omega))
  have pairs : Fintype.card (Fin n × Fin q) ∣ n * e * (q * (q - 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact ⟨e * (q - 1), by ring⟩
  unfold versionKernel
  cases colourRow first second (h.map Prod.fst) with
  | blank =>
    by_cases hc : c = (blank, true)
    · subst hc
      refine ⟨_, le_rfl, ?_⟩
      rw [rowLaw, Pi.single_eq_same, div_self (by exact_mod_cast all.ne')]
    · exact ⟨0, Nat.zero_le _, by rw [rowLaw, Pi.single_eq_of_ne hc]; simp⟩
  | vertices =>
    refine exists_pushMass_uniformVec_eq_div ?_ all c
    rw [Fintype.card_fin]
    exact (Nat.dvd_mul_right _ _).mul_right _
  | edges =>
    refine exists_pushMass_uniformVec_eq_div ?_ all c
    rw [Fintype.card_fin]
    exact (Nat.dvd_mul_left _ _).mul_right _
  | colourOf v => exact exists_pushMass_uniformVec_eq_div pairs all c
  | coloursOf i =>
    refine exists_pushMass_uniformVec_eq_div ?_ all c
    rw [Fintype.card_prod, Fintype.card_fin, card_colours]
    exact Nat.mul_dvd_mul_right (Nat.dvd_mul_left _ _) _
  | pairs => exact exists_pushMass_uniformVec_eq_div pairs all c
  | success r => exact exists_pushMass_uniformVec_eq_div pairs all c

/-- **One row reads one edge.** For every history there is an edge such that the law of the next
token depends on the graph only through the two ends of this edge. -/
theorem versionKernel_congr_edge [Nonempty (Fin e)]
    (h : List (ColourToken n q (Fin e) × Bool)) :
    ∃ i, ∀ first second first' second' : Fin e → Fin n, first i = first' i → second i = second' i →
      versionKernel first second h = versionKernel first' second' h := by
  unfold versionKernel
  generalize h.map Prod.fst = g
  by_cases last : ∃ x a b c p, g = [x, a, b, c, pair p]
  · obtain ⟨x, a, b, c, p, rfl⟩ := last
    obtain ⟨i, same⟩ := colourMark_congr_edge (n := n) (q := q) (E := Fin e) a b c
    refine ⟨i, fun first second first' second' h h' => ?_⟩
    simp only [colourRow, same first second first' second' h h' p]
  · refine ⟨Classical.arbitrary _, fun first second first' second' _ _ => ?_⟩
    congr 1
    unfold colourRow
    split <;> first | rfl | exact (last ⟨_, _, _, _, _, rfl⟩).elim

end WhichStep.Replay
