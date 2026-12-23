module

public import WhichStep.Replay.OrderedChances
public import WhichStep.Replay.RescueThreeColours

/-! # The recursion over pairs of histories does not see the graph

`RescueThreeColours.lean` builds a kernel from a graph. Under this kernel the change saves the run
with a probability that counts edges with two ends of the same colour. So for many graphs this
probability is positive for every sampler. The recursion over pairs of histories returns the lower
bound `0` for every graph in which each edge has two different ends
(`pairLow_colourKernel_eq_zero`).

The reason is that the recursion may use another sampler for every pair of histories. After two
later steps the run has drawn a vertex and the replay an edge. This one edge has a colouring in
which its two ends differ, and the sampler for this colouring never saves the run after this vertex
and this edge (`pairLow_vertex_edge_nonpos`).
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Probability (IsRowStochastic isCoupling_mul isProbVec_uniformVec permuteDistinctPair
  pushMass pushMass_fst_uniformVec pushMass_id toMeasure uniformVec)
open Basic.Sequence (TokenKernel)

universe u

/-- If the lower end of the recursion is at most zero after all pairs of next tokens that the two
rows allow, then it is at most zero one step earlier. -/
theorem pairLow_succ_nonpos {V : Type u} [Fintype V] {K : TokenKernel V} (hK : IsRowStochastic K)
    {c : List V → List V → ℝ} {n : ℕ} {h h' : List V}
    (next : ∀ b b', K h b ≠ 0 → K h' b' ≠ 0 →
      pairLow (fun g => {K g}) (fun g => {K g}) c n (h ++ [b]) (h' ++ [b']) ≤ 0) :
    pairLow (fun g => {K g}) (fun g => {K g}) c (n + 1) h h' ≤ 0 := by
  have joint := isCoupling_mul (hK h) (hK h')
  refine (pairLow_succ_le (fun p hp => by rw [mem_singleton_iff.mp hp]; exact hK h)
    (mem_singleton _) (mem_singleton _) joint c n).trans
    (Finset.sum_nonpos fun b _ => Finset.sum_nonpos fun b' _ => ?_)
  by_cases zero : K h b * K h' b' = 0
  · rw [zero, zero_mul]
  · exact mul_nonpos_of_nonneg_of_nonpos (joint.nonneg b b')
      (next b b' (left_ne_zero_of_mul zero) (right_ne_zero_of_mul zero))

/-- A token that `e x` has with positive probability, for a draw `x`, is one of the tokens `e x`. -/
theorem exists_of_pushMass_ne_zero {X V : Type*} [Fintype X] [DecidableEq V] {e : X → V}
    {p : X → ℝ} {b : V} (ne : pushMass e p b ≠ 0) : ∃ x, b = e x := by
  by_contra! none
  exact ne (Finset.sum_eq_zero fun x _ => ite_eq_right (none x).symm)

/-- A token that a certain law allows is the certain token. -/
private theorem eq_of_single_ne_zero {V : Type*} [DecidableEq V] {a b : V}
    (ne : (Pi.single a 1 : V → ℝ) b ≠ 0) : b = a := by
  by_contra h
  exact ne (Pi.single_eq_of_ne h 1)

variable {n q : ℕ} {E : Type u} [DecidableEq E] [Fintype E] {first second : E → Fin n}

open ColourToken

/-- **One vertex and one edge.** The run has drawn the vertex `v` and the replay the edge `e`, and
three steps are left. If the two ends of `e` are different, then the lower end of the recursion is
at most zero for this pair of histories. -/
theorem pairLow_vertex_edge_nonpos [Nontrivial (Fin q)] (v : Fin n) {e : E}
    (ends : first e ≠ second e) :
    pairLow (fun h => {colourKernel (q := q) first second h})
      (fun h => {colourKernel first second h}) (rescues (lastIs (bit true))) 3 (runAt v)
        (replayAt e) ≤ 0 := by
  have _ : Nonempty E := ⟨e⟩
  have _ : Nonempty (Fin n) := ⟨v⟩
  obtain ⟨c, c', ne⟩ := exists_pair_ne (Fin q)
  -- a colouring for the edge `e` alone
  let χ : Fin n → Fin q := fun w => if w = first e then c else c'
  let ψ : E → {y : Fin q × Fin q // y.1 ≠ y.2} := fun _ => ⟨(c, c'), ne⟩
  let _ : MeasurableSpace (ColourNoise n q E) := ⊤
  have _ : MeasurableSingletonClass (ColourNoise n q E) := ⟨fun _ => trivial⟩
  let μ := toMeasure (uniformVec (ColourNoise n q E)) isProbVec_uniformVec
  let f := colourSampler first second χ ψ
  have hf (T : ℕ) : IsSampler (colourKernel first second) T μ f :=
    ⟨fun _ _ => (Set.toFinite _).measurableSet, fun h _ => colourSampler_calibrated h⟩
  have law := isCalibrated_part
    (pushMass_fst_uniformVec (α := Fin n × Fin q) (β := E × Equiv.Perm (Fin q) × Bool)) id
  rw [pushMass_id] at law
  have last (z : ColourNoise n q E) : pairMean μ f (rescues (lastIs (bit true))) 2
      (runAt v ++ [f (runAt v) z]) (replayAt e ++ [f (replayAt e) z]) = 0 := by
    have none : marks first second v e (z.2.2.1 (χ v)) (permuteDistinctPair (ψ e) z.2.2.1).1 =
        0 := by
      have total := sum_marks_of_first (first := first) (second := second)
        (fun v => z.2.2.1 (χ v)) e (y := (permuteDistinctPair (ψ e) z.2.2.1).1)
        (by simp [χ, ψ, permuteDistinctPair])
      rw [ite_eq_left (by simp [χ, ψ, permuteDistinctPair, ends.symm])] at total
      exact Finset.sum_eq_zero_iff.mp total v (Finset.mem_univ v)
    have hx : f (runAt v) z = colour (z.2.2.1 (χ v)) := rfl
    have hy : f (replayAt e) z = colours (permuteDistinctPair (ψ e) z.2.2.1).1 := rfl
    rw [hx, hy]
    refine (lastTwo_eq_card_div_sq (g := lastIs (bit true)) (hf 6).fibres finProdFinEquiv
      (pick := pair) (φ := colourMark first second (vertex v) blank (colour (z.2.2.1 (χ v))))
      (φ' := colourMark first second blank (edge e)
        (colours (permuteDistinctPair (ψ e) z.2.2.1).1))
      (fun _ => (Set.toFinite _).measurableSet) law (fun _ => rfl) (fun _ => rfl)
      (fun u z' => ?_) (fun u z' => ?_)).trans ?_
    · rw [lastIs_append]
      change (if (bit (decide _) : ColourToken n q E) = bit true then (1 : ℝ) else 0) = _
      simp
    · rw [lastIs_append]
      change (if (bit (decide _) : ColourToken n q E) = bit true then (1 : ℝ) else 0) = _
      simp
    · change ((marks first second v e (z.2.2.1 (χ v)) (permuteDistinctPair (ψ e) z.2.2.1).1 : ℕ) :
        ℝ) / _ = 0
      rw [none, Nat.cast_zero, zero_div]
  have zero : pairMean μ f (rescues (lastIs (bit true))) 3 (runAt v) (replayAt e) = 0 := by
    rw [pairMean_succ (hf 6).fibres]
    simp_rw [last]
    exact integral_zero _ _
  exact (pairMean_mem_Icc (m := 3) (h := runAt v) (h' := replayAt e) isRowStochastic_colourKernel _
    rfl (hf _)).1.trans zero.le

/-- **The recursion returns zero for every graph.** Let there be an edge and at least two colours,
and let every edge have two different ends. Then the recursion over pairs of histories gives the
lower bound `0` for the chance that the change saves the run. -/
theorem pairLow_colourKernel_eq_zero [Nontrivial (Fin q)] [Nonempty E]
    (ends : ∀ e, first e ≠ second e) :
    pairLow (fun h => {colourKernel (q := q) first second h})
      (fun h => {colourKernel first second h}) (rescues (lastIs (bit true))) 5 [bit false]
        [bit true] = 0 := by
  have _ : Nonempty (Fin n) := ⟨first (Classical.arbitrary E)⟩
  have hK := isRowStochastic_colourKernel (q := q) (first := first) (second := second)
  refine le_antisymm (pairLow_succ_nonpos hK fun b b' hb hb' => ?_)
    ((le_max_left _ _).trans (max_zero_sub_le_pairLow hK (fun h => ?_) 5 _ _))
  · obtain ⟨v, rfl⟩ := exists_of_pushMass_ne_zero (e := vertex) hb
    obtain rfl := eq_of_single_ne_zero (a := blank) hb'
    refine pairLow_succ_nonpos hK fun b b' hb hb' => ?_
    obtain rfl := eq_of_single_ne_zero (a := blank) hb
    obtain ⟨e, rfl⟩ := exists_of_pushMass_ne_zero (e := edge) hb'
    exact pairLow_vertex_edge_nonpos v (ends e)
  · unfold lastIs
    split_ifs <;> simp

end WhichStep.Replay
