module

public import WhichStep.Replay.BlankSteps
public import WhichStep.Replay.RescuePaddingStatement
public import WhichStep.Replay.RescueRecursionZero

/-! # Colourings and rescues: every number of later steps from five on, and the size of the tables

`RescueThreeColours.lean` builds a kernel from a graph. The run and the replay have five later
steps, and some sampler makes the change rescue no run exactly when the graph has a proper
colouring. After five later steps this kernel only gives the token `blank`. So the same kernel can
be used for `m ≥ 5` later steps, if the outcome reads the sixth token (`sixthBit`).

* `zero_mem_pairValues_iff_colouring`: some sampler makes the change save no run, exactly when some
  colouring gives the two ends of every edge different colours.
* `saves_all_mem_pairValues_iff_colouring`: for the outcome `oppositeSixthBit`, some sampler makes
  the change save all failed runs, exactly in the same case.
* `isLeast_pairValues_badEdges`: the least chance that the change saves the run is the least number
  of edges with two ends of the same colour, divided by `q ^ 2 n ^ 3 k`.
* `card_colourToken`, `exists_colourKernel_eq_div`, `colourKernel_congr_edge`: the number of tokens,
  the common denominator of all probabilities, and the part of the graph that one row reads.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Probability (bernoulliVec pushMass pushMass_uniformVec_apply uniformVec)

universe u

variable {n q : ℕ} {E : Type u} [DecidableEq E]

open ColourToken

/-! ### An outcome that reads the sixth token -/

/-- The outcome that is `1` if the sixth token is the bit `1`, and `0` otherwise. -/
def sixthBit (h : List (ColourToken n q E)) : ℝ :=
  if h[5]? = some (bit true) then 1 else 0

/-- The outcome with the opposite meaning after the change. A transcript that starts with the bit
`1` succeeds if its sixth token is not the bit `1`. Every other transcript succeeds if its sixth
token is the bit `1`. -/
def oppositeSixthBit (h : List (ColourToken n q E)) : ℝ :=
  if h.head? = some (bit true) then 1 - sixthBit h else sixthBit h

/-- The outcome has the values `0` and `1`. -/
theorem sixthBit_eq_zero_or_one (h : List (ColourToken n q E)) :
    sixthBit h = 0 ∨ sixthBit h = 1 := by
  unfold sixthBit
  split_ifs <;> simp

/-- The outcome has the values `0` and `1`. -/
theorem oppositeSixthBit_eq_zero_or_one (h : List (ColourToken n q E)) :
    oppositeSixthBit h = 0 ∨ oppositeSixthBit h = 1 := by
  unfold oppositeSixthBit
  rcases sixthBit_eq_zero_or_one h with e | e <;> split_ifs <;> simp [e]

/-- For a transcript that starts with six tokens `w`, the outcome reads the last token of `w`. -/
theorem sixthBit_append {w : List (ColourToken n q E)} (x : List (ColourToken n q E))
    (hw : w.length = 6) : sixthBit (w ++ x) = lastIs (bit true) w := by
  rw [sixthBit, lastIs, List.getElem?_append_left (by omega), List.getLast?_eq_getElem?, hw]

/-- For a transcript that starts with six tokens `w`, the opposite outcome reads only `w`. -/
theorem oppositeSixthBit_append {w : List (ColourToken n q E)} (x : List (ColourToken n q E))
    (hw : w.length = 6) : oppositeSixthBit (w ++ x) = oppositeOutcome w := by
  have head : (w ++ x).head? = w.head? := by
    cases w with
    | nil => simp at hw
    | cons a w => rfl
  rw [oppositeSixthBit, oppositeOutcome, sixthBit_append x hw, head]

/-! ### Every number of later steps from five on -/

section Values

variable [Fintype E] {first second : E → Fin n} {m : ℕ}

/-- The steps after the fifth do not change the values that occur. -/
theorem pairValues_sixthBit [Nonempty (Fin n)] [Nontrivial (Fin q)] [Nonempty E] (five : 5 ≤ m) :
    pairValues (colourKernel (q := q) first second) (rescues sixthBit) m [bit false] [bit true] =
      pairValues (colourKernel (q := q) first second) (rescues (lastIs (bit true))) 5 [bit false]
        [bit true] := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le five
  exact pairValues_add_of_readsFirst (m := 5) (h := [bit false]) (h' := [bit true])
    isRowStochastic_colourKernel rfl
    (readsFirst_rescues (fun _ x hw => sixthBit_append x hw) fun _ x hw => sixthBit_append x hw) j

/-- The steps after the fifth do not change the values that occur for the opposite outcome. -/
theorem pairValues_oppositeSixthBit [Nonempty (Fin n)] [Nontrivial (Fin q)] [Nonempty E]
    (five : 5 ≤ m) :
    pairValues (colourKernel (q := q) first second) (rescues oppositeSixthBit) m [bit false]
        [bit true] =
      pairValues (colourKernel (q := q) first second) (rescues oppositeOutcome) 5 [bit false]
        [bit true] := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le five
  exact pairValues_add_of_readsFirst (m := 5) (h := [bit false]) (h' := [bit true])
    isRowStochastic_colourKernel rfl
    (readsFirst_rescues (fun _ x hw => oppositeSixthBit_append x hw) fun _ x hw =>
      oppositeSixthBit_append x hw) j

/-- **Saving no run, for every number of later steps from five on.** Let there be an edge and at
least two colours. For some sampler with this kernel the change saves the run with probability zero
if and only if some colouring gives the two ends of every edge different colours. -/
theorem zero_mem_pairValues_iff_colouring [Nontrivial (Fin q)] [Nonempty E] (five : 5 ≤ m) :
    (0 : ℝ) ∈ pairValues (colourKernel (q := q) first second) (rescues sixthBit) m [bit false]
        [bit true] ↔ ∃ χ : Fin n → Fin q, ∀ e, χ (first e) ≠ χ (second e) := by
  have _ : Nonempty (Fin n) := ⟨first (Classical.arbitrary E)⟩
  rw [pairValues_sixthBit five]
  exact exists_sampler_iff_colouring

/-- **Saving all failed runs, for every number of later steps from five on.** Let there be an edge
and at least two colours, and take the outcome `oppositeSixthBit`. For some sampler with this kernel
the chance that the change saves the run is as large as the chance that the run fails, which is
`1 - value`, if and only if some colouring gives the two ends of every edge different colours. -/
theorem saves_all_mem_pairValues_iff_colouring [Nontrivial (Fin q)] [Nonempty E] (five : 5 ≤ m) :
    1 - value (colourKernel (q := q) first second) oppositeSixthBit m [bit false] ∈
        pairValues (colourKernel (q := q) first second) (rescues oppositeSixthBit) m [bit false]
          [bit true] ↔ ∃ χ : Fin n → Fin q, ∀ e, χ (first e) ≠ χ (second e) := by
  have _ : Nonempty (Fin n) := ⟨first (Classical.arbitrary E)⟩
  have hK := isRowStochastic_colourKernel (q := q) (first := first) (second := second)
  rw [pairValues_oppositeSixthBit five, ← exists_sampler_iff_colouring]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le five
  rw [value_add_of_reads hK (fun _ x hw => oppositeSixthBit_append x hw) j]
  refine exists_congr fun U => exists_congr fun _ => exists_congr fun μ => exists_congr fun f =>
    and_congr_right fun _ => and_congr_right fun hf => ?_
  have sum := pairMean_rescues_add_opposite hf (g := oppositeOutcome) (g' := lastIs (bit true)) 5
    (h := [bit false]) (h' := [bit true]) (by simp) (fun w => by simp [oppositeOutcome])
    fun w => by simp [oppositeOutcome]
  constructor <;> intro h <;> linarith

/-- **The least value, for every number of later steps from five on.** Let there be an edge and at
least two colours. The least probability with which the change saves the run, over all samplers with
this kernel, is the least number of edges with two ends of the same colour, over all colourings with
`q` colours, divided by `q ^ 2 n ^ 3 k`. Here `k` is the number of edges. -/
theorem isLeast_pairValues_badEdges [Nontrivial (Fin q)] [Nonempty E] (five : 5 ≤ m) :
    IsLeast (pairValues (colourKernel (q := q) first second) (rescues sixthBit) m [bit false]
      [bit true]) ((⨅ χ : Fin n → Fin q, badEdges first second χ : ℕ) /
        (q ^ 2 * n ^ 3 * Fintype.card E)) := by
  have _ : Nonempty (Fin n) := ⟨first (Classical.arbitrary E)⟩
  rw [pairValues_sixthBit five]
  constructor
  · obtain ⟨χ, hχ⟩ := exists_eq_ciInf_of_finite
      (f := fun χ : Fin n → Fin q => badEdges first second χ)
    rw [← hχ]
    exact exists_sampler_rescue_eq_badEdges χ
  · rintro _ ⟨U, _, μ, f, _, hf, rfl⟩
    exact le_rescue_of_le_badEdges hf fun χ => ciInf_le (OrderBot.bddBelow _) χ

/-- **The recursion returns zero, for every number of later steps from five on.** Let there be an
edge and at least two colours, and let every edge have two different ends. Then the recursion over
pairs of histories gives the lower bound `0`. -/
theorem pairLow_sixthBit_eq_zero [Nontrivial (Fin q)] [Nonempty E] (five : 5 ≤ m)
    (ends : ∀ e, first e ≠ second e) :
    pairLow (fun h => {colourKernel (q := q) first second h})
      (fun h => {colourKernel first second h}) (rescues sixthBit) m [bit false] [bit true] = 0 := by
  have _ : Nonempty (Fin n) := ⟨first (Classical.arbitrary E)⟩
  have hK := isRowStochastic_colourKernel (q := q) (first := first) (second := second)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le five
  have rows (g : List (ColourToken n q E)) :
      ({colourKernel first second g} : Set (ColourToken n q E → ℝ)).Nonempty ∧
        ∀ p ∈ ({colourKernel first second g} : Set (ColourToken n q E → ℝ)),
          Basic.Probability.IsProbVec p :=
    ⟨singleton_nonempty _, fun p hp => by rw [mem_singleton_iff.mp hp]; exact hK g⟩
  rw [pairLow_add_of_readsFirst (fun g _ => rows g) (fun g _ => rows g)
    (readsFirst_rescues (fun _ x hw => sixthBit_append x hw) fun _ x hw => sixthBit_append x hw) j]
  exact pairLow_colourKernel_eq_zero ends

end Values

/-! ### The size of the tables -/

section Size

omit [DecidableEq E] in
/-- The number of tokens. -/
theorem card_colourToken [Fintype E] :
    Fintype.card (ColourToken n q E) = 3 + n + Fintype.card E + q + q ^ 2 + n * q := by
  rw [← Fintype.card_congr (proxy_equiv% (ColourToken n q E))]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin,
    Fintype.card_bool]
  ring

private theorem exists_div_of_dvd {a d N : ℕ} (le : a ≤ d) (dvd : d ∣ N) (pos : 0 < N) :
    ∃ j : ℕ, j ≤ N ∧ (a / d : ℝ) = j / N := by
  obtain ⟨c, rfl⟩ := dvd
  have hc : (c : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_left pos).ne'
  exact ⟨a * c, Nat.mul_le_mul_right c le, by push_cast; rw [mul_div_mul_right _ _ hc]⟩

/-- If a uniform draw has one of `N'` values and `N'` divides `N`, then every function of the draw
has probabilities that are multiples of `1 / N`. -/
theorem exists_pushMass_uniformVec_eq_div {X V : Type*} [Fintype X] [DecidableEq V]
    {e : X → V} {N : ℕ} (dvd : Fintype.card X ∣ N) (pos : 0 < N) (b : V) :
    ∃ j : ℕ, j ≤ N ∧ pushMass e (uniformVec X) b = j / N := by
  classical
  rw [pushMass_uniformVec_apply]
  exact exists_div_of_dvd (Finset.card_le_univ _) dvd pos

/-- The number of ordered pairs of different colours. -/
theorem card_colours : Fintype.card {y : Fin q × Fin q // y.1 ≠ y.2} = q * (q - 1) := by
  have eq : ({y | y.1 ≠ y.2} : Finset (Fin q × Fin q)) = Finset.univ.offDiag := by
    ext y
    simp
  rw [Fintype.card_subtype, eq, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
    Nat.mul_sub_one]

/-- **One denominator for all probabilities.** Every probability of the kernel is a multiple of
`1 / (n k q (q - 1))`, where `k` is the number of edges. -/
theorem exists_colourKernel_eq_div [Fintype E] [Nontrivial (Fin q)] [Nonempty E]
    (first second : E → Fin n) (h : List (ColourToken n q E)) (c : ColourToken n q E) :
    ∃ j : ℕ, j ≤ n * Fintype.card E * (q * (q - 1)) ∧
      colourKernel (q := q) first second h c = j / (n * Fintype.card E * (q * (q - 1)) : ℕ) := by
  have hn : 0 < n := (first (Classical.arbitrary E)).pos
  have hE : 0 < Fintype.card E := Fintype.card_pos
  have hq : 1 < q := by simpa using Fintype.one_lt_card (α := Fin q)
  have pos : 0 < n * Fintype.card E * (q * (q - 1)) :=
    Nat.mul_pos (Nat.mul_pos hn hE) (Nat.mul_pos (by omega) (by omega))
  have two : 2 ∣ n * Fintype.card E * (q * (q - 1)) :=
    (Nat.even_mul_pred_self q).two_dvd.mul_left _
  have pairs : n * q ∣ n * Fintype.card E * (q * (q - 1)) :=
    ⟨Fintype.card E * (q - 1), by ring⟩
  unfold colourKernel
  split
  · rw [Basic.Probability.fairCoin_eq_uniformVec]
    exact exists_pushMass_uniformVec_eq_div (by simpa using two) pos c
  · exact exists_pushMass_uniformVec_eq_div
      (by rw [Fintype.card_fin]; exact (Nat.dvd_mul_right _ _).mul_right _) pos c
  · exact exists_pushMass_uniformVec_eq_div ((Nat.dvd_mul_left _ _).mul_right _) pos c
  · exact exists_pushMass_uniformVec_eq_div
      (by rw [Fintype.card_fin]; exact (Nat.dvd_mul_right _ _).mul_left _) pos c
  · exact exists_pushMass_uniformVec_eq_div (by rw [card_colours]; exact Nat.dvd_mul_left _ _) pos c
  · exact exists_pushMass_uniformVec_eq_div
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact pairs) pos c
  · rename_i x a b d p
    have le := number_add_mark_le (first := first) (second := second) a b d p
    set r := (finProdFinEquiv p : ℕ) + (colourMark first second a b d p).toNat with hr
    have cast : ((finProdFinEquiv p : ℕ) + (colourMark first second a b d p).toNat : ℝ) /
        (n * q) = (r : ℝ) / (n * q : ℕ) := by push_cast [hr]; rfl
    have ne : ((n * q : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hn (by omega)).ne'
    rw [cast]
    have value : pushMass bit (bernoulliVec ((r : ℝ) / (n * q : ℕ))) c =
        if c = bit true then (r : ℝ) / (n * q : ℕ)
        else if c = bit false then ((n * q - r : ℕ) : ℝ) / (n * q : ℕ) else 0 := by
      rw [Nat.cast_sub le, sub_div, div_self ne]
      rcases c with _ | _ | _ | _ | _ | _ | (_ | _) <;> simp [pushMass, bernoulliVec]
    rw [value]
    split_ifs
    · exact exists_div_of_dvd le pairs pos
    · exact exists_div_of_dvd (Nat.sub_le _ _) pairs pos
    · exact ⟨0, Nat.zero_le _, by simp⟩
  · by_cases hc : c = blank
    · subst hc
      refine ⟨_, le_rfl, ?_⟩
      rw [Pi.single_eq_same, div_self (by exact_mod_cast pos.ne')]
    · exact ⟨0, Nat.zero_le _, by rw [Pi.single_eq_of_ne hc]; simp⟩

omit [DecidableEq E] in
/-- For any three tokens there is one edge whose ends decide all marks. -/
theorem colourMark_congr_edge [Nonempty E] (a b c : ColourToken n q E) :
    ∃ e, ∀ first second first' second' : E → Fin n, first e = first' e → second e = second' e →
      ∀ p, colourMark first second a b c p = colourMark first' second' a b c p := by
  cases b with
  | edge e =>
    refine ⟨e, fun _ _ _ _ h h' p => ?_⟩
    cases a <;> cases c <;> simp [colourMark, h, h']
  | _ => exact ⟨Classical.arbitrary E, fun _ _ _ _ _ _ p => by cases a <;> cases c <;> rfl⟩

/-- **One row reads one edge.** For every history there is an edge such that the law of the next
token depends on the graph only through the two ends of this edge. -/
theorem colourKernel_congr_edge [Fintype E] [Nonempty E] (h : List (ColourToken n q E)) :
    ∃ e, ∀ first second first' second' : E → Fin n, first e = first' e → second e = second' e →
      colourKernel first second h = colourKernel first' second' h := by
  by_cases last : ∃ x a b c p, h = [x, a, b, c, pair p]
  · obtain ⟨x, a, b, c, p, rfl⟩ := last
    obtain ⟨e, same⟩ := colourMark_congr_edge a b c
    refine ⟨e, fun first second first' second' h h' => ?_⟩
    simp only [colourKernel, same first second first' second' h h' p]
  · refine ⟨Classical.arbitrary E, fun first second first' second' _ _ => ?_⟩
    unfold colourKernel
    split <;> first | rfl | exact (last ⟨_, _, _, _, _, rfl⟩).elim

end Size

/-- **From five later steps on, the exact range encodes colourings with three colours.** The kernel
is `colourKernel` for the ends of the listed edges, and the outcomes are `sixthBit` and
`oppositeSixthBit`. -/
theorem rescueEncodesColourings : RescueEncodesColourings := by
  intro k n e pos
  have _ : Nonempty (Fin e) := ⟨⟨0, pos⟩⟩
  have five : 5 ≤ k + 5 := Nat.le_add_left 5 k
  refine ⟨ColourToken n 3 (Fin e), inferInstance, inferInstance,
    fun G => colourKernel (fun i => (G i).1) fun i => (G i).2, sixthBit, oppositeSixthBit,
    bit false, bit true, ?_, by simp, sixthBit_eq_zero_or_one, oppositeSixthBit_eq_zero_or_one,
    fun G => ⟨?_, fun h c => ?_⟩, fun h => ?_, fun G => ⟨zero_mem_pairValues_iff_colouring five,
      saves_all_mem_pairValues_iff_colouring five, ?_, pairLow_sixthBit_eq_zero five⟩⟩
  · rw [card_colourToken, Fintype.card_fin]
    ring
  · have _ : Nonempty (Fin n) := ⟨(G ⟨0, pos⟩).1⟩
    exact isRowStochastic_colourKernel
  · obtain ⟨j, hj, eq⟩ := exists_colourKernel_eq_div (q := 3) (fun i => (G i).1)
      (fun i => (G i).2) h c
    rw [Fintype.card_fin] at hj eq
    refine ⟨j, hj.trans (le_of_eq (by ring)), eq.trans ?_⟩
    push_cast
    ring_nf
  · obtain ⟨i, same⟩ := colourKernel_congr_edge (n := n) (q := 3) h
    exact ⟨i, fun G G' eq => same _ _ _ _ (congrArg Prod.fst eq) (congrArg Prod.snd eq)⟩
  · have least := isLeast_pairValues_badEdges (q := 3) (first := fun i => (G i).1)
      (second := fun i => (G i).2) five
    rw [Fintype.card_fin] at least
    have nine : ((3 : ℕ) : ℝ) ^ 2 * n ^ 3 * e = 9 * n ^ 3 * e := by norm_num
    rw [nine] at least
    exact least

end WhichStep.Replay
