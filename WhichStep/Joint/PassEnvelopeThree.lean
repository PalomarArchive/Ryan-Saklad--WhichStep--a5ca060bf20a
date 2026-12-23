module

public import WhichStep.Joint.PassEnvelopeGrid
public import WhichStep.Joint.PassEnvelopeThreeStatement
public import WhichStep.Joint.PassPropagate

/-! # Three variable depths reduce to one envelope program

The first row can send the same suffix sampler many different sets of histories.
A common optimum for all of these sets gives the row objective exactly. The LP
constructs only the first row. Its envelope is never communicated to a later step.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Quantile PassGrid

variable {V : Type} [Fintype V] {T : ℕ} {K : TokenKernel V} {s : Fin T → V}
  {g : List V → Bool} {D : Finset (Fin T)} {r u : Fin T}

section Profiles

variable [Nonempty V]

theorem passProfile_valid (hK : IsRowStochastic K) (hs : Observed K s)
    (h : Fin r → V) (b : V) : IsProfile (passProfile K s g D r u h b) := by
  classical
  unfold passProfile
  by_cases ne : (profileStarts K s D r u h b).Nonempty
  · simpa only [dite_eq_left ne] using rowQuantile_max_profile hK hs g D u ne
  · simp only [dite_eq_right ne]
    exact ⟨fun _ _ _ _ _ => le_rfl, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩

open Classical in
private theorem value_union (hK : IsRowStochastic K) (hs : Observed K s)
    (z : StepRow V r) {B : Finset (Fin u → V)} (ne : B.Nonempty)
    (eq : B = Finset.univ.biUnion fun h => profileStarts K s D r u h (z h)) :
    value (passProfile K s g D r u) z =
      ∫ t in (0 : ℝ)..1, B.sup' ne fun y => rowQuantile K s u (answerScore K s g D u) y t := by
  classical
  rw [value, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  let Q := fun y => rowQuantile K s u (answerScore K s g D u) y t
  let f := passProfile K s g D r u
  change (Finset.univ.sup' Finset.univ_nonempty fun h => f h (z h) t) = B.sup' ne Q
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun h hh => ?_
    by_cases hy : (profileStarts K s D r u h (z h)).Nonempty
    · simp only [f, passProfile, dite_eq_left hy]
      refine Finset.sup'_le _ _ fun y mem => Finset.le_sup' Q ?_
      rw [eq]
      exact Finset.mem_biUnion.mpr ⟨h, hh, mem⟩
    · simp only [f, passProfile, dite_eq_right hy]
      exact ((rowQuantile_max_profile hK hs g D u ne).2 ht).1
  · refine Finset.sup'_le _ _ fun y mem => ?_
    rw [eq] at mem
    obtain ⟨h, hh, hy⟩ := Finset.mem_biUnion.mp mem
    refine le_trans ?_ (Finset.le_sup' (fun h => f h (z h) t) hh)
    have present : (profileStarts K s D r u h (z h)).Nonempty := ⟨y, hy⟩
    simp only [f, passProfile, dite_eq_left present]
    exact Finset.le_sup' Q hy

end Profiles

open Classical in
/-- Each mean profile cost is attainable by an independent sampler. Conversely, every
sampler has pass probability at least the profile cost for its first row law. -/
theorem passProfile_costs [Inhabited V] (hK : IsRowStochastic K) (hs : Observed K s)
    (fail : g (List.ofFn s) = false) (lt : r < u) (out : u ∉ D)
    (fixed : ∀ i < r, ¬ Varies K s D i)
    (between : ∀ i : Fin T, r < i → i < u → ¬ Varies K s D i)
    (after : ∀ i j, u < i → u < j → Varies K s D i → Varies K s D j → i = j) :
    let C := {c | ∃ p, PosteriorRow K s r p ∧ ∑ z, p z * value (passProfile K s g D r u) z = c}
    let P := attainable K s (Pass g D)
    C ⊆ P ∧ ∀ b ∈ P, ∃ a ∈ C, a ≤ b := by
  classical
  obtain ⟨low, hlow, optimal⟩ := passSuffix (g := g) hK hs out after
  let f := passProfile K s g D r u
  let A := allStarts K s D r
  have reach : A.Nonempty := ⟨_, past_mem_allStarts K s D r⟩
  let B := fun z => propagate K s D u (nextStarts s D r z A)
  have ne (z) : (B z).Nonempty :=
    propagate_nonempty (n := r.val + 1) (u := u.val) lt u.isLt.le (nextStarts_nonempty z reach)
  have eq (z) : value f z = ∫ t in (0 : ℝ)..1,
      (B z).sup' (ne z) fun y => rowQuantile K s u (answerScore K s g D u) y t :=
    value_union hK hs z (ne z) (propagate_nextStarts K s D r u z A)
  have next {q : (i : Fin T) → StepRow V i → ℝ} (hq : ∀ i, PosteriorRow K s i (q i)) (z) :
      successVector s g D q (r + 1) (nextStarts s D r z A) = successVector s g D q u (B z) :=
    successVector_propagate (n := r.val + 1) (u := u.val) hs hq lt u.isLt.le
      (fun i hi hi' => between i hi hi') _
  have start {q : (i : Fin T) → StepRow V i → ℝ} (hq : ∀ i, PosteriorRow K s i (q i)) :
      rowMean q (Pass g D) = successVector s g D q r A := by
    rw [rowMean_pass hs hq fail, successVector_allStarts hs hq r.isLt.le fun i hi => fixed i hi]
  rw [attainable_eq_image hK hs]
  constructor
  · rintro _ ⟨p, hp, rfl⟩
    have valid (i) : PosteriorRow K s i (Function.update low r p i) := by
      by_cases e : i = r
      · subst i
        rw [Function.update_self]
        exact hp
      · rw [Function.update_of_ne e]
        exact hlow i
    refine ⟨Function.update low r p, valid, ?_⟩
    dsimp only
    rw [start valid, successVector_update r (hlow r).law.sum_eq_one, stepBack]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [next hlow z, (optimal _ (ne z)).2, eq z]
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨_, ⟨q r, hq r, rfl⟩, ?_⟩
    dsimp only
    rw [start hq, successVector_step r (hq r).law, stepBack]
    refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ ((hq r).law.nonneg z)
    rw [next hq z, eq z]
    exact (optimal _ (ne z)).1.2 ⟨q, hq, rfl⟩

/-- The LP covers every history before `r`. The zero profiles on unreachable histories
leave their marginals free within the usual caps. -/
theorem passEnvelopeThree : PassEnvelopeThree := by
  classical
  intro V _ _ T K hK s hs g fail D r u lt out fixed between after m hm
  obtain ⟨q, hq⟩ := exists_posteriorRow hK hs
  obtain ⟨card, estimate⟩ := passEnvelopeGrid ⟨q r, hq r⟩ hm
    (passProfile K s g D r u) (passProfile_valid hK hs)
  obtain ⟨sub, lower⟩ := passProfile_costs hK hs fail lt out fixed between after
  exact ⟨card, estimate.transfer sub lower⟩

open Classical in
/-- With at most three variable depths, only the last case needs a choice of approximation
method. The two earliest variable depths can be used as its inputs. -/
theorem variableDepth_cases [Inhabited V]
    (hK : IsRowStochastic K) (hs : Observed K s) (fail : g (List.ofFn s) = false)
    (D : Finset (Fin T)) (limit : (Finset.univ.filter (Varies K s D)).card ≤ 3)
    (M : Fin T → Fin T → Prop)
    (three : ∀ r u, r < u → u ∉ D →
      (∀ i < r, ¬ Varies K s D i) →
      (∀ i : Fin T, r < i → i < u → ¬ Varies K s D i) →
      (∀ i j, u < i → u < j → Varies K s D i → Varies K s D j → i = j) → M r u) :
    let I := Finset.univ.filter (Varies K s D)
    let A := attainable K s (Pass g D)
    (I.card ≤ 1 ∧ IsLeast A (passBound K s g D T [])) ∨
      ∃ r ∈ I, (∀ i ∈ I, r ≤ i) ∧
        ((I.card = 2 ∧ IsLeast A (quantileValue K s g D r)) ∨
          (I.card = 3 ∧ ∃ u ∈ I, r < u ∧ (∀ i ∈ I, r < i → u ≤ i) ∧ M r u)) := by
  classical
  let I := Finset.univ.filter (Varies K s D)
  change I.card ≤ 3 at limit
  have mem (i) : i ∈ I ↔ Varies K s D i := by simp [I]
  by_cases few : I.card ≤ 1
  · exact .inl ⟨few, (quantilePass hK hs fail D).1 fun i j vi vj =>
      Finset.card_le_one.mp few i ((mem i).mpr vi) j ((mem j).mpr vj)⟩
  have ne : I.Nonempty := Finset.card_pos.mp (by omega)
  let r := I.min' ne
  have hr : r ∈ I := I.min'_mem ne
  have first (i) (hi : i ∈ I) : r ≤ i := Finset.min'_le _ _ hi
  have prior (i) (hi : i < r) (vi : Varies K s D i) := hi.not_ge (first i ((mem i).mpr vi))
  let J := I.erase r
  have later (i) (hi : r < i) (vi : Varies K s D i) : i ∈ J :=
    Finset.mem_erase.mpr ⟨hi.ne', (mem i).mpr vi⟩
  have size : J.card = I.card - 1 := Finset.card_erase_of_mem hr
  refine .inr ⟨r, hr, first, ?_⟩
  by_cases two : I.card = 2
  · refine .inl ⟨two, (quantilePass hK hs fail D).2.2 r ((mem r).mp hr).1 prior ?_⟩
    exact fun i j hi hj vi vj => Finset.card_le_one.mp
      (show J.card ≤ 1 by omega) i (later i hi vi) j (later j hj vj)
  have pos : J.Nonempty := Finset.card_pos.mp (by omega)
  let u := J.min' pos
  have hu : u ∈ J := J.min'_mem pos
  obtain ⟨diff, hu'⟩ := Finset.mem_erase.mp hu
  have lt : r < u := lt_of_le_of_ne (first u hu') diff.symm
  have second (i) (hi : i ∈ I) (ri : r < i) : u ≤ i :=
    Finset.min'_le _ _ (later i ri ((mem i).mp hi))
  refine .inr ⟨show I.card = 3 by omega, u, hu', lt, second,
    three r u lt ((mem u).mp hu').1 prior ?_ ?_⟩
  · exact fun i ri iu vi => iu.not_ge (second i ((mem i).mpr vi) ri)
  · have one : (J.erase u).card ≤ 1 := by rw [Finset.card_erase_of_mem hu]; omega
    have last (i) (hi : u < i) (vi : Varies K s D i) : i ∈ J.erase u :=
      Finset.mem_erase.mpr ⟨hi.ne', later i (lt.trans hi) vi⟩
    exact fun i j hi hj vi vj => Finset.card_le_one.mp one i (last i hi vi) j (last j hj vj)

theorem threeVariableDepths : ThreeVariableDepths := by
  intro V _ _ T K hK s hs g fail D limit m hm
  exact variableDepth_cases hK hs fail D limit (fun r u =>
    Fintype.card (Grid m) ≤ 4 ^ m ∧
    GridEstimate K s r m (passProfile K s g D r u) (attainable K s (Pass g D)))
    fun r u lt out fixed between after =>
      passEnvelopeThree hK hs fail D r u lt out fixed between after hm

theorem fourSteps : FourSteps := by
  classical
  intro V _ _ K hK s hs g fail D
  have size : (Finset.univ.filter (Varies K s D)).card ≤ 3 := by
    refine (Finset.card_le_card (t := {1, 2, 3}) fun i mem => ?_).trans Finset.card_le_three
    have ne : i.val ≠ 0 := fun zero => not_varies_first zero (Finset.mem_filter.mp mem).2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact ⟨size, fun {_} hm => threeVariableDepths hK hs fail D size hm⟩

end WhichStep.Joint
