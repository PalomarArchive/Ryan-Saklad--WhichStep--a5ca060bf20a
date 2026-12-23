module

public import WhichStep.Joint.FrequencyCertificateStatement
public import WhichStep.Joint.FrequencyHard

/-! # The smallest probability of a pass has a short certificate

Given the run, the answer to the recorded history is fixed, and any answer `a` to another history
`x` has probability at most `K x a / α`. Here `α` is the probability of the recorded token at this
step. So the possible laws of a complete row are the laws below one bound for each pair of a history
and an answer (`posteriorRow_eq_capped`). If all probabilities of the kernel are multiples of
`1 / N`, then `α = j / N` for a number `j ≤ N`, and all bounds are multiples of `1 / j`
(`exists_answerCap_eq_div`).

A vertex of such a set of laws has at most one atom more than there are bounds, and Cramer's rule
gives its weights (`capped_vertex_weights_eq_div`). So vertices are short laws
(`isShortLaw_of_vertex`). Both ends of the range occur at vertices (`rowRange`).
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability
open Basic.Compatibility (cappedPolytope capped_vertex_atom_bound capped_vertex_weights_eq_div)
open scoped Finset Nat

section Caps

variable {V : Type} {T : ℕ} {K : TokenKernel V} {s : Fin T → V} {r : Fin T}

open Classical in
/-- The largest possible probability of the answer `d.2` to the history `d.1` given the run. At the
recorded history the answer is the recorded token. At any other history the probability of the
kernel is divided by the probability of the recorded token. -/
noncomputable def answerCap (K : TokenKernel V) (s : Fin T → V) (r : Fin T)
    (d : (Fin r → V) × V) : ℝ :=
  if d.1 = past s r then if d.2 = s r then 1 else 0
  else K (List.ofFn d.1) d.2 / K (before [] s r) (s r)

variable [Fintype V]

open Classical in
/-- **The possible laws of a row are the laws below the bounds `answerCap`.** -/
theorem posteriorRow_eq_capped (hK : IsRowStochastic K) (hs : Observed K s) (r : Fin T) :
    {q | PosteriorRow K s r q} = cappedPolytope
      (fun (z : StepRow V r) (d : (Fin r → V) × V) => if z d.1 = d.2 then 1 else 0)
      (answerCap K s r) := by
  have pos := hs r
  have share (q : StepRow V r → ℝ) (x : Fin r → V) (a : V) :
      ∑ z, q z * (if z x = a then 1 else 0) = ∑ z with z x = a, q z := by
    simp [Finset.sum_filter]
  ext q
  constructor
  · rintro ⟨law, recorded, cap⟩
    refine ⟨law, fun ⟨x, a⟩ => ?_⟩
    rw [share, answerCap]
    split_ifs with here fact
    · rw [← law.sum_eq_one]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun z _ _ => law.nonneg z
    · refine le_of_eq (Finset.sum_eq_zero fun z hz => ?_)
      by_contra ne
      have at_x := (Finset.mem_filter.mp hz).2
      dsimp only at here fact at_x
      exact fact (at_x ▸ here ▸ recorded z ne)
    · rw [le_div_iff₀ pos, mul_comm]
      exact cap x a
  · rintro ⟨law, caps⟩
    have below (x : Fin r → V) (a : V) : ∑ z with z x = a, q z ≤ answerCap K s r (x, a) := by
      rw [← share]
      exact caps (x, a)
    refine ⟨law, fun z ne => ?_, fun x a => ?_⟩
    · by_contra other
      have le := below (past s r) (z (past s r))
      rw [answerCap, ite_eq_left rfl, ite_eq_right other] at le
      have single := Finset.single_le_sum (f := q) (fun z _ => law.nonneg z)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ z, rfl⟩ :
          z ∈ Finset.univ.filter fun z' : StepRow V r => z' (past s r) = z (past s r))
      exact ne (le_antisymm (single.trans le) (law.nonneg z))
    · by_cases here : x = past s r
      · subst here
        have le := below (past s r) a
        rw [ofFn_past]
        by_cases fact : a = s r
        · rw [answerCap, ite_eq_left rfl, ite_eq_left fact] at le
          rw [fact] at le ⊢
          exact (mul_le_mul_of_nonneg_left le pos.le).trans (mul_one _).le
        · rw [answerCap, ite_eq_left rfl, ite_eq_right fact] at le
          exact ((mul_le_mul_of_nonneg_left le pos.le).trans (mul_zero _).le).trans
            ((hK _).nonneg a)
      · have le := below x a
        rwa [answerCap, ite_eq_right here, le_div_iff₀ pos, mul_comm] at le

/-- If all probabilities of the kernel are multiples of `1 / N`, then all bounds of step `r` are
multiples of `1 / j` for one positive number `j ≤ N`. The probability of the recorded token is
`j / N`. -/
theorem exists_answerCap_eq_div (hK : IsRowStochastic K) (hs : Observed K s) {N : ℕ}
    (multiples : ∀ h a, ∃ m : ℕ, K h a = m / N) (r : Fin T) :
    ∃ j : ℕ, 0 < j ∧ j ≤ N ∧ ∀ d, ∃ i : ℕ, answerCap K s r d = i / j := by
  obtain ⟨j, hj⟩ := multiples (before [] s r) (s r)
  have pos := hs r
  have le := (hK (before [] s r)).le_one (s r)
  rw [hj] at pos le
  have hN : (0 : ℝ) < N := by
    refine lt_of_le_of_ne (Nat.cast_nonneg N) fun zero => ?_
    rw [← zero, div_zero] at pos
    exact pos.false
  have posj : (0 : ℝ) < j := (div_pos_iff_of_pos_right hN).mp pos
  refine ⟨j, by exact_mod_cast posj, by exact_mod_cast (div_le_one hN).mp le, fun d => ?_⟩
  unfold answerCap
  split_ifs
  · exact ⟨j, (div_self posj.ne').symm⟩
  · exact ⟨0, by simp⟩
  · obtain ⟨i, hi⟩ := multiples (List.ofFn d.1) d.2
    exact ⟨i, by rw [hi, hj, div_div_div_cancel_right₀ hN.ne']⟩

/-- **Vertices are short.** Let all probabilities of the kernel be multiples of `1 / N`. Then every
vertex of the set of possible laws of a row is a short law. -/
theorem isShortLaw_of_vertex (hK : IsRowStochastic K) (hs : Observed K s) {N : ℕ}
    (multiples : ∀ h a, ∃ m : ℕ, K h a = m / N) {q : StepRow V r → ℝ}
    (vertex : q ∈ Set.extremePoints ℝ {q | PosteriorRow K s r q}) : IsShortLaw q N := by
  classical
  have law := vertex.1.law
  rw [posteriorRow_eq_capped hK hs] at vertex
  have card : Fintype.card ((Fin r → V) × V) + 1 = 1 + Fintype.card V ^ ((r : ℕ) + 1) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_succ, add_comm]
  constructor
  · have atoms := capped_vertex_atom_bound vertex
    rw [card, Fintype.card_subtype] at atoms
    refine le_trans (le_of_eq (congrArg Finset.card (Finset.filter_congr fun z _ => ?_))) atoms
    exact ⟨fun ne => (law.nonneg z).lt_of_ne' ne, fun lt => lt.ne'⟩
  · obtain ⟨j, posj, lej, caps⟩ := exists_answerCap_eq_div hK hs multiples r
    obtain ⟨Δ, posΔ, leΔ, weights⟩ :=
      capped_vertex_weights_eq_div (fun z d => by split_ifs <;> simp) posj caps vertex
    rw [card] at leΔ
    refine ⟨Δ, j, posΔ, leΔ, posj, lej, fun z => ?_⟩
    obtain ⟨i, hi⟩ := weights z
    refine ⟨i, ?_, hi⟩
    have one := law.le_one z
    have pos : (0 : ℝ) < Δ * j := by exact_mod_cast Nat.mul_pos posΔ posj
    rw [hi, div_le_one pos] at one
    exact_mod_cast one

end Caps

/-- **Both ends of the range have short certificates.** Given the run, the probabilities of a table
property over all samplers with independent steps form a closed interval. Each end is the
probability for independent rows whose laws are possible given the run and short. -/
theorem frequencyCertificate : FrequencyCertificate := by
  intro V _ _ T K hK s hs N multiples P
  obtain ⟨lo, hi, lo_vertex, hi_vertex, range⟩ := rowRange hK hs P
  exact ⟨lo, hi, fun r => ⟨(lo_vertex r).1, isShortLaw_of_vertex hK hs multiples (lo_vertex r)⟩,
    fun r => ⟨(hi_vertex r).1, isShortLaw_of_vertex hK hs multiples (hi_vertex r)⟩, range⟩

/-- **The smallest probability of blame has a short certificate.** The smallest probability that a
step passes, which is also the smallest probability that it is blamed, is the probability of a pass
for independent rows whose laws are possible given the run and short. -/
theorem blameCertificate : BlameCertificate := by
  intro V _ _ _ T K hK s hs N multiples g i
  obtain ⟨lo, hi, short, -, range⟩ := frequencyCertificate hK hs multiples (Pass g {i})
  have least : IsLeast (attainable K s (Pass g {i})) (rowMean lo (Pass g {i})) := by
    obtain ⟨q, hq⟩ := exists_posteriorRow hK hs
    have some : rowMean q (Pass g {i}) ∈ attainable K s (Pass g {i}) := by
      rw [attainable_eq_image hK hs]
      exact ⟨q, hq, rfl⟩
    rw [range] at some ⊢
    exact isLeast_Icc (some.1.trans some.2)
  exact ⟨lo, short, least, fun v member => (isLeast_stepChances_iff K s g i v member _).mpr least⟩

end WhichStep.Joint
