module

public import WhichStep.Joint.PassEnvelopeStatement
public import WhichStep.Joint.RowMean
public import WhichStep.Joint.RowRange

/-! # Recovering joint row laws from envelope masses

Given a row, record its least envelope and the answer at each history. In the reverse
direction, first choose an envelope. Draw each answer independently conditional on this
same envelope. This preserves the prescribed joint law of the envelope and each answer
at a single history. Each resulting row is covered by its chosen envelope.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability

variable {V E : Type} [Fintype V] [Fintype E] {T : ℕ}
  {K : TokenKernel V} {s : Fin T → V} {r : Fin T}
  {fits : (Fin r → V) → V → E → Prop} {mark : StepRow V r → E}

open Classical in
/-- The prescribed image of a posterior row under a covering map is LP feasible. -/
theorem PosteriorRow.envelopes_mark [DecidableEq E] {q : StepRow V r → ℝ}
    (hq : PosteriorRow K s r q) (valid : ∀ z h, fits h (z h) (mark z)) :
    ∃ x, EnvelopeLP K s r fits (pushMass mark q) x := by
  classical
  let a (e : E) (z : StepRow V r) := if mark z = e then q z else 0
  let x (e : E) (h : Fin r → V) := pushMass (fun z => z h) (a e)
  have nn (e z) : 0 ≤ a e z := by
    unfold a
    split <;> simp [hq.law.nonneg]
  refine ⟨x, ⟨⟨pushMass_nonneg mark hq.law.nonneg,
    (pushMass_sum mark q).trans hq.law.sum_eq_one⟩,
    fun e h => pushMass_nonneg _ (nn e), fun e h => pushMass_sum _ (a e), ?_, ?_, ?_⟩⟩
  · intro e b ne
    apply le_antisymm _ (pushMass_nonneg _ (nn e) b)
    by_contra! pos
    obtain ⟨z, hz, rfl⟩ := (pushMass_apply_pos_iff (nn e) (fun z => z (past s r)) b).mp pos
    exact ne (hq.recorded z (by intro no; simp [a, no] at hz))
  · intro h b
    have eq : ∑ e, x e h b = ∑ z with z h = b, q z := by
      unfold x pushMass
      rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases eq : z h = b <;> simp [a, eq]
    rw [eq]
    exact hq.cap h b
  · intro e h b no
    apply le_antisymm _ (pushMass_nonneg _ (nn e) b)
    by_contra! pos
    obtain ⟨z, hz, rfl⟩ := (pushMass_apply_pos_iff (nn e) (fun z => z h) b).mp pos
    have eq : mark z = e := by by_contra ne; simp [a, ne] at hz
    exact no (eq ▸ valid z h)

/-- Push the row law to envelopes and keep the masses of the individual answers. -/
theorem PosteriorRow.envelopes {q : StepRow V r → ℝ} (hq : PosteriorRow K s r q)
    (valid : ∀ z h, fits h (z h) (mark z)) (area : E → ℝ) :
    ∃ w x, EnvelopeLP K s r fits w x ∧ ∑ e, w e * area e = rowExpect q (area ∘ mark) := by
  classical
  obtain ⟨x, lp⟩ := hq.envelopes_mark valid
  exact ⟨pushMass mark q, x, lp, pushMass_integral mark q area⟩

namespace EnvelopeLP

variable {w : E → ℝ} {x : E → (Fin r → V) → V → ℝ}

open Classical in
/-- A component has the prescribed mass and single-answer marginals. A zero component needs
no conditional distribution. -/
theorem component (lp : EnvelopeLP K s r fits w x) (e : E) :
    ∃ p : StepRow V r → ℝ, (∀ z, 0 ≤ p z) ∧ ∑ z, p z = w e ∧
      ∀ h b, pushMass (fun z => z h) p b = x e h b := by
  classical
  by_cases zero : w e = 0
  · refine ⟨fun _ => 0, fun _ => le_rfl, by simp [zero], fun h b => ?_⟩
    have le : x e h b ≤ ∑ a, x e h a :=
      Finset.single_le_sum (fun a _ => lp.nonneg e h a) (Finset.mem_univ b)
    rw [lp.total, zero] at le
    simp [pushMass, le_antisymm le (lp.nonneg e h b)]
  let d (h : Fin r → V) (b : V) := x e h b / w e
  have law (h) : IsProbVec (d h) :=
    ⟨fun b => div_nonneg (lp.nonneg e h b) (lp.law.nonneg e), by
      unfold d
      rw [← Finset.sum_div, lp.total, div_self zero]⟩
  have prod := isProbVec_tensor law
  refine ⟨fun z => w e * tensor d z, fun z => mul_nonneg (lp.law.nonneg e) (prod.nonneg z),
    by rw [← Finset.mul_sum, prod.sum_eq_one, mul_one], fun h b => ?_⟩
  have marg := congrFun
    (pushMass_eval_tensor_of_normalized d h (fun i _ => (law i).sum_eq_one)) b
  rw [← mul_div_cancel₀ (x e h b) zero]
  change _ = w e * d h b
  rw [← marg]
  simp [pushMass, Finset.mul_sum, mul_ite]

/-- Recover an admissible posterior law. The expected cost of a row is at most the LP
objective whenever the cost of any covering envelope dominates the cost of the row. -/
theorem realize (lp : EnvelopeLP K s r fits w x) (value : StepRow V r → ℝ)
    (area : E → ℝ) (bound : ∀ z e, (∀ h, fits h (z h) e) → value z ≤ area e) :
    ∃ q, PosteriorRow K s r q ∧ rowExpect q value ≤ ∑ e, w e * area e := by
  classical
  choose p nn total marg using lp.component
  have pos (e z) (hz : p e z ≠ 0) (h) : x e h (z h) ≠ 0 := by
    rw [← marg]
    exact ((lt_of_le_of_ne (nn e z) (Ne.symm hz)).trans_le
      (le_pushMass_apply (nn e) (fun y => y h) z)).ne'
  refine ⟨fun z => ∑ e, p e z,
    ⟨⟨fun z => Finset.sum_nonneg fun e _ => nn e z, ?_⟩, ?_, ?_⟩, ?_⟩
  · rw [Finset.sum_comm]
    simp only [total, lp.law.sum_eq_one]
  · intro z hz
    by_contra ne
    apply hz
    refine Finset.sum_eq_zero fun e _ => ?_
    by_contra nz
    exact pos e z nz _ (lp.recorded e (z (past s r)) ne)
  · intro h b
    rw [Finset.sum_comm]
    have eq (e) : ∑ z with z h = b, p e z = x e h b := by
      rw [Finset.sum_filter]
      exact marg e h b
    simp_rw [eq]
    exact lp.cap h b
  · rw [rowExpect]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [← total e, Finset.sum_mul]
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases zero : p e z = 0
    · simp [zero]
    refine mul_le_mul_of_nonneg_left (bound z e fun h => ?_) (nn e z)
    exact by_contra fun no => pos e z zero h (lp.cover e h _ no)

end EnvelopeLP

private theorem exists_row_min (ne : ∃ q, PosteriorRow K s r q) (f : StepRow V r → ℝ) :
    ∃ q, PosteriorRow K s r q ∧ ∀ p, PosteriorRow K s r p → rowExpect q f ≤ rowExpect p f := by
  classical
  have cont : Continuous (fun p => rowExpect p f) := by
    unfold rowExpect
    fun_prop
  obtain ⟨q, hq, least⟩ := isCompact_posteriorRow.exists_isMinOn ne cont.continuousOn
  exact ⟨q, hq, fun _ h => least h⟩

theorem passEnvelope : PassEnvelope := by
  classical
  intro V E _ _ T K s r ne fits area mark value ε valid best lower upper
  obtain ⟨p, hp, least⟩ := exists_row_min ne value
  obtain ⟨q, hq, cheap⟩ := exists_row_min ne (area ∘ mark)
  obtain ⟨w, x, lp, eq⟩ := hq.envelopes valid area
  refine ⟨rowExpect p value, rowExpect q (area ∘ mark),
    ⟨⟨p, hp, rfl⟩, ?_⟩, ⟨⟨q, hq, rfl⟩, ?_⟩, ⟨⟨w, x, lp, eq⟩, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact least z hz
  · rintro _ ⟨z, hz, rfl⟩
    exact cheap z hz
  · rintro _ ⟨w', x', lp', rfl⟩
    obtain ⟨z, hz, cost⟩ := lp'.realize (area ∘ mark) area best
    exact (cheap z hz).trans cost
  · exact (least q hq).trans (rowExpect_mono hq fun z _ => lower z)
  · refine (cheap p hp).trans ?_
    rw [← rowExpect_const hp ε, ← rowExpect_add]
    exact rowExpect_mono hp fun z _ => upper z

end WhichStep.Joint
