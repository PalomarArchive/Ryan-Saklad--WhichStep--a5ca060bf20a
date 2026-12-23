module

public import WhichStep.Joint.NessRow
public import WhichStep.Joint.RowLawStatement

/-! # Conditional probabilities of table properties are those of independent rows

The event of the recorded run puts one condition on the input of every step. So the inputs stay
independent given the run, and the complete rows of the steps are independent as well. The law of
one row satisfies the constraints of `PosteriorRow` (`posteriorRow_rowLaw`).

Conversely, let such laws `q r` be given. At step `r` draw a complete row from `q r` with the
probability `α` of the recorded token. On the remaining mass draw the answers independently from
what is left of their laws (`exists_table_extension`). This gives a sampler with the row laws `q`
(`exists_sampler_of_rowLaws`).
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Basic.Sampling Replay
open Basic.Compatibility (tablePolytope independent_mem_tablePolytope)

/-! ### Laws of a table given one of its answers -/

section Tables

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

/-- **Every capped law of a table is a conditional law.** Let the answer to question `i` have the
law `p i`, and let the answer `b` to question `c` have positive probability. Take any law `q` of
whole tables that gives the answer `b` to `c`, and gives the answer `a` to `i` with probability at
most `p i a / p c b`. Then some law `m` of tables has the answer laws `p` and, given the answer `b`
to `c`, the conditional law `q`. -/
theorem exists_table_extension {p : I → V → ℝ} (hp : IsRowStochastic p) {c : I} {b : V}
    (pos : 0 < p c b) {q : (I → V) → ℝ} (law : IsProbVec q) (recorded : ∀ z, q z ≠ 0 → z c = b)
    (cap : ∀ i a, p c b * pushMass (fun z => z i) q a ≤ p i a) :
    ∃ m ∈ tablePolytope p, ∀ z, z c = b → m z = p c b * q z := by
  let used (i : I) (a : V) : ℝ := pushMass (fun z : I → V => z i) q a
  have total (i : I) : ∑ a, used i a = 1 := (pushMass_sum _ _).trans law.sum_eq_one
  rcases eq_or_lt_of_le ((hp c).le_one b) with one | lt
  · -- the answer is certain, so `q` itself has the right answer laws
    refine ⟨q, ⟨law.nonneg, law.sum_eq_one, fun i a => ?_⟩, fun z _ => by rw [one, one_mul]⟩
    have le (a : V) (_ : a ∈ Finset.univ) : used i a ≤ p i a := by
      have := cap i a
      rwa [one, one_mul] at this
    exact (Finset.sum_eq_sum_iff_of_le le).mp ((total i).trans (hp i).sum_eq_one.symm) a
      (Finset.mem_univ a)
  have rest : 0 < 1 - p c b := sub_pos.mpr lt
  let left (i : I) (a : V) : ℝ := (p i a - p c b * used i a) / (1 - p c b)
  have hleft : IsRowStochastic left := fun i =>
    ⟨fun a => div_nonneg (sub_nonneg.mpr (cap i a)) rest.le, by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, total, (hp i).sum_eq_one,
        mul_one, div_self rest.ne']⟩
  obtain ⟨nonneg, sum, marginal⟩ := independent_mem_tablePolytope left hleft
  refine ⟨fun z => p c b * q z + (1 - p c b) * ∏ i, left i (z i), ⟨fun z => ?_, ?_, fun i a => ?_⟩,
    fun z hz => ?_⟩
  · exact add_nonneg (mul_nonneg pos.le (law.nonneg z)) (mul_nonneg rest.le (nonneg z))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, law.sum_eq_one, sum]
    ring
  · have split : pushMass (fun z : I → V => z i)
        (fun z => p c b * q z + (1 - p c b) * ∏ i, left i (z i)) a =
        p c b * used i a + (1 - p c b) * left i a := by
      rw [← marginal i a]
      simp only [pushMass, used, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> simp
    rw [split, mul_div_cancel₀ _ rest.ne']
    ring
  · have all : used c b = 1 := by
      rw [← law.sum_eq_one]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases h : z c = b
      · simp [h]
      · simp only [h, ite_false]
        exact (not_not.mp fun ne => h (recorded z ne)).symm
    have zero : ∏ i, left i (z i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ c) (by simp [left, hz, all])
    change p c b * q z + (1 - p c b) * ∏ i, left i (z i) = _
    rw [zero, mul_zero, add_zero]

end Tables

/-! ### Rows of a sampler -/

section Rows

variable {V Ω : Type} {T : ℕ} {f : List V → Ω → V}

/-- The complete row that the input `w` gives for the histories of length `r`. -/
def rowOf (f : List V → Ω → V) (r : ℕ) (w : Ω) : StepRow V r := fun x => f (List.ofFn x) w

theorem ofFn_past (s : Fin T → V) (r : Fin T) : List.ofFn (past s r) = before [] s r :=
  prior_history s r

/-- The assembled table reads the row of step `r` at the histories of length `r`. -/
theorem assembled_ofFn [Inhabited V] (z : (r : Fin T) → StepRow V r) (r : Fin T)
    (x : Fin r → V) : assembled z (List.ofFn x) = z r x := by
  have general (h : List V) (lt : h.length < T) (e : r.val = h.length) :
      z ⟨h.length, lt⟩ h.get = z r (h.get ∘ Fin.cast e) := by
    obtain ⟨r, hr⟩ := r
    dsimp only at e
    subst e
    rfl
  have len : r.val = (List.ofFn x).length := List.length_ofFn.symm
  have lt : (List.ofFn x).length < T := len ▸ r.isLt
  rw [assembled, dite_eq_left lt, general _ lt len]
  congr 1
  funext j
  simp

/-- The response table of a sampler consists of the rows that the inputs of the steps give. -/
theorem response_eq_assembled [Inhabited V] (f : List V → Ω → V) (w : Fin T → Ω) :
    response f w = assembled fun r => rowOf f r (w r) := by
  funext h
  by_cases lt : h.length < T
  · simp only [response, assembled, lt, dite_true, rowOf]
    rw [List.ofFn_get]
  · simp only [response, assembled, lt, dite_false]

variable [MeasurableSpace Ω] {μ : Measure Ω}

/-- The law of the complete row of step `r`, given that the input of this step reproduces the
recorded token at the recorded history. -/
noncomputable def rowLaw (μ : Measure Ω) (f : List V → Ω → V) (s : Fin T → V) (r : Fin T)
    (z : StepRow V r) : ℝ :=
  (noiseGiven μ f s r).real {w | rowOf f r w = z}

theorem measurableFibres_rowOf [Finite V] (fibres : ∀ h, MeasurableFibres (f h)) (r : ℕ) :
    MeasurableFibres (rowOf f r) := by
  intro z
  have eq : {w | rowOf f r w = z} = ⋂ x, {w | f (List.ofFn x) w = z x} := by
    ext w
    simp [rowOf, funext_iff]
  rw [eq]
  exact MeasurableSet.iInter fun x => fibres _ _

/-- The law of a row is a joint probability divided by the probability of the recorded token. -/
theorem rowLaw_eq_div (fibres : ∀ h, MeasurableFibres (f h)) (s : Fin T → V) (r : Fin T)
    (z : StepRow V r) :
    rowLaw μ f s r z =
      μ.real (factualRow s f r ∩ {w | rowOf f r w = z}) / μ.real (factualRow s f r) := by
  rw [rowLaw, noiseGiven, dite_eq_left r.isLt]
  exact measureReal_cond_eq_div _ (fibres _ _) _

variable [IsProbabilityMeasure μ] [Fintype V]

/-- **Given the run, the rows are independent.** The conditional probability of any table property
is the one of independent rows with the laws `rowLaw`. -/
theorem onRun_eq_rowMean [Inhabited V] (fibres : ∀ h, MeasurableFibres (f h)) (s : Fin T → V)
    (P : (List V → V) → Prop) : onRun μ f s P = rowMean (rowLaw μ f s) P := by
  classical
  have box (z : (r : Fin T) → StepRow V r) :
      {w : Fin T → Ω | (fun r : Fin T => rowOf f r (w r)) = z} =
        Set.univ.pi fun r : Fin T => {w | rowOf f r w = z r} := by
    ext w
    simp [funext_iff]
  have joint : MeasurableFibres fun (w : Fin T → Ω) (r : Fin T) => rowOf f r (w r) := by
    intro z
    rw [box]
    exact MeasurableSet.univ_pi fun r => measurableFibres_rowOf fibres r (z r)
  have event : {w : Fin T → Ω | P (response f w)} =
      {w | (fun r : Fin T => rowOf f r (w r)) ∈ {z | P (assembled z)}} := by
    ext w
    simp only [Set.mem_ofPred_eq, response_eq_assembled]
  rw [onRun, cond_tapeLaw_eq_pi μ fibres s, event, measureReal_mem_eq_eventMass _ joint,
    eventMass_def, rowMean]
  refine Finset.sum_congr rfl fun z _ => ?_
  have mass : (Measure.pi fun r : Fin T => noiseGiven μ f s r).real
      {w | (fun r : Fin T => rowOf f r (w r)) = z} = ∏ r, rowLaw μ f s r (z r) := by
    rw [box, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    rfl
  rw [mass]
  rfl

variable {K : TokenKernel V} {s : Fin T → V}

/-- The laws of the rows of a sampler lie in the polytopes. -/
theorem posteriorRow_rowLaw (hK : IsRowStochastic K) (hs : Observed K s)
    (hf : IsSampler K T μ f) (r : Fin T) : PosteriorRow K s r (rowLaw μ f s r) := by
  classical
  have _ := isProbabilityMeasure_noiseGiven hf hs r
  have rows := measurableFibres_rowOf hf.fibres r
  refine ⟨?_, fun z ne => ?_, fun x a => ?_⟩
  · exact IsCalibrated.isProbVec (μ := noiseGiven μ f s r) rows fun _ => rfl
  · by_contra other
    apply ne
    rw [rowLaw_eq_div hf.fibres]
    have empty : factualRow s f r ∩ {w | rowOf f r w = z} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun w ⟨fact, row⟩ => other ?_
      rw [← show rowOf f r w = z from row, rowOf, ofFn_past]
      exact fact
    rw [empty, measureReal_empty, zero_div]
  · have len : (List.ofFn x).length = r.val := List.length_ofFn
    have lt : (List.ofFn x).length < T := len.trans_lt r.isLt
    have capped := ((posteriorKernel_mem_rowEnvelope hK hf hs lt).1 a).2
    have marginal :
        ∑ z with z x = a, rowLaw μ f s r z = posteriorKernel μ f s f (List.ofFn x) a := by
      have mass := measureReal_mem_eq_eventMass (noiseGiven μ f s r) rows {z | z x = a}
      rw [eventMass_eq_sum_filter] at mass
      rw [posteriorKernel, len]
      exact mass.symm
    rw [taken, dite_eq_left lt] at capped
    have same : (⟨(List.ofFn x).length, lt⟩ : Fin T) = r := Fin.ext len
    rw [same, le_div_iff₀ (hs r), mul_comm] at capped
    rw [marginal]
    exact capped

/-- **From laws of rows to a sampler.** Every choice of row laws from the polytopes comes from one
sampler with independent steps. -/
theorem exists_sampler_of_rowLaws (hK : IsRowStochastic K) (hs : Observed K s)
    {q : (r : Fin T) → StepRow V r → ℝ} (hq : ∀ r, PosteriorRow K s r (q r)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (f : List V → Ω → V),
      IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧ rowLaw μ f s = q := by
  classical
  -- a table for the histories of length `r`, read as a complete row
  let read (r : ℕ) : (List.Vector V r → V) ≃ StepRow V r :=
    Equiv.arrowCongr (Equiv.vectorEquivFin V r) (Equiv.refl V)
  have read_apply (r : ℕ) (w : List.Vector V r → V) (h : List.Vector V r) :
      read r w h.get = w h := by
    simp [read, Equiv.arrowCongr, Equiv.vectorEquivFin]
  let center (r : Fin T) : List.Vector V r := ⟨before [] s r, length_before_nil s r⟩
  have center_get (r : Fin T) : (center r).get = past s r := by
    funext j
    simp only [center, List.Vector.get, past, before, List.nil_append, List.get_eq_getElem,
      List.getElem_take, List.getElem_ofFn]
    rfl
  have pick (r : Fin T) : ∃ m ∈ tablePolytope fun h : List.Vector V r => K h.1,
      ∀ w, w (center r) = s r → m w = K (before [] s r) (s r) * q r (read r w) := by
    refine exists_table_extension (p := fun h : List.Vector V r => K h.1) (fun h => hK h.1)
      (hs r) ((hq r).law.comp_equiv (read r)) (fun w ne => ?_) fun h a => ?_
    · rw [← read_apply r w (center r), center_get]
      exact (hq r).recorded _ ne
    · have cap := (hq r).cap h.get a
      have name : List.ofFn h.get = h.1 := by
        rw [← List.Vector.toList_ofFn, List.Vector.ofFn_get]
        rfl
      rw [name] at cap
      refine le_of_eq_of_le ?_ cap
      congr 1
      rw [Finset.sum_filter, pushMass]
      refine Fintype.sum_equiv (read r) _ _ fun w => ?_
      simp only [read_apply]
  choose m table hit using pick
  obtain ⟨Ω, _, μ, f, prob, sampler, law⟩ := exists_sampler_of_tables hK T m table
  refine ⟨Ω, _, μ, f, prob, sampler, funext fun r => funext fun z => ?_⟩
  have rows (w : Ω) : rowOf f r w = z ↔ (fun h : List.Vector V r => f h.1 w) = (read r).symm z := by
    rw [Equiv.eq_symm_apply]
    refine Eq.congr_left ?_
    funext x
    simp only [rowOf, read, Equiv.arrowCongr, Equiv.vectorEquivFin, Equiv.coe_fn_mk,
      Equiv.coe_refl, Function.comp_apply, id_eq, Equiv.coe_fn_symm_mk]
    rw [← List.Vector.toList_ofFn]
    rfl
  have mass : μ.real (factualRow s f r ∩ {w | rowOf f r w = z}) =
      K (before [] s r) (s r) * q r z := by
    have joint := law r fun w => w (center r) = s r ∧ w = (read r).symm z
    have event : factualRow s f r ∩ {w | rowOf f r w = z} =
        {w | f (center r).1 w = s r ∧ (fun h : List.Vector V r => f h.1 w) = (read r).symm z} := by
      ext w
      exact and_congr Iff.rfl (rows w)
    rw [event, joint, Finset.sum_eq_single ((read r).symm z) (fun w _ ne => by simp [ne])
      (by simp)]
    by_cases fact : (read r).symm z (center r) = s r
    · rw [ite_eq_left ⟨fact, rfl⟩, hit r _ fact, Equiv.apply_symm_apply]
    · rw [ite_eq_right fun both => fact both.1]
      have zero : q r z = 0 := by
        by_contra ne
        apply fact
        rw [← read_apply r ((read r).symm z) (center r), center_get, Equiv.apply_symm_apply]
        exact (hq r).recorded z ne
      rw [zero, mul_zero]
  rw [rowLaw_eq_div sampler.fibres, mass, factual_mass sampler,
    mul_div_cancel_left₀ _ (hs r).ne']

end Rows

/-- **All conditional probabilities of table properties.** Given the run, the complete rows of the
steps are independent, and their possible laws are exactly the points of the polytopes. -/
theorem rowLaws : RowLaws := by
  intro V _ _ T K hK s hs
  refine ⟨fun hf => ⟨_, posteriorRow_rowLaw hK hs hf, onRun_eq_rowMean hf.fibres s⟩, ?_⟩
  intro q hq
  obtain ⟨Ω, _, μ, f, prob, sampler, eq⟩ := exists_sampler_of_rowLaws hK hs hq
  exact ⟨Ω, _, μ, f, prob, sampler, fun P => by rw [onRun_eq_rowMean sampler.fibres, eq]⟩

end WhichStep.Joint
