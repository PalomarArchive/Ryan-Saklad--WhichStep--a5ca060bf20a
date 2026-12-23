module

public import WhichStep.Replay.StepBlameStatement

/-! # Giving up in other words

An agent can give up in many wordings. Let `D` be the set of the tokens with which it gives up.
Suppose that a change leaves the probability `a` of giving up as it is and also the probabilities of
all other tokens, but that the agent then uses other wordings than before. Do the run and the replay
on the same noise agree on whether the agent gives up?

* *Gumbel-max* reads one random number for every token. The two differ in whether the agent gives up
  with probability `2 a (1 - a) / (1 + a)` (`gumbel_giving_up`). This is at most `6 - 4 √2`, about
  `0.34`, and it is this number for `a = √2 - 1` (`giving_up_le`, `gumbel_giving_up_max`).
* *A sampler that decides first* uses one random number to decide whether the token comes from `D`,
  and then it picks the token with the rest of the noise (`decideFirst`). It has the right law
  (`isCalibrated_decideFirst`). If the probability of giving up stays as it is, the run and the
  replay never differ in whether the agent gives up, whatever happens to the wordings
  (`decideFirst_giving_up`).

The laws `p` and `q` stand for the next-token laws after the history of the run and after the
changed history. The last part says the same for an agent with a kernel `K`. The chance that exactly
one of the run and the replay gives up at the step after the change (`chanceOneGivesUp`) has these
two values (`gumbel_giving_up_replay`, `decideFirst_giving_up_replay`). All statements are about
exact real random numbers.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Probability (IsProbVec IsRowStochastic eventMass_eq_sum_filter isProbVec_restrictLaw
  measureReal_cond_eq_div restrictLaw restrictLaw_nonneg restrictLaw_of_mem restrictLaw_of_not_mem)
open Basic.Sampling (IsCalibrated IsCalibratedOn MeasurableFibres agreementCell clocks draw
  draw_isCalibrated draw_measurableFibres draw_respects measurableSet_mem_of_fibres
  measureReal_mem_eq_eventMass measureReal_pair_mem_eq_eventMass raceTable_eq_sharedNoiseTable
  uniformRank)
open Basic.Sequence (TokenKernel rollout tapeLaw tapeLaw_pi)
open Basic.Gumbel (RatioConstantOn classAgreement classAgreement_eq_sum_agreementCell)

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {p q : V → ℝ} {D : Finset V} {a : ℝ}

/-! ### Gumbel-max -/

section Gumbel

variable [Inhabited V]

omit [Inhabited V] in
/-- The mass outside `D`. -/
private theorem sum_outside (hp : IsProbVec p) (mass : ∑ i ∈ D, p i = a) :
    ∑ i ∈ Dᶜ, p i = 1 - a := by
  have total := Finset.sum_add_sum_compl D p
  rw [mass, hp.sum_eq_one] at total
  linarith

/-- The chance that a draw does not give up. -/
private theorem real_draw_outside (hp : IsProbVec p) (mass : ∑ i ∈ D, p i = a) :
    (clocks V).real {x | draw p x ∉ D} = 1 - a := by
  have key := measureReal_mem_eq_eventMass (clocks V) (draw_measurableFibres p) {i | i ∉ D}
  refine key.trans ?_
  rw [eventMass_eq_sum_filter, ← sum_outside hp mass]
  refine Finset.sum_congr (by ext; simp) fun i _ => draw_isCalibrated hp i

/-- The chance that neither of the two draws gives up. Then both draws give the same token. -/
private theorem real_both_outside (hp : IsProbVec p) (hq : IsProbVec q)
    (mass : ∑ i ∈ D, p i = a) (mass' : ∑ i ∈ D, q i = a) (apart : ∀ i ∈ D, p i = 0 ∨ q i = 0)
    (same : ∀ i ∉ D, p i = q i) :
    (clocks V).real ({x | draw p x ∉ D} ∩ {x | draw q x ∉ D}) = (1 - a) / (1 + a) := by
  classical
  let c : V → Bool := fun i => decide (i ∈ D)
  have outside : (Finset.univ.filter fun i => c i = false) = Dᶜ := by
    ext i
    simp [c]
  -- The larger ones of the two masses add up to `1 + a`.
  have larger : ∑ j, max (p j) (q j) = 1 + a := by
    rw [← Finset.sum_add_sum_compl D]
    have inside : ∑ j ∈ D, max (p j) (q j) = ∑ j ∈ D, (p j + q j) :=
      Finset.sum_congr rfl fun j hj => by
        rcases apart j hj with zero | zero
        · rw [zero, zero_add, max_eq_right (hq.nonneg j)]
        · rw [zero, add_zero, max_eq_left (hp.nonneg j)]
    have off : ∑ j ∈ Dᶜ, max (p j) (q j) = ∑ j ∈ Dᶜ, p j :=
      Finset.sum_congr rfl fun j hj => by
        rw [← same j (Finset.mem_compl.mp hj), max_self]
    rw [inside, off, Finset.sum_add_distrib, mass, mass', sum_outside hp mass]
    ring
  have cell (i : V) (hi : i ∉ D) : agreementCell p q i = p i / (1 + a) := by
    unfold agreementCell
    split_ifs with zero
    · have : p i = 0 := by
        rcases zero with zero | zero
        · exact zero
        · rw [same i hi, zero]
      rw [this, zero_div]
    · have scale : ∑ j, max (p j / p i) (q j / q i) = (1 + a) / p i := by
        rw [← larger, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← same i hi, max_div_div_right (hp.nonneg i)]
      rw [scale, one_div_div]
  have ratio : RatioConstantOn c p q false := by
    intro i j hi hj
    have hi' : i ∉ D := by simpa [c] using hi
    have hj' : j ∉ D := by simpa [c] using hj
    rw [same i hi', same j hj', mul_comm]
  have joint := measureReal_pair_mem_eq_eventMass (clocks V) (draw_measurableFibres p)
    (draw_measurableFibres q) {ij | ij.1 ∉ D ∧ ij.2 ∉ D}
  refine joint.trans ?_
  have agree := classAgreement_eq_sum_agreementCell (c := c) hp.nonneg hq.nonneg ratio
  rw [classAgreement, outside, Finset.sum_congr rfl fun i hi => cell i (Finset.mem_compl.mp hi),
    ← Finset.sum_div, sum_outside hp mass] at agree
  rw [← agree, eventMass_eq_sum_filter, ← Finset.sum_product']
  refine Finset.sum_congr (by ext; simp) fun ij _ => ?_
  exact (raceTable_eq_sharedNoiseTable p q hp hq (draw p) (draw q) (draw_respects p)
    (draw_respects q) ▸ rfl)

/-- **Gumbel-max can disagree on giving up.** Let `D` be the set of the tokens with which an agent
gives up. Before and after a change it gives up with the same probability `a`, but with different
tokens. All other tokens keep their probabilities. Then Gumbel-max on the same random numbers gives
up in exactly one of the two cases with probability `2 a (1 - a) / (1 + a)`. -/
theorem gumbel_giving_up (hp : IsProbVec p) (hq : IsProbVec q) (mass : ∑ i ∈ D, p i = a)
    (apart : ∀ i ∈ D, p i = 0 ∨ q i = 0) (same : ∀ i ∉ D, p i = q i) :
    (clocks V).real {x | ¬ (draw p x ∈ D ↔ draw q x ∈ D)} = 2 * a * (1 - a) / (1 + a) := by
  have nonneg : 0 ≤ a := mass ▸ Finset.sum_nonneg fun i _ => hp.nonneg i
  have mass' : ∑ i ∈ D, q i = a := by
    have total := Finset.sum_add_sum_compl D q
    have off : ∑ i ∈ Dᶜ, q i = ∑ i ∈ Dᶜ, p i :=
      Finset.sum_congr rfl fun i hi => (same i (Finset.mem_compl.mp hi)).symm
    rw [off, sum_outside hp mass, hq.sum_eq_one] at total
    linarith
  have cell {r : V → ℝ} : MeasurableSet {x | draw r x ∉ D} :=
    measurableSet_mem_of_fibres (draw_measurableFibres r) {i | i ∉ D}
  have split : {x | ¬ (draw p x ∈ D ↔ draw q x ∈ D)} =
      symmDiff {x | draw p x ∉ D} {x | draw q x ∉ D} := by
    ext x
    simp only [mem_ofPred_eq, mem_symmDiff]
    tauto
  have one := measureReal_inter_add_sdiff (μ := clocks V) (s := {x | draw p x ∉ D}) (cell (r := q))
  have two := measureReal_inter_add_sdiff (μ := clocks V) (s := {x | draw q x ∉ D}) (cell (r := p))
  rw [real_both_outside hp hq mass mass' apart same, real_draw_outside hp mass] at one
  rw [inter_comm, real_both_outside hp hq mass mass' apart same, real_draw_outside hq mass'] at two
  rw [split, measureReal_symmDiff_eq (cell (r := p)) (cell (r := q))]
  have pos : (1 + a) ≠ 0 := by positivity
  have first : (clocks V).real ({x | draw p x ∉ D} \ {x | draw q x ∉ D}) =
      a * (1 - a) / (1 + a) := by
    rw [← add_right_inj ((1 - a) / (1 + a)), one]
    field_simp
  have second : (clocks V).real ({x | draw q x ∉ D} \ {x | draw p x ∉ D}) =
      a * (1 - a) / (1 + a) := by
    rw [← add_right_inj ((1 - a) / (1 + a)), two]
    field_simp
  rw [first, second]
  ring

end Gumbel

/-- **The greatest disagreement.** For `a ≥ 0` the number `2 a (1 - a) / (1 + a)` is at most
`6 - 4 √2`, and it has this value only for `a = √2 - 1`. The number `6 - 4 √2` lies between `0.343`
and `0.344`. -/
theorem giving_up_le (ha : 0 ≤ a) :
    2 * a * (1 - a) / (1 + a) ≤ 6 - 4 * √2 ∧
      (2 * a * (1 - a) / (1 + a) = 6 - 4 * √2 ↔ a = √2 - 1) ∧
      0.343 < 6 - 4 * √2 ∧ 6 - 4 * √2 < 0.344 := by
  have root : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have pos : 0 < 1 + a := by linarith
  have gap : (6 - 4 * √2) * (1 + a) - 2 * a * (1 - a) = 2 * (a - (√2 - 1)) ^ 2 := by
    linear_combination (-2) * root
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ pos]
    nlinarith [sq_nonneg (a - (√2 - 1))]
  · rw [div_eq_iff pos.ne']
    constructor
    · intro eq
      have zero : (a - (√2 - 1)) ^ 2 = 0 := by linarith
      linarith [pow_eq_zero_iff (two_ne_zero) |>.mp zero]
    · rintro rfl
      linear_combination 2 * root
  · nlinarith [Real.sqrt_nonneg 2]
  · nlinarith [Real.sqrt_nonneg 2]

/-- **The greatest disagreement occurs.** An agent goes on with probability `2 - √2`, and otherwise
it gives up. Before the change it always uses the first of two wordings and after it always the
second. Then Gumbel-max gives up in exactly one of the two cases with probability `6 - 4 √2`. -/
theorem gumbel_giving_up_max :
    (clocks (Fin 3)).real {x | ¬ (draw ![2 - √2, √2 - 1, 0] x ∈ ({1, 2} : Finset (Fin 3)) ↔
      draw ![2 - √2, 0, √2 - 1] x ∈ ({1, 2} : Finset (Fin 3)))} = 6 - 4 * √2 := by
  have low : 1 ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
  have high : √2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  have hp : IsProbVec (![2 - √2, √2 - 1, 0] : Fin 3 → ℝ) := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [low, high]
    · simp [Fin.sum_univ_three]
      ring
  have hq : IsProbVec (![2 - √2, 0, √2 - 1] : Fin 3 → ℝ) := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [low, high]
    · simp [Fin.sum_univ_three]
      ring
  rw [gumbel_giving_up (a := √2 - 1) hp hq (by simp) (by simp) fun i hi => by
    fin_cases i <;> simp_all]
  exact ((giving_up_le (by linarith)).2.1).mpr rfl

/-! ### A sampler that decides first -/

section DecideFirst

variable {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
  {S : (V → ℝ) → U → V}

/-- **Decide first, then pick the token.** The first random number decides whether the token comes
from `D`: this happens if it is below the mass of `D`. Then the sampler `S` picks the token with the
rest of the noise, from the law `p` restricted to `D` or to the other tokens. -/
noncomputable def decideFirst (S : (V → ℝ) → U → V) (D : Finset V) (p : V → ℝ) (z : ℝ × U) : V :=
  if z.1 < ∑ i ∈ D, p i then S (restrictLaw p D) z.2 else S (restrictLaw p Dᶜ) z.2

omit [MeasurableSpace U] in
private theorem decideFirst_fibre (S : (V → ℝ) → U → V) (D : Finset V) (p : V → ℝ) (b : V) :
    {z : ℝ × U | decideFirst S D p z = b} =
      Iio (∑ i ∈ D, p i) ×ˢ {u | S (restrictLaw p D) u = b} ∪
        Ici (∑ i ∈ D, p i) ×ˢ {u | S (restrictLaw p Dᶜ) u = b} := by
  ext z
  simp only [decideFirst, mem_ofPred_eq, mem_union, mem_prod, mem_Iio, mem_Ici]
  split_ifs with h
  · simp [h]
  · simp [h, not_lt.mp h]

omit [IsProbabilityMeasure μ] in
/-- The fibres of the sampler are measurable. -/
theorem measurableFibres_decideFirst (fibres : ∀ p : V → ℝ, (∀ b, 0 ≤ p b) → MeasurableFibres (S p))
    (hp : ∀ b, 0 ≤ p b) (D : Finset V) : MeasurableFibres (decideFirst S D p) := by
  intro b
  rw [decideFirst_fibre]
  exact (measurableSet_Iio.prod (fibres _ (restrictLaw_nonneg hp D) b)).union
    (measurableSet_Ici.prod (fibres _ (restrictLaw_nonneg hp Dᶜ) b))

omit [IsProbabilityMeasure μ] in
/-- The mass of a set times the chance of `b` under the law restricted to this set is the mass of
`b` if `b` lies in the set, and zero otherwise. -/
private theorem mass_mul_real (exact_law : IsCalibratedOn {p | IsProbVec p} μ S)
    (hp : ∀ b, 0 ≤ p b) (E : Finset V) (b : V) :
    (∑ i ∈ E, p i) * μ.real {u | S (restrictLaw p E) u = b} = if b ∈ E then p b else 0 := by
  rcases (Finset.sum_nonneg fun i _ => hp i : 0 ≤ ∑ i ∈ E, p i).eq_or_lt with zero | mass
  · rw [← zero, zero_mul]
    split_ifs with hb
    · exact ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => hp i).mp zero.symm b hb).symm
    · rfl
  · rw [exact_law _ (isProbVec_restrictLaw hp mass) b]
    split_ifs with hb
    · rw [restrictLaw_of_mem p hb, mul_div_cancel₀ _ mass.ne']
    · rw [restrictLaw_of_not_mem p hb, mul_zero]

private theorem uniformRank_real_Iio {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    uniformRank.real (Iio c) = c := by
  rw [uniformRank, measureReal_restrict_apply measurableSet_Iio]
  have eq : Iio c ∩ Ico (0 : ℝ) 1 = Ico 0 c := by
    ext z
    simp only [mem_inter_iff, mem_Iio, mem_Ico]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_le hc.2⟩⟩
  rw [eq, Real.volume_real_Ico_of_le hc.1, sub_zero]

/-- **The sampler has the right law.** Every token `b` occurs with probability `p b`. -/
theorem isCalibrated_decideFirst
    (fibres : ∀ p : V → ℝ, (∀ b, 0 ≤ p b) → MeasurableFibres (S p))
    (exact_law : IsCalibratedOn {p | IsProbVec p} μ S) (D : Finset V) (hp : IsProbVec p) :
    IsCalibrated (uniformRank.prod μ) (decideFirst S D p) p := by
  intro b
  have part : ∑ i ∈ D, p i ∈ Icc (0 : ℝ) 1 := by
    refine ⟨Finset.sum_nonneg fun i _ => hp.nonneg i, ?_⟩
    rw [← hp.sum_eq_one]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D) fun i _ _ => hp.nonneg i
  have rest : 1 - ∑ i ∈ D, p i = ∑ i ∈ Dᶜ, p i := by
    rw [← hp.sum_eq_one, ← Finset.sum_add_sum_compl D]
    ring
  have apart : Disjoint (Iio (∑ i ∈ D, p i) ×ˢ {u | S (restrictLaw p D) u = b})
      (Ici (∑ i ∈ D, p i) ×ˢ {u | S (restrictLaw p Dᶜ) u = b}) :=
    Set.disjoint_left.mpr fun z hz hz' => absurd hz.1 (not_lt.mpr hz'.1)
  rw [decideFirst_fibre, measureReal_union apart
      (measurableSet_Ici.prod (fibres _ (restrictLaw_nonneg hp.nonneg Dᶜ) b)),
    measureReal_prod_prod, measureReal_prod_prod, uniformRank_real_Iio part, ← compl_Iio,
    probReal_compl_eq_one_sub measurableSet_Iio, uniformRank_real_Iio part, rest,
    mass_mul_real exact_law hp.nonneg, mass_mul_real exact_law hp.nonneg]
  by_cases hb : b ∈ D <;> simp [hb]

/-- With probability one, the token comes from `D` exactly if the first random number is below the
mass of `D`. -/
theorem decideFirst_mem_iff (exact_law : IsCalibratedOn {p | IsProbVec p} μ S) (D : Finset V)
    (hp : IsProbVec p) :
    ∀ᵐ z ∂uniformRank.prod μ, (decideFirst S D p z ∈ D ↔ z.1 < ∑ i ∈ D, p i) := by
  have picks (E : Finset V) (mass : 0 < ∑ i ∈ E, p i) : ∀ᵐ u ∂μ, S (restrictLaw p E) u ∈ E := by
    have never (b : V) (hb : b ∉ E) : ∀ᵐ u ∂μ, S (restrictLaw p E) u ≠ b := by
      have zero := exact_law _ (isProbVec_restrictLaw hp.nonneg mass) b
      rw [restrictLaw_of_not_mem p hb, measureReal_eq_zero_iff] at zero
      exact measure_eq_zero_iff_ae_notMem.mp zero
    have all : ∀ᵐ u ∂μ, ∀ b, b ∉ E → S (restrictLaw p E) u ≠ b :=
      ae_all_iff.mpr fun b => by
        by_cases hb : b ∈ E
        · exact .of_forall fun _ h => absurd hb h
        · filter_upwards [never b hb] with u hu _ using hu
    filter_upwards [all] with u hu
    by_contra out
    exact hu _ out rfl
  have rest : ∑ i ∈ Dᶜ, p i = 1 - ∑ i ∈ D, p i := by
    rw [← hp.sum_eq_one, ← Finset.sum_add_sum_compl D]
    ring
  have rank : ∀ᵐ z ∂uniformRank.prod μ, z.1 ∈ Ico (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ico)
  have inside : ∀ᵐ z ∂uniformRank.prod μ, 0 < ∑ i ∈ D, p i → S (restrictLaw p D) z.2 ∈ D := by
    by_cases mass : 0 < ∑ i ∈ D, p i
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae (picks D mass)] with z hz _ using hz
    · exact .of_forall fun _ h => absurd h mass
  have outside : ∀ᵐ z ∂uniformRank.prod μ, 0 < ∑ i ∈ Dᶜ, p i →
      S (restrictLaw p Dᶜ) z.2 ∈ Dᶜ := by
    by_cases mass : 0 < ∑ i ∈ Dᶜ, p i
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae (picks Dᶜ mass)] with z hz _ using hz
    · exact .of_forall fun _ h => absurd h mass
  filter_upwards [rank, inside, outside] with z hz hin hout
  unfold decideFirst
  split_ifs with h
  · exact iff_of_true (hin (hz.1.trans_lt h)) h
  · refine iff_of_false (Finset.mem_compl.mp (hout ?_)) h
    rw [rest]
    linarith [hz.2, not_lt.mp h]

/-- **A sampler that decides first never disagrees on giving up.** Let `D` be the set of the tokens
with which an agent gives up, and let a change keep the probability of `D`. The probabilities of the
single tokens in `D` and outside `D` can change in any way. Then with probability one the sampler
gives up after the change exactly if it gives up before the change, on the same random numbers. -/
theorem decideFirst_giving_up (exact_law : IsCalibratedOn {p | IsProbVec p} μ S)
    (hp : IsProbVec p) (hq : IsProbVec q) (keep : ∑ i ∈ D, p i = ∑ i ∈ D, q i) :
    ∀ᵐ z ∂uniformRank.prod μ, (decideFirst S D p z ∈ D ↔ decideFirst S D q z ∈ D) := by
  filter_upwards [decideFirst_mem_iff exact_law D hp, decideFirst_mem_iff exact_law D hq]
    with z one two
  rw [one, two, keep]

end DecideFirst

/-! ### A run and its replay -/

section Replay

variable {U : Type v} [MeasurableSpace U] {K : TokenKernel V} {h : List V} {b c : V}

/-- **Do a run and its replay differ in giving up?** A run draws the token `c` after the history
`h`. The replay on the same noises puts the token `b` there. This is the chance, given the token `c`
of the run, that exactly one of the two gives up at the next step, that is, draws a token of `D`. -/
noncomputable def chanceOneGivesUp (μ : Measure U) (f : List V → U → V) (D : Finset V) (h : List V)
    (c b : V) : ℝ :=
  (ProbabilityTheory.cond (tapeLaw μ 2) {u | rollout f h 2 u 0 = c}).real
    {u | ¬ (rollout f h 2 u 1 ∈ D ↔ rollout (changed f h.length b) h 2 u 1 ∈ D)}

omit [Fintype V] [DecidableEq V] in
/-- The noise of the next step is independent of the token `c`. So the chance is that of one fresh
noise that is shown to the two histories `h ++ [c]` and `h ++ [b]`. -/
theorem chanceOneGivesUp_eq {μ : Measure U} [IsProbabilityMeasure μ] {f : List V → U → V}
    (fibres : ∀ h, MeasurableFibres (f h)) (possible : μ.real {z | f h z = c} ≠ 0) (D : Finset V)
    (b : V) :
    chanceOneGivesUp μ f D h c b =
      μ.real {z | ¬ (f (h ++ [c]) z ∈ D ↔ f (h ++ [b]) z ∈ D)} := by
  have first : {u : Fin 2 → U | rollout f h 2 u 0 = c} = univ.pi ![{z | f h z = c}, univ] := by
    ext u
    simp only [mem_ofPred_eq, mem_univ_pi, Fin.forall_fin_two]
    exact ⟨fun eq => ⟨eq, mem_univ _⟩, fun both => both.1⟩
  have both : {u : Fin 2 → U | rollout f h 2 u 0 = c} ∩
      {u | ¬ (rollout f h 2 u 1 ∈ D ↔ rollout (changed f h.length b) h 2 u 1 ∈ D)} =
        univ.pi ![{z | f h z = c}, {z | ¬ (f (h ++ [c]) z ∈ D ↔ f (h ++ [b]) z ∈ D)}] := by
    ext u
    have start : rollout f h 2 u 0 = f h (u 0) := rfl
    have run : rollout f h 2 u 1 = f (h ++ [f h (u 0)]) (u 1) := rfl
    have replay : rollout (changed f h.length b) h 2 u 1 = f (h ++ [b]) (u 1) := by
      change changed f h.length b (h ++ [changed f h.length b h (u 0)]) (u 1) = _
      simp [changed]
    simp only [mem_inter_iff, mem_ofPred_eq, start, run, replay, mem_univ_pi, Fin.forall_fin_two]
    change f h (u 0) = c ∧ _ ↔ f h (u 0) = c ∧ ¬ (f (h ++ [c]) (u 1) ∈ D ↔ f (h ++ [b]) (u 1) ∈ D)
    exact and_congr_right fun eq => by rw [eq]
  have meas : MeasurableSet {u : Fin 2 → U | rollout f h 2 u 0 = c} :=
    (fibres h c).preimage (measurable_pi_apply (0 : Fin 2))
  rw [chanceOneGivesUp, measureReal_cond_eq_div _ meas, both, first, measureReal_def,
    measureReal_def, tapeLaw_pi, tapeLaw_pi, ENNReal.toReal_prod, ENNReal.toReal_prod,
    Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, measure_univ, ENNReal.toReal_one, mul_one]
  exact mul_div_cancel_left₀ _ possible

/-- **Gumbel-max: a run and its replay can differ in giving up.** The run of an agent draws the
token `c` after `h`, and a change puts `b` there. At the next step the agent gives up with the same
probability `a` as before the change, but with other tokens, and all other tokens keep their
probabilities. Then exactly one of the run and the replay gives up at this step with probability
`2 a (1 - a) / (1 + a)`. -/
theorem gumbel_giving_up_replay [Inhabited V] (hK : IsRowStochastic K) (possible : 0 < K h c)
    (mass : ∑ i ∈ D, K (h ++ [c]) i = a)
    (apart : ∀ i ∈ D, K (h ++ [c]) i = 0 ∨ K (h ++ [b]) i = 0)
    (same : ∀ i ∉ D, K (h ++ [c]) i = K (h ++ [b]) i) :
    chanceOneGivesUp (clocks V) (fun h => draw (K h)) D h c b = 2 * a * (1 - a) / (1 + a) := by
  have law := draw_isCalibrated (hK h) c
  rw [chanceOneGivesUp_eq (fun h => draw_measurableFibres (K h)) (by rw [law]; exact possible.ne')]
  exact gumbel_giving_up (hK _) (hK _) mass apart same

variable {μ : Measure U} [IsProbabilityMeasure μ] {S : (V → ℝ) → U → V}

/-- The sampler that decides first is a sampler for every agent. -/
theorem isSampler_decideFirst
    (fibres : ∀ p : V → ℝ, (∀ b, 0 ≤ p b) → MeasurableFibres (S p))
    (exact_law : IsCalibratedOn {p | IsProbVec p} μ S) (hK : IsRowStochastic K) (D : Finset V)
    (T : ℕ) : IsSampler K T (uniformRank.prod μ) fun h => decideFirst S D (K h) :=
  ⟨fun h => measurableFibres_decideFirst fibres (hK h).nonneg D,
    fun h _ => isCalibrated_decideFirst fibres exact_law D (hK h)⟩

/-- **A sampler that decides first: a run and its replay do not differ in giving up.** The run of an
agent draws the token `c` after `h`, and a change puts `b` there. If the agent gives up at the next
step with the same probability as before the change, then the chance that exactly one of the run and
the replay gives up at this step is zero. The tokens with which it gives up, and the probabilities
of all other tokens, can change in any way. -/
theorem decideFirst_giving_up_replay
    (fibres : ∀ p : V → ℝ, (∀ b, 0 ≤ p b) → MeasurableFibres (S p))
    (exact_law : IsCalibratedOn {p | IsProbVec p} μ S) (hK : IsRowStochastic K)
    (possible : 0 < K h c) (keep : ∑ i ∈ D, K (h ++ [c]) i = ∑ i ∈ D, K (h ++ [b]) i) :
    chanceOneGivesUp (uniformRank.prod μ) (fun h => decideFirst S D (K h)) D h c b = 0 := by
  have hf := isSampler_decideFirst fibres exact_law hK D (h.length + 1)
  have law := hf.law h (Nat.lt_succ_self _) c
  rw [chanceOneGivesUp_eq hf.fibres (by rw [law]; exact possible.ne'), measureReal_eq_zero_iff]
  exact ae_iff.mp (decideFirst_giving_up exact_law (hK _) (hK _) keep)

end Replay

end WhichStep.Replay
