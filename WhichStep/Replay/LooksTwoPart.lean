module

public import WhichStep.Replay.LooksCollecting

/-! # A sampler whose noises have a known part and a hidden part

A noise of the sampler `twoPart` has two independent parts. The *known part* is a fair coin and,
for each side of the coin, the answers to all histories. The *hidden part* has for every step and
each side of the coin the answer to the history of the run. The sampler answers the history of the
run from the hidden part and every other history from the known part, both on the side of the coin.

A method that knows the known part of all noises knows all answers to unrecorded histories, and the
hidden parts are still independent of all that it knows. So two laws of the hidden part can be told
apart only by trials.

* `measurePreserving_supply_zip`: a supply of pairs is a pair of independent supplies.
* `twoPart_joint`: the joint law of two answers on one noise.
* `ofReal_testingCost_le_twoPart`: what it costs to tell two laws of the hidden part apart, if the
  method knows all answers to unrecorded histories in advance.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory ProbabilityTheory Set
open Basic.Probability (fairCoin isProbVec_fairCoin toMeasure toMeasure_real_singleton)
open Basic.Sampling (MeasurableFibres)
open Basic.Sequence (before)
open Basic.Testing
open scoped ENNReal

universe u w z

/-! ### A supply of pairs -/

section Zip

variable {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X] (μ : Measure Y) (ν : Measure X)
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {T : ℕ}

/-- Two independent sequences of independent numbers form a sequence of independent pairs. -/
theorem measurePreserving_infinitePi_zip :
    MeasurePreserving (fun (p : (ℕ → Y) × (ℕ → X)) k => (p.1 k, p.2 k))
      ((Measure.infinitePi fun _ => μ).prod (Measure.infinitePi fun _ => ν))
      (Measure.infinitePi fun _ => μ.prod ν) := by
  have meas : Measurable fun (p : (ℕ → Y) × (ℕ → X)) k => (p.1 k, p.2 k) :=
    measurable_pi_iff.mpr fun k => ((measurable_pi_apply k).comp measurable_fst).prodMk
      ((measurable_pi_apply k).comp measurable_snd)
  refine ⟨meas, Measure.eq_infinitePi _ fun I t ht => ?_⟩
  have left : MeasurePreserving I.restrict (Measure.infinitePi fun _ : ℕ => μ)
      (Measure.pi fun _ : I => μ) :=
    ⟨Finset.measurable_restrict I, Measure.infinitePi_map_restrict _⟩
  have right : MeasurePreserving I.restrict (Measure.infinitePi fun _ : ℕ => ν)
      (Measure.pi fun _ : I => ν) :=
    ⟨Finset.measurable_restrict I, Measure.infinitePi_map_restrict _⟩
  have finite := (measurePreserving_arrowProdEquivProdArrow Y X I (fun _ => μ)
    fun _ => ν).symm.comp (left.prod right)
  have pre : (fun (p : (ℕ → Y) × (ℕ → X)) k => (p.1 k, p.2 k)) ⁻¹' Set.pi I t =
      (⇑(MeasurableEquiv.arrowProdEquivProdArrow Y X I).symm ∘
        Prod.map I.restrict I.restrict) ⁻¹' Set.pi univ fun k : I => t k := by
    ext p
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_univ, true_implies, Subtype.forall]
    rfl
  rw [Measure.map_apply meas (.pi I.countable_toSet fun i _ => ht i), pre,
    finite.measure_preimage (MeasurableSet.univ_pi fun k : I => ht k).nullMeasurableSet,
    Measure.pi_pi, Finset.prod_coe_sort I fun k => (μ.prod ν) (t k)]

/-- A supply of pairs is a pair of independent supplies. -/
theorem measurePreserving_supply_zip :
    MeasurePreserving (fun (p : (Fin T → ℕ → Y) × (Fin T → ℕ → X)) r k => (p.1 r k, p.2 r k))
      ((supply μ T).prod (supply ν T)) (supply (μ.prod ν) T) :=
  (measurePreserving_pi (fun _ : Fin T => (freshNoise μ).prod (freshNoise ν))
    (fun _ => freshNoise (μ.prod ν)) fun _ => measurePreserving_infinitePi_zip μ ν).comp
    (measurePreserving_arrowProdEquivProdArrow (ℕ → Y) (ℕ → X) (Fin T) (fun _ => freshNoise μ)
      fun _ => freshNoise ν).symm

variable {ν}

omit [IsProbabilityMeasure ν] in
theorem measurable_pairWith (σ : Fin T → ℕ → Y) :
    Measurable fun (x : Fin T → ℕ → X) r k => (σ r k, x r k) :=
  measurable_mix (mix := Prod.mk) (fun _ => measurable_prodMk_left) σ

omit [IsProbabilityMeasure ν] in
theorem lintegral_mixedSupply {F : (Fin T → ℕ → Y × X) → ℝ≥0∞} (hF : Measurable F)
    (σ : Fin T → ℕ → Y) : ∫⁻ ω, F ω ∂mixedSupply Prod.mk ν σ =
      ∫⁻ x, F (fun r k => (σ r k, x r k)) ∂supply ν T :=
  lintegral_map hF (measurable_pairWith σ)

variable (ν)

/-- A mean over a supply of pairs: first over the hidden parts, for given known parts, then over the
known parts. -/
theorem lintegral_supply_prod {F : (Fin T → ℕ → Y × X) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F ω ∂supply (μ.prod ν) T =
      ∫⁻ σ, ∫⁻ ω, F ω ∂mixedSupply Prod.mk ν σ ∂supply μ T := by
  have zip := measurePreserving_supply_zip (T := T) μ ν
  simp only [lintegral_mixedSupply hF]
  exact (zip.lintegral_comp hF).symm.trans
    (lintegral_prod _ (hF.comp zip.measurable).aemeasurable)

/-- A probability over a supply of pairs is the mean over the known parts of the probability for
given known parts. -/
theorem measureReal_supply_prod {E : Set (Fin T → ℕ → Y × X)} (hE : MeasurableSet E) :
    Integrable (fun σ => (mixedSupply Prod.mk ν σ).real E) (supply μ T) ∧
      (supply (μ.prod ν) T).real E = ∫ σ, (mixedSupply Prod.mk ν σ).real E ∂supply μ T := by
  have zip := measurePreserving_supply_zip (T := T) μ ν
  have given (σ : Fin T → ℕ → Y) : mixedSupply Prod.mk ν σ E =
      supply ν T (Prod.mk σ ⁻¹'
        ((fun (p : (Fin T → ℕ → Y) × (Fin T → ℕ → X)) r k => (p.1 r k, p.2 r k)) ⁻¹' E)) :=
    Measure.map_apply (measurable_pairWith σ) hE
  have meas : Measurable fun σ => mixedSupply Prod.mk ν σ E := by
    simp only [given]
    exact measurable_measure_prodMk_left (zip.measurable hE)
  constructor
  · exact .of_bound meas.ennreal_toReal.aestronglyMeasurable 1 (.of_forall fun σ => by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)
  · simp only [measureReal_def]
    rw [integral_toReal meas.aemeasurable (.of_forall fun σ => measure_lt_top _ _),
      ← zip.measure_preimage hE.nullMeasurableSet, Measure.prod_apply (zip.measurable hE)]
    simp only [given]

end Zip

/-! ### The sampler -/

/-- The known part of a noise: a side of a fair coin, and for each side the answers to all
histories. -/
abbrev KnownPart (V : Type u) : Type u := Bool × (Bool → List V → V)

/-- The hidden part of a noise: for every step and each side of the coin the answer to the history
of the run. -/
abbrev HiddenPart (V : Type u) (T : ℕ) : Type u := Fin T → Bool → V

section Sampler

variable {V : Type u} [DecidableEq V] {T : ℕ} {s : Fin T → V}

/-- The sampler that answers the history of the run from the hidden part of the noise and all other
histories from the known part. -/
def twoPart (s : Fin T → V) (h : List V) (z : KnownPart V × HiddenPart V T) : V :=
  if hl : h.length < T then
    if h = before [] s ⟨h.length, hl⟩ then z.2 ⟨h.length, hl⟩ z.1.1 else z.1.2 z.1.1 h
  else z.1.2 z.1.1 h

theorem twoPart_run (r : Fin T) (z : KnownPart V × HiddenPart V T) :
    twoPart s (before [] s r) z = z.2 r z.1.1 := by
  have len : (before [] s r).length < T := by
    rw [length_before_nil]
    exact r.2
  have same : (⟨(before [] s r).length, len⟩ : Fin T) = r := Fin.ext (length_before_nil s r)
  simp only [twoPart, dite_eq_left len, same, ite_true]

theorem twoPart_of_ne {h : List V} (out : ∀ r : Fin T, h ≠ before [] s r)
    (z : KnownPart V × HiddenPart V T) : twoPart s h z = z.1.2 z.1.1 h := by
  unfold twoPart
  split_ifs with h1 h2
  · exact (out _ h2).elim
  · rfl
  · rfl

omit [DecidableEq V] in
/-- An unrecorded history of a step is not a history of the run at any step. -/
theorem ne_before_of_ne_recorded {r : Fin T} {h : List.Vector V r} (hh : h ≠ recorded s r)
    (r' : Fin T) : h.1 ≠ before [] s r' := by
  intro eq
  have len : (r : ℕ) = r' := by
    rw [← h.2, eq, length_before_nil]
  obtain rfl := Fin.ext len
  exact hh (Subtype.ext eq)

/-- The answers to the unrecorded histories, as a function of the known parts of all noises. -/
def knownAnswers (s : Fin T → V) (σ : Fin T → ℕ → KnownPart V) : OffRecord s :=
  fun r k h => (σ r k).2 (σ r k).1 h.1.1

theorem offRecord_twoPart (σ : Fin T → ℕ → KnownPart V) (x : Fin T → ℕ → HiddenPart V T) :
    offRecord (twoPart s) s (fun r k => (σ r k, x r k)) = knownAnswers s σ := by
  funext r k h
  exact twoPart_of_ne (ne_before_of_ne_recorded h.2) _

/-- The table of a noise of step `r` with the known part `y`, if `b` is its answer to the history of
the run. -/
def tableWith (s : Fin T → V) (r : Fin T) (y : KnownPart V) (b : V) : Table V T :=
  ⟨r, fun h => if h = recorded s r then b else y.2 y.1 h.1⟩

theorem tableOf_twoPart (r : Fin T) (y : KnownPart V) (x : HiddenPart V T) :
    tableOf (twoPart s) r (y, x) = tableWith s r y (x r y.1) := by
  refine Sigma.ext rfl (heq_of_eq (funext fun (h : List.Vector V r) => ?_))
  change twoPart s h.1 (y, x) = if h = recorded s r then x r y.1 else y.2 y.1 h.1
  split_ifs with hh
  · subst hh
    exact twoPart_run r (y, x)
  · exact twoPart_of_ne (ne_before_of_ne_recorded hh) _

variable [MeasurableSpace V]

theorem measurable_twoPart (h : List V) : Measurable (twoPart s h) := by
  have known : Measurable fun z : KnownPart V × HiddenPart V T => z.1.2 z.1.1 h := by
    have pair : Measurable fun p : KnownPart V => p.2 p.1 h :=
      measurable_from_prod_countable_right fun y =>
        (measurable_pi_apply h).comp (measurable_pi_apply y)
    exact pair.comp measurable_fst
  have hidden (r : Fin T) : Measurable fun z : KnownPart V × HiddenPart V T => z.2 r z.1.1 := by
    have pair : Measurable fun p : Bool × (Bool → V) => p.2 p.1 :=
      measurable_from_prod_countable_right fun y => measurable_pi_apply y
    exact pair.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_pi_apply r).comp measurable_snd))
  unfold twoPart
  split_ifs
  · exact hidden _
  · exact known
  · exact known

theorem measurableFibres_twoPart [MeasurableSingletonClass V] (h : List V) :
    MeasurableFibres (twoPart s h) :=
  fun b => measurable_twoPart h (measurableSet_singleton b)

theorem measurable_offRecord_twoPart : Measurable (offRecord (twoPart s) s) :=
  measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun k => measurable_pi_iff.mpr fun h =>
    (measurable_twoPart h.1.1).comp ((measurable_pi_apply k).comp (measurable_pi_apply r))

/-! ### Its laws -/

/-- The law of the known part: the coin is fair, and on the side `y` the answers to all histories
`h` are independent with the laws `W y h`. -/
noncomputable def knownLaw (W : Bool → List V → Measure V) : Measure (KnownPart V) :=
  (toMeasure fairCoin isProbVec_fairCoin).prod
    (Measure.infinitePi fun y => Measure.infinitePi fun h => W y h)

/-- The law of the hidden part: the answers for all steps `r` and both sides `y` are independent
with the laws `q r y`. -/
noncomputable def hiddenLaw (q : Fin T → Bool → Measure V) : Measure (HiddenPart V T) :=
  Measure.pi fun r => Measure.pi fun y => q r y

variable {W : Bool → List V → Measure V} [∀ y h, IsProbabilityMeasure (W y h)]
  {q q' : Fin T → Bool → Measure V} [∀ r y, IsProbabilityMeasure (q r y)]
  [∀ r y, IsProbabilityMeasure (q' r y)]

instance : IsProbabilityMeasure (knownLaw W) := by
  unfold knownLaw
  infer_instance

instance : IsProbabilityMeasure (hiddenLaw q) := by
  unfold hiddenLaw
  infer_instance

omit [DecidableEq V] in
/-- An event that is given for each side of the coin by an event of the answers in the known part
and an event of the hidden part. -/
theorem twoPart_real {A : Bool → Set (Bool → List V → V)} {B : Bool → Set (HiddenPart V T)}
    (hA : ∀ y, MeasurableSet (A y)) (hB : ∀ y, MeasurableSet (B y)) :
    ((knownLaw W).prod (hiddenLaw q)).real {z | z.1.2 ∈ A z.1.1 ∧ z.2 ∈ B z.1.1} =
      ∑ y, 1 / 2 * (Measure.infinitePi fun y => Measure.infinitePi fun h => W y h).real (A y) *
        (hiddenLaw q).real (B y) := by
  have split : {z : KnownPart V × HiddenPart V T | z.1.2 ∈ A z.1.1 ∧ z.2 ∈ B z.1.1} =
      ⋃ y, (({y} : Set Bool) ×ˢ A y) ×ˢ B y := by
    ext z
    simp only [mem_iUnion, mem_prod, mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · exact fun ⟨h, h'⟩ => ⟨z.1.1, ⟨rfl, h⟩, h'⟩
    · rintro ⟨y, ⟨rfl, h⟩, h'⟩
      exact ⟨h, h'⟩
  have apart : Pairwise (Function.onFun Disjoint fun y =>
      ((({y} : Set Bool) ×ˢ A y) ×ˢ B y : Set (KnownPart V × HiddenPart V T))) := by
    intro y y' ne
    refine Set.disjoint_left.mpr fun z hz hz' => ne ?_
    exact (mem_singleton_iff.mp hz.1.1).symm.trans (mem_singleton_iff.mp hz'.1.1)
  rw [split, measureReal_iUnion_fintype apart fun y =>
    ((measurableSet_singleton y).prod (hA y)).prod (hB y)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [measureReal_prod_prod, knownLaw, measureReal_prod_prod, toMeasure_real_singleton]
  rfl

omit [DecidableEq V] in
theorem known_real (y : Bool) (h : List V) {B : Set V} (hB : MeasurableSet B) :
    (Measure.infinitePi fun y => Measure.infinitePi fun h => W y h).real {w | w y h ∈ B} =
      (W y h).real B :=
  ((measurePreserving_eval_infinitePi (fun h => W y h) h).comp
    (measurePreserving_eval_infinitePi (fun y => Measure.infinitePi fun h => W y h) y)
    ).measureReal_preimage hB.nullMeasurableSet

omit [DecidableEq V] [∀ y h, IsProbabilityMeasure (W y h)] in
theorem measurable_known (y : Bool) (h : List V) :
    Measurable fun w : Bool → List V → V => w y h :=
  (measurable_pi_apply h).comp (measurable_pi_apply y)

omit [DecidableEq V] in
theorem measurePreserving_hidden (r : Fin T) (y : Bool) :
    MeasurePreserving (fun x : HiddenPart V T => x r y) (hiddenLaw q) (q r y) :=
  (measurePreserving_eval (fun y => q r y) y).comp
    (measurePreserving_eval (fun r => Measure.pi fun y => q r y) r)

variable [MeasurableSingletonClass V]

/-- The joint law of the answers to the history of the run at step `r` and to a history that the run
does not have. -/
theorem twoPart_joint (r : Fin T) {h : List V} (out : ∀ r : Fin T, h ≠ before [] s r) (c b : V) :
    ((knownLaw W).prod (hiddenLaw q)).real
        {z | twoPart s (before [] s r) z = c ∧ twoPart s h z = b} =
      ∑ y, 1 / 2 * (W y h).real {b} * (q r y).real {c} := by
  have eq : {z : KnownPart V × HiddenPart V T |
        twoPart s (before [] s r) z = c ∧ twoPart s h z = b} =
      {z | z.1.2 ∈ {w | w z.1.1 h ∈ ({b} : Set V)} ∧ z.2 ∈ {x | x r z.1.1 ∈ ({c} : Set V)}} := by
    ext z
    simp only [Set.mem_ofPred_eq, twoPart_run, twoPart_of_ne out, mem_singleton_iff]
    exact and_comm
  rw [eq, twoPart_real (A := fun y => {w | w y h ∈ ({b} : Set V)})
    (B := fun y => {x | x r y ∈ ({c} : Set V)})
    (fun y => measurable_known y h (measurableSet_singleton b))
    (fun y => (measurePreserving_hidden (q := q) r y).measurable (measurableSet_singleton c))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [known_real y h (measurableSet_singleton b)]
  congr 1
  exact (measurePreserving_hidden r y).measureReal_preimage
    (measurableSet_singleton c).nullMeasurableSet

/-- The law of the answer to a history that the run does not have. -/
theorem twoPart_real_of_ne {h : List V} (out : ∀ r : Fin T, h ≠ before [] s r) (b : V) :
    ((knownLaw W).prod (hiddenLaw q)).real {z | twoPart s h z = b} =
      ∑ y, 1 / 2 * (W y h).real {b} := by
  have eq : {z : KnownPart V × HiddenPart V T | twoPart s h z = b} =
      {z | z.1.2 ∈ {w | w z.1.1 h ∈ ({b} : Set V)} ∧ z.2 ∈ (univ : Set (HiddenPart V T))} := by
    ext z
    simp [twoPart_of_ne out]
  rw [eq, twoPart_real (A := fun y => {w | w y h ∈ ({b} : Set V)}) (B := fun _ => univ)
    (fun y => measurable_known y h (measurableSet_singleton b))
    (fun _ => .univ)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [known_real y h (measurableSet_singleton b), probReal_univ, mul_one]

/-- The law of the answer to the history of the run at step `r`. -/
theorem twoPart_real_run (r : Fin T) (c : V) :
    ((knownLaw W).prod (hiddenLaw q)).real {z | twoPart s (before [] s r) z = c} =
      ∑ y, 1 / 2 * (q r y).real {c} := by
  have eq : {z : KnownPart V × HiddenPart V T | twoPart s (before [] s r) z = c} =
      {z | z.1.2 ∈ (univ : Set (Bool → List V → V)) ∧
        z.2 ∈ {x | x r z.1.1 ∈ ({c} : Set V)}} := by
    ext z
    simp [twoPart_run]
  rw [eq, twoPart_real (A := fun _ => univ) (B := fun y => {x | x r y ∈ ({c} : Set V)})
    (fun _ => .univ)
    (fun y => (measurePreserving_hidden (q := q) r y).measurable (measurableSet_singleton c))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [probReal_univ, mul_one]
  congr 1
  exact (measurePreserving_hidden r y).measureReal_preimage
    (measurableSet_singleton c).nullMeasurableSet

/-! ### What a trial shows if the known parts are known -/

variable [Fintype V]

/-- If the known parts are known, a trial of step `r` shows only the answer to the history of the
run. Its law is the law `q r y` for the side `y` of the coin of this noise. -/
theorem lintegral_tableOf_twoPart (G : Table V T → ℝ≥0∞) (σ : Fin T → ℕ → KnownPart V)
    (r : Fin T) :
    ∫⁻ ω, G (tableOf (twoPart s) r (ω r 0)) ∂mixedSupply Prod.mk (hiddenLaw q) σ =
      ∫⁻ b, G (tableWith s r (σ r 0) b) ∂q r (σ r 0).1 := by
  let _ : MeasurableSpace (Table V T) := ⊤
  have meas : Measurable fun ω : Fin T → ℕ → KnownPart V × HiddenPart V T =>
      G (tableOf (twoPart s) r (ω r 0)) :=
    (Measurable.of_discrete (f := G)).comp (measurable_tryNext measurableFibres_twoPart r).fst
  rw [lintegral_mixedSupply meas]
  simp only [tableOf_twoPart]
  exact ((measurePreserving_hidden (q := q) r (σ r 0).1).comp
    (measurePreserving_next (hiddenLaw q) r)).lintegral_comp
      (Measurable.of_discrete (f := fun b => G (tableWith s r (σ r 0) b)))

end Sampler

/-! ### What it costs to tell two laws of the hidden part apart -/

section Telling

variable {V : Type u} [DecidableEq V] [Fintype V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
  {T : ℕ} {s : Fin T → V} {W : Bool → List V → Measure V} [∀ y h, IsProbabilityMeasure (W y h)]
  {q q' : Fin T → Bool → Measure V} [∀ r y, IsProbabilityMeasure (q r y)]
  [∀ r y, IsProbabilityMeasure (q' r y)] {α : Fin T → ℝ} {D : Fin T → ℝ≥0∞} {ι : Type w}
  [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {menu : ι → Look T}

/-- A bound on the information in the hidden answer, for either side of the coin, also
bounds the information in the entire table when the known parts are given. -/
theorem tellAtMost_twoPart
    (tell : ∀ r y (Z : V → ℝ≥0∞), (∀ b, 1 ≤ Z b) → (∃ C, C ≠ ∞ ∧ ∀ b, Z b ≤ C) →
      ∫⁻ b, elog (Z b) ∂q r y ≤ D r + elog (∫⁻ b, Z b ∂q' r y)) :
    TellAtMost (mixedSupply Prod.mk (hiddenLaw q))
      (mixedSupply Prod.mk (hiddenLaw q')) (tryNext (twoPart s)) D := by
    rintro σ r Z one ⟨B, hB, bound⟩
    have h := tell r (σ r 0).1 (fun c => Z (tableWith s r (σ r 0) c)) (fun c => one _)
      ⟨B, hB, fun c => bound _⟩
    rw [← lintegral_tableOf_twoPart (fun τ => elog (Z τ)) σ r,
      ← lintegral_tableOf_twoPart Z σ r] at h
    exact h

/-- **Testing when all off-record answers are given in advance.** If a look of kind
`w` tells at most `cost w` even conditional on the known parts, the expected total of
these bounds under the first sampler must cover the testing cost. -/
theorem ofReal_testingCost_le_twoPart_of_tells {cost : ι → ℝ≥0∞}
    (tells : TellAtMost (mixedSupply Prod.mk (hiddenLaw q)) (mixedSupply Prod.mk (hiddenLaw q'))
      (carryOut menu (twoPart s) s) (Sum.elim cost fun _ => 0))
    {b b' ε δ : ℝ} (far : 2 * ε < |b - b'|) (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2))
    {C : Type z} [MeasurableSpace C] {κ : Measure C} [IsProbabilityMeasure κ]
    {M : C → OffRecord s → LookMethod V T ι} (hM : ∀ x past, Measurable fun o => M x o past)
    (good : IsRight menu (twoPart s) s ((knownLaw W).prod (hiddenLaw q)) κ M b ε δ)
    (good' : IsRight menu (twoPart s) s ((knownLaw W).prod (hiddenLaw q')) κ M b' ε δ) :
    ENNReal.ofReal (testingCost δ) ≤
      ∫⁻ x, ∫⁻ ω, ∑ w, cost w *
        asked (carryOut menu (twoPart s) s) (M x (offRecord (twoPart s) s ω)) (.inl w) ω
          ∂supply ((knownLaw W).prod (hiddenLaw q)) T ∂κ := by
  let _ : MeasurableSpace (Table V T) := ⊤
  let _ : MeasurableSpace (List (Table V T)) := ⊤
  have single : MeasurableSingletonClass (ι ⊕ Fin T) := ⟨by
    rintro (w | r)
    · simpa using (measurableSet_singleton w).inl_image (β := Fin T)
    · simpa using (measurableSet_singleton r).inr_image (α := ι)⟩
  have fib := measurableFibres_twoPart (s := s)
  have mk : ∀ y : KnownPart V, Measurable (Prod.mk y : HiddenPart V T → _) :=
    fun _ => measurable_prodMk_left
  have trialP := isRenewing_tryNext (T := T) fib mk (hiddenLaw q)
  have trialQ := isRenewing_tryNext (T := T) fib mk (hiddenLaw q')
  have hP := isRenewing_carryOut (s := s) trialP fib menu
  have hQ := isRenewing_carryOut (s := s) trialQ fib menu
  -- for given coins, both probabilities are means over the known parts
  have event (x : C) (c : ℝ) : MeasurableSet {ω : Fin T → ℕ → KnownPart V × HiddenPart V T |
      NamesNear (carryOut menu (twoPart s) s) (M x (offRecord (twoPart s) s ω)) c ε ω} :=
    (measurable_offRecord_twoPart.prodMk measurable_id)
      (measurableSet_namesNear hP.measurable (hM x) c ε)
  have fixed (x : C) (c : ℝ) (σ : Fin T → ℕ → KnownPart V)
      (p : Fin T → Bool → Measure V) [∀ r y, IsProbabilityMeasure (p r y)] :
      (mixedSupply Prod.mk (hiddenLaw p) σ).real {ω | NamesNear (carryOut menu (twoPart s) s)
        (M x (offRecord (twoPart s) s ω)) c ε ω} =
      (mixedSupply Prod.mk (hiddenLaw p) σ).real {ω | NamesNear (carryOut menu (twoPart s) s)
        (M x (knownAnswers s σ)) c ε ω} := by
    rw [measureReal_def, measureReal_def, mixedSupply, Measure.map_apply
      (measurable_pairWith σ) (event x c), Measure.map_apply (measurable_pairWith σ)
      (measurableSet_namesNear_of_fixed hP.measurable c ε)]
    simp only [preimage_ofPred_eq, offRecord_twoPart]
  have step (x : C) :
      ENNReal.ofReal (linearTest δ
        ((supply ((knownLaw W).prod (hiddenLaw q)) T).real {ω | NamesNear
          (carryOut menu (twoPart s) s) (M x (offRecord (twoPart s) s ω)) b ε ω})
        ((supply ((knownLaw W).prod (hiddenLaw q')) T).real {ω | NamesNear
          (carryOut menu (twoPart s) s) (M x (offRecord (twoPart s) s ω)) b' ε ω})) ≤
      ∫⁻ ω, ∑ w, cost w *
        asked (carryOut menu (twoPart s) s) (M x (offRecord (twoPart s) s ω)) (.inl w) ω
          ∂supply ((knownLaw W).prod (hiddenLaw q)) T := by
    obtain ⟨int, eq⟩ := measureReal_supply_prod (knownLaw W) (hiddenLaw q) (event x b)
    obtain ⟨int', eq'⟩ := measureReal_supply_prod (knownLaw W) (hiddenLaw q') (event x b')
    have meas : Measurable fun ω : Fin T → ℕ → KnownPart V × HiddenPart V T =>
        ∑ w, cost w *
          asked (carryOut menu (twoPart s) s) (M x (offRecord (twoPart s) s ω)) (.inl w) ω :=
      Finset.measurable_sum _ fun w _ => ((measurable_asked hP.measurable (hM x) (.inl w)).comp
        (measurable_offRecord_twoPart.prodMk measurable_id)).const_mul _
    rw [eq, eq', lintegral_supply_prod _ _ meas]
    refine ofReal_linearTest_integral_le int int' fun σ => ?_
    rw [fixed, fixed]
    refine (ofReal_linearTest_le hδ hP hQ tells far (M x (knownAnswers s σ)) σ).trans
      (le_of_eq ?_)
    rw [lintegral_mixedSupply meas, lintegral_mixedSupply (Finset.measurable_sum _ fun j _ =>
      (measurable_asked_of_fixed hP.measurable j).const_mul _)]
    simp only [offRecord_twoPart, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
      Finset.sum_const_zero, add_zero]
  have pos : 0 < 1 - δ := by linarith [hδ.2]
  have int : Integrable (fun x => (supply ((knownLaw W).prod (hiddenLaw q)) T).real
      {ω | NamesNear (carryOut menu (twoPart s) s) (M x (offRecord (twoPart s) s ω)) b ε ω}) κ := by
    by_contra h
    rw [IsRight, integral_undef h] at good
    linarith
  have int' : Integrable (fun x => (supply ((knownLaw W).prod (hiddenLaw q')) T).real {ω |
      NamesNear (carryOut menu (twoPart s) s) (M x (offRecord (twoPart s) s ω)) b' ε ω}) κ := by
    by_contra h
    rw [IsRight, integral_undef h] at good'
    linarith
  exact (ENNReal.ofReal_le_ofReal (testingCost_le_linearTest hδ good good')).trans
    (ofReal_linearTest_integral_le int int' step)

/-- **What it costs to tell two laws of the hidden part apart.** Suppose that the answer to the
history of the run at step `r` tells at most `D r` about whether the hidden parts have the laws `q`
or `q'`, on both sides of the coin, and that it is the token of the run with probability `α r` under
`q`. The numbers `b` and `b'` differ by more than `2 ε`. Let a method be right for `b` under `q` and
for `b'` under `q'`. It may toss coins, it may choose each look by what it has seen, it may pass
over noises, and it knows the answers of all noises to all unrecorded histories in advance. Then it
buys on average so many looks under `q` that their mean numbers of trials, with the weights `D r`,
add up to at least `testingCost δ`. -/
theorem ofReal_testingCost_le_twoPart (hα : ∀ r, α r ∈ Icc (0 : ℝ) 1)
    (fit : ∀ r y, q r y {s r} = ENNReal.ofReal (α r))
    (tell : ∀ r y (Z : V → ℝ≥0∞), (∀ b, 1 ≤ Z b) → (∃ C, C ≠ ∞ ∧ ∀ b, Z b ≤ C) →
      ∫⁻ b, elog (Z b) ∂q r y ≤ D r + elog (∫⁻ b, Z b ∂q' r y))
    {b b' ε δ : ℝ} (far : 2 * ε < |b - b'|) (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2))
    {C : Type z} [MeasurableSpace C] {κ : Measure C} [IsProbabilityMeasure κ]
    {M : C → OffRecord s → LookMethod V T ι} (hM : ∀ x past, Measurable fun o => M x o past)
    (good : IsRight menu (twoPart s) s ((knownLaw W).prod (hiddenLaw q)) κ M b ε δ)
    (good' : IsRight menu (twoPart s) s ((knownLaw W).prod (hiddenLaw q')) κ M b' ε δ) :
    ENNReal.ofReal (testingCost δ) ≤
      ∫⁻ x, ∫⁻ ω, ∑ w, (∑ r, D r * ENNReal.ofReal ((menu w).brings α r)) *
        asked (carryOut menu (twoPart s) s) (M x (offRecord (twoPart s) s ω)) (.inl w) ω
          ∂supply ((knownLaw W).prod (hiddenLaw q)) T ∂κ := by
  have fib := measurableFibres_twoPart (s := s)
  have mk : ∀ y : KnownPart V, Measurable (Prod.mk y : HiddenPart V T → _) :=
    fun _ => measurable_prodMk_left
  have trialP := isRenewing_tryNext (T := T) fib mk (hiddenLaw q)
  have trialQ := isRenewing_tryNext (T := T) fib mk (hiddenLaw q')
  have fitP (σ : Fin T → ℕ → KnownPart V) (r : Fin T) :
      mixedSupply Prod.mk (hiddenLaw q) σ {ω | twoPart s (before [] s r) (ω r 0) = s r} =
        ENNReal.ofReal (α r) := by
    have pre : (fun (x : Fin T → ℕ → HiddenPart V T) r k => (σ r k, x r k)) ⁻¹'
          {ω | twoPart s (before [] s r) (ω r 0) = s r} =
        (fun x : Fin T → ℕ → HiddenPart V T => x r 0 r (σ r 0).1) ⁻¹' {s r} := by
      ext x
      simp [twoPart_run]
    rw [mixedSupply, Measure.map_apply (measurable_pairWith σ) (measurableSet_fits fib r), pre,
      ← fit r (σ r 0).1]
    exact ((measurePreserving_hidden (q := q) r (σ r 0).1).comp
      (measurePreserving_next (hiddenLaw q) r)).measure_preimage
        (measurableSet_singleton (s r)).nullMeasurableSet
  exact ofReal_testingCost_le_twoPart_of_tells
    (tellAtMost_carryOut trialP trialQ fib hα fitP (tellAtMost_twoPart tell) menu)
    far hδ hM good good'

end Telling

end WhichStep.Replay
