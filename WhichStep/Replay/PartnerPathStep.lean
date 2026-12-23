module

public import Mathlib.Probability.Independence.Basic
public import WhichStep.Replay.PartnerRanksStatement

/-! # Matching the next pair of rank labels after a finite observation -/

@[expose] public section

namespace WhichStep.Replay.ContinuousPartners

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

variable {B : Type} [Fintype B]

/-- Every coupling of the two label laws can be realized by a measure-preserving
rearrangement of the unit interval that has a measurable left inverse. -/
def HasShuffle (label : I → B) : Prop :=
  ∀ P : B → B → ℝ, (∀ a b, 0 ≤ P a b) →
    (∀ a, ∑ b, P a b = volume.real (label ⁻¹' {a})) →
    (∀ b, ∑ a, P a b = volume.real (label ⁻¹' {b})) →
    ∃ T S : I → I, Measurable T ∧ Measurable S ∧ volume.map T = volume ∧
      (∀ x, S (T x) = x) ∧
      ∀ a b, volume.real {x : I | label x = a ∧ label (T x) = b} = P a b

namespace PathLift

variable {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
  {ρ : Measure Ω}

/-- Independence of the next rank from the prefix passes to every measurable observation
of the prefix. -/
theorem observe {A : Type} [MeasurableSpace A] {p : Ω → A} {f : Ω → I}
    (mp : Measurable p) (mf : Measurable f)
    (h : ρ.map (fun z => (p z, f z)) = (ρ.map p).prod volume)
    {q : A → H} (mq : Measurable q) :
    ρ.map (fun z => (q (p z), f z)) = (ρ.map (q ∘ p)).prod volume := by
  have h' := congrArg (Measure.map (Prod.map q id)) h
  rw [Measure.map_map (mq.prodMap measurable_id) (mp.prodMk mf),
    ← Measure.map_prod_map _ _ mq measurable_id, Measure.map_id, Measure.map_map mq mp] at h'
  exact h'

variable [IsProbabilityMeasure ρ] [MeasurableSingletonClass H]
  [MeasurableSpace B] [MeasurableSingletonClass B]
  {g : Ω → H} {f k : Ω → I} {label : I → B}

private theorem sum_cells (mg : Measurable g) (mf : Measurable f) (mk : Measurable k)
    (ml : Measurable label) (h : ρ.map (fun z => (g z, f z)) = (ρ.map g).prod volume)
    (u : H) (a : B) :
    ∑ b, ρ.real {z | g z = u ∧ label (f z) = a ∧ label (k z) = b} =
      (ρ.map g).real {u} * volume.real (label ⁻¹' {a}) := by
  let E (b : B) := {z | g z = u ∧ label (f z) = a ∧ label (k z) = b}
  have me (b : B) : MeasurableSet (E b) :=
    (mg (measurableSet_singleton _)).inter
      (((ml.comp mf) (measurableSet_singleton _)).inter ((ml.comp mk) (measurableSet_singleton _)))
  have de : Pairwise (Function.onFun Disjoint E) := by
    intro b c ne
    exact disjoint_left.mpr fun _ hb hc => ne (hb.2.2.symm.trans hc.2.2)
  have eq : (⋃ b, E b) = (fun z => (g z, f z)) ⁻¹' ({u} ×ˢ (label ⁻¹' {a})) := by
    ext x
    simp [E]
  rw [← measureReal_iUnion_fintype de me, eq, ← map_measureReal_apply (mg.prodMk mf)
    ((measurableSet_singleton u).prod (ml (measurableSet_singleton a))), h]
  simp only [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]

private theorem local_shuffle (mg : Measurable g) (mf : Measurable f) (mk : Measurable k)
    (ml : Measurable label) (hs : HasShuffle label)
    (hf : ρ.map (fun z => (g z, f z)) = (ρ.map g).prod volume)
    (hk : ρ.map (fun z => (g z, k z)) = (ρ.map g).prod volume) (u : H) :
    ∃ T S : I → I, Measurable T ∧ Measurable S ∧ volume.map T = volume ∧
      (∀ x, S (T x) = x) ∧ ∀ a b,
        (ρ.map g).real {u} * volume.real {x : I | label x = a ∧ label (T x) = b} =
          ρ.real {z | g z = u ∧ label (f z) = a ∧ label (k z) = b} := by
  by_cases hz : (ρ.map g).real {u} = 0
  · refine ⟨id, id, measurable_id, measurable_id, Measure.map_id, fun _ => rfl, fun a b => ?_⟩
    rw [hz, zero_mul]
    rw [map_measureReal_apply mg (measurableSet_singleton _)] at hz
    exact le_antisymm measureReal_nonneg
      ((measureReal_mono (μ := ρ) (s₁ := {z | g z = u ∧ label (f z) = a ∧ label (k z) = b})
        (s₂ := g ⁻¹' {u}) (fun _ h => h.1)).trans_eq hz)
  let P (a b : B) :=
    ρ.real {z | g z = u ∧ label (f z) = a ∧ label (k z) = b} / (ρ.map g).real {u}
  have rows (a : B) : ∑ b, P a b = volume.real (label ⁻¹' {a}) := by
    unfold P
    rw [← Finset.sum_div, sum_cells mg mf mk ml hf, mul_div_cancel_left₀ _ hz]
  have cols (b : B) : ∑ a, P a b = volume.real (label ⁻¹' {b}) := by
    unfold P
    rw [← Finset.sum_div]
    have eq (a : B) :
        {z | g z = u ∧ label (f z) = a ∧ label (k z) = b} =
        {z | g z = u ∧ label (k z) = b ∧ label (f z) = a} := by
      ext; simp [and_comm]
    simp_rw [eq]
    rw [sum_cells mg mk mf ml hk, mul_div_cancel_left₀ _ hz]
  obtain ⟨T, S, mt, ms, hT, inv, mass⟩ :=
    hs P (fun _ _ => div_nonneg measureReal_nonneg measureReal_nonneg) rows cols
  exact ⟨T, S, mt, ms, hT, inv, fun a b => by rw [mass]; unfold P; rw [mul_div_cancel₀ _ hz]⟩

/-- The two ranks may depend on one another and on the past. When each is separately
uniform given a finite past observation, a shuffle selected by that observation
matches the joint law of the observation and the two next labels. -/
theorem shuffle_step [Finite H] (mg : Measurable g) (mf : Measurable f) (mk : Measurable k)
    (ml : Measurable label) (hs : HasShuffle label)
    (hf : ρ.map (fun z => (g z, f z)) = (ρ.map g).prod volume)
    (hk : ρ.map (fun z => (g z, k z)) = (ρ.map g).prod volume) :
    ∃ T S : H → I → I, Measurable (Function.uncurry T) ∧ Measurable (Function.uncurry S) ∧
      (∀ u, volume.map (T u) = volume) ∧ (∀ u x, S u (T u x) = x) ∧
      ((ρ.map g).prod volume).map (fun z => (z.1, label z.2, label (T z.1 z.2))) =
        ρ.map (fun z => (g z, label (f z), label (k z))) := by
  choose T S mt ms hT inv mass using local_shuffle mg mf mk ml hs hf hk
  have mt' : Measurable (Function.uncurry T) := measurable_from_prod_countable_right mt
  refine ⟨T, S, mt', measurable_from_prod_countable_right ms, hT, inv, ?_⟩
  apply ext_iff_measureReal_singleton.mpr
  rintro ⟨u,a,b⟩
  have m₁ : Measurable (fun z : H × I => (z.1, label z.2, label (T z.1 z.2))) :=
    measurable_fst.prodMk ((ml.comp measurable_snd).prodMk (ml.comp mt'))
  have m₂ : Measurable (fun z => (g z, label (f z), label (k z))) :=
    mg.prodMk ((ml.comp mf).prodMk (ml.comp mk))
  rw [map_measureReal_apply m₁ (measurableSet_singleton _),
    map_measureReal_apply m₂ (measurableSet_singleton _)]
  have eq : (fun z : H × I => (z.1, label z.2, label (T z.1 z.2))) ⁻¹' {(u,a,b)} =
      {u} ×ˢ {x | label x = a ∧ label (T u x) = b} := by
    ext ⟨v,x⟩
    simp +contextual
  rw [eq]
  change _ = ρ.real ((fun z => (g z, label (f z), label (k z))) ⁻¹' {(u,a,b)})
  have eq' : (fun z => (g z, label (f z), label (k z))) ⁻¹' {(u,a,b)} =
      {z | g z = u ∧ label (f z) = a ∧ label (k z) = b} := by
    ext; simp
  rw [eq', ← mass]
  simp only [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]

/-- A fresh coordinate of the uniform tape is independent of its padded past. -/
theorem fresh {m : ℕ} (i : Fin m) :
    MeasurePreserving (fun x : Fin m → I => (rankPrefix i x, x i)) volume
      (((volume : Measure (Fin m → I)).map (rankPrefix i)).prod volume) := by
  have ind : iIndepFun (fun j (x : Fin m → I) => x j) volume :=
    iIndepFun_pi (μ := fun _ : Fin m => (volume : Measure I)) (X := fun _ => id)
      (fun _ => aemeasurable_id)
  let A := {j : Fin m | j.val < i.val}
  let p (x : A → I) (j : Fin m) := if h : j ∈ A then x ⟨j,h⟩ else 0
  have mp : Measurable p := by
    apply Measurable.of_eval
    intro j
    by_cases h : j ∈ A <;> simp only [p, h, ↓reduceDIte] <;> fun_prop
  have eq : rankPrefix i = p ∘ (fun (x : Fin m → I) (j : A) => x j) := by
    funext x j
    by_cases h : j.val < i.val <;>
      simp only [Function.comp_apply, p, A, mem_ofPred_eq, rankPrefix, h, ↓reduceDIte, ↓reduceIte]
  have distinct : Disjoint A {i} := by simp [A]
  have joint : IndepFun (rankPrefix i) (fun x : Fin m → I => x i) volume := by
    rw [eq]
    exact (ind.indepFun_set A {i} distinct (fun j => measurable_pi_apply j)).comp
      mp (measurable_pi_apply (⟨i, by simp⟩ : ({i} : Set (Fin m))))
  refine ⟨(measurable_rankPrefix _).prodMk (measurable_pi_apply i), ?_⟩
  have law := joint.map_prod_eq_prod_map_map
    (measurable_rankPrefix _).aemeasurable (measurable_pi_apply i).aemeasurable
  have marg : (volume : Measure (Fin m → I)).map (fun x => x i) = volume :=
    (measurePreserving_eval (fun _ : Fin m => (volume : Measure I)) i).map_eq
  rwa [marg] at law

end PathLift

end WhichStep.Replay.ContinuousPartners
