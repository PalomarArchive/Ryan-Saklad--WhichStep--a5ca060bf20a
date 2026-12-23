module

public import WhichStep.Basic.Compatibility
public import WhichStep.Replay.TwoWorldsStatement

/-! # One noise per step: finite formulas for replays, and samplers from answer tables

Every run on a tape reads one noise per step. So the chance that several runs on the same tape
are given paths is a product over the steps (`tapeLaw_real_rollouts`), and the mean of a question
about them is a finite sum (`pairMean_eq_sum`, `replay_mean_eq_sum`).

In the other direction, a law on the tables of answers of each step, with the kernel as its
one-history marginals, is realised by a sampler (`exists_sampler_of_tables`). Statements about all
samplers with a given kernel are therefore statements about such laws of tables.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory ProbabilityTheory
open Basic.Probability (IsProbVec IsRowStochastic toMeasure toMeasure_real_setOf)
open Basic.Sampling (MeasurableFibres)
open Basic.Sequence (TokenKernel before rollout rollout_eq_iff tapeLaw tapeLaw_pi
  measurableFibres_rollout)
open Basic.Compatibility (tablePolytope)

universe u v

section Formulas

variable {V : Type u} {U : Type v} [MeasurableSpace U]

/-- The chance that several runs on one tape are the paths `x i` is the product over the steps of
the chance that one noise gives every run its token at this step. -/
theorem tapeLaw_real_rollouts {ι : Type*} (μ : Measure U) [IsProbabilityMeasure μ]
    (f : ι → List V → U → V) (h : ι → List V) (n : ℕ) (x : ι → Fin n → V) :
    (tapeLaw μ n).real {w | ∀ i, rollout (f i) (h i) n w = x i} =
      ∏ r, μ.real {z | ∀ i, f i (before (h i) (x i) r) z = x i r} := by
  have box : {w : Fin n → U | ∀ i, rollout (f i) (h i) n w = x i} =
      Set.univ.pi (fun r => {z | ∀ i, f i (before (h i) (x i) r) z = x i r}) := by
    ext w
    simp only [rollout_eq_iff, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    exact forall_comm
  rw [box, measureReal_def, tapeLaw_pi, ENNReal.toReal_prod]
  rfl

/-- The mean of a function of a variable with finitely many values. -/
theorem integral_comp_eq_sum {Ω X : Type*} [MeasurableSpace Ω] [Fintype X] (ν : Measure Ω)
    [IsFiniteMeasure ν] {φ : Ω → X} (hφ : MeasurableFibres φ) (F : X → ℝ) :
    ∫ ω, F (φ ω) ∂ν = ∑ x, F x * ν.real {ω | φ ω = x} := by
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  have hm : Measurable φ := hφ.measurable
  have hF : Measurable F := fun _ _ => trivial
  rw [← integral_map (f := F) hm.aemeasurable hF.aestronglyMeasurable,
    integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_eq_mul, mul_comm, map_measureReal_apply hm (MeasurableSet.singleton x)]
  rfl

omit [MeasurableSpace U] in
/-- A changed step still answers from the sampler at every other step. -/
theorem measurableFibres_changed [MeasurableSpace U] {f : List V → U → V}
    (fibres : ∀ h, MeasurableFibres (f h)) (t : ℕ) (a : V) (h : List V) :
    MeasurableFibres (changed f t a h) := by
  intro b
  by_cases ht : h.length = t
  · have eq : {z | changed f t a h z = b} = {_z | a = b} := by ext z; simp [changed, ht]
    rw [eq]
    exact MeasurableSet.const _
  · have eq : {z | changed f t a h z = b} = {z | f h z = b} := by ext z; simp [changed, ht]
    rw [eq]
    exact fibres h b

variable [Fintype V]

/-- The mean of a question about two continuations on the same noise, as a finite sum. -/
theorem pairMean_eq_sum (μ : Measure U) [IsProbabilityMeasure μ] {f : List V → U → V}
    (fibres : ∀ h, MeasurableFibres (f h)) (c : List V → List V → ℝ) (m : ℕ) (h h' : List V) :
    pairMean μ f c m h h' = ∑ x : Fin m → V, ∑ y : Fin m → V,
      c (h ++ List.ofFn x) (h' ++ List.ofFn y) *
        ∏ r, μ.real {z | f (before h x r) z = x r ∧ f (before h' y r) z = y r} := by
  have hφ : MeasurableFibres fun w : Fin m → U => (rollout f h m w, rollout f h' m w) := by
    rintro ⟨x, y⟩
    have eq : {w : Fin m → U | (rollout f h m w, rollout f h' m w) = (x, y)} =
        {w | rollout f h m w = x} ∩ {w | rollout f h' m w = y} := by
      ext w; simp [Prod.ext_iff]
    rw [eq]
    exact (measurableFibres_rollout f fibres h m x).inter (measurableFibres_rollout f fibres h' m y)
  have key := integral_comp_eq_sum (tapeLaw μ m) hφ
    fun xy : (Fin m → V) × (Fin m → V) => c (h ++ List.ofFn xy.1) (h' ++ List.ofFn xy.2)
  rw [pairMean, key, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1
  have box := tapeLaw_real_rollouts μ (fun _ : Bool => f) (fun i => bif i then h else h') m
    fun i => bif i then x else y
  simp only [Bool.forall_bool, Bool.cond_true, Bool.cond_false] at box
  convert box using 2
  · ext w; simp [Prod.ext_iff, and_comm]
  · congr 1; ext z; simp [and_comm]

/-- The mean of a function `F` of two replays given that the run was `s`, as a finite sum. The
first replay uses the steps `f₁` and the second the steps `f₂`. -/
theorem replay_mean_eq_sum (μ : Measure U) [IsProbabilityMeasure μ] {f f₁ f₂ : List V → U → V}
    (fibres : ∀ h, MeasurableFibres (f h)) (fibres₁ : ∀ h, MeasurableFibres (f₁ h))
    (fibres₂ : ∀ h, MeasurableFibres (f₂ h)) {T : ℕ} (s : Fin T → V)
    (F : (Fin T → V) → (Fin T → V) → ℝ) :
    ∫ w, F (rollout f₁ [] T w) (rollout f₂ [] T w)
        ∂ProbabilityTheory.cond (tapeLaw μ T) {w | rollout f [] T w = s} =
      (∑ x, ∑ y, F x y * ∏ r, μ.real {z | f (before [] s r) z = s r ∧
        f₁ (before [] x r) z = x r ∧ f₂ (before [] y r) z = y r}) /
        ∏ r, μ.real {z | f (before [] s r) z = s r} := by
  have hs : MeasurableSet {w : Fin T → U | rollout f [] T w = s} :=
    measurableFibres_rollout f fibres [] T s
  have hφ : MeasurableFibres fun w : Fin T → U => (rollout f₁ [] T w, rollout f₂ [] T w) := by
    rintro ⟨x, y⟩
    have eq : {w : Fin T → U | (rollout f₁ [] T w, rollout f₂ [] T w) = (x, y)} =
        {w | rollout f₁ [] T w = x} ∩ {w | rollout f₂ [] T w = y} := by
      ext w; simp [Prod.ext_iff]
    rw [eq]
    exact (measurableFibres_rollout f₁ fibres₁ [] T x).inter
      (measurableFibres_rollout f₂ fibres₂ [] T y)
  have key := integral_comp_eq_sum
    (ProbabilityTheory.cond (tapeLaw μ T) {w | rollout f [] T w = s}) hφ fun xy => F xy.1 xy.2
  rw [key, Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  have one := tapeLaw_real_rollouts μ (fun _ : Unit => f) (fun _ => []) T fun _ => s
  simp only [forall_const] at one
  have three := tapeLaw_real_rollouts μ (fun i : Fin 3 => ![f, f₁, f₂] i) (fun _ => []) T
    fun i => ![s, x, y] i
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    and_true] at three
  rw [mul_div_assoc]
  congr 1
  rw [measureReal_def, cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
    ← measureReal_def, one, ← three, div_eq_inv_mul]
  congr 2
  ext w
  simp [Prod.ext_iff]

end Formulas

/-! ### Samplers from tables of answers -/

section Tables

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- **Tables of answers give a sampler.** For every step `r` let `m r` be a law on the tables that
assign a token to every history of length `r`, and let the answer to the history `h` have the law
`K h` in it. Then some sampler for `K` gives the tables of answers of step `r` the law `m r`. -/
theorem exists_sampler_of_tables {K : TokenKernel V} (hK : IsRowStochastic K) (T : ℕ)
    (m : (r : Fin T) → (List.Vector V r → V) → ℝ)
    (hm : ∀ r : Fin T, m r ∈ tablePolytope fun h : List.Vector V r => K h.1) :
    ∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
      IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧
        ∀ (r : Fin T) (P : (List.Vector V r → V) → Prop) [DecidablePred P],
          μ.real {z | P fun h => f h.1 z} = ∑ w, if P w then m r w else 0 := by
  have hV : Nonempty V := by
    by_contra hV
    have _ : IsEmpty V := not_nonempty_iff.mp hV
    simpa using hK.sum_eq_one []
  let _ (r : Fin T) : MeasurableSpace (List.Vector V r → V) := ⊤
  have _ (r : Fin T) : MeasurableSingletonClass (List.Vector V r → V) := ⟨fun _ => trivial⟩
  have hprob (r : Fin T) : IsProbVec (m r) := ⟨(hm r).1, (hm r).2.1⟩
  let ν (r : Fin T) : Measure (List.Vector V r → V) := toMeasure (m r) (hprob r)
  let f (h : List V) (z : (r : Fin T) → List.Vector V r → V) : V :=
    if hr : h.length < T then z ⟨h.length, hr⟩ ⟨h, rfl⟩ else Classical.arbitrary V
  have read (r : Fin T) (z : (r : Fin T) → List.Vector V r → V) :
      (fun h : List.Vector V r => f h.1 z) = z r := by
    obtain ⟨r, hr⟩ := r
    funext ⟨h, hh⟩
    dsimp only at hh
    subst hh
    simp [f, hr]
  have law (r : Fin T) (P : (List.Vector V r → V) → Prop) [DecidablePred P] :
      (Measure.pi ν).real {z | P fun h => f h.1 z} = ∑ w, if P w then m r w else 0 := by
    have eq : {z | P fun h : List.Vector V r => f h.1 z} = Function.eval r ⁻¹' {w | P w} := by
      ext z
      simp [read]
    have hP : MeasurableSet {w : List.Vector V r → V | P w} := trivial
    rw [eq, measureReal_def, (measurePreserving_eval ν r).measure_preimage hP.nullMeasurableSet,
      ← measureReal_def]
    exact toMeasure_real_setOf (hprob r) P
  refine ⟨(r : Fin T) → List.Vector V r → V, inferInstance, Measure.pi ν, f, inferInstance,
    ⟨fun h a => ?_, fun h hr a => ?_⟩, law⟩
  · by_cases hr : h.length < T
    · have eq : {z | f h z = a} =
          Function.eval (⟨h.length, hr⟩ : Fin T) ⁻¹' {w | w ⟨h, rfl⟩ = a} := by
        ext z
        simp [f, hr]
      rw [eq]
      exact measurable_pi_apply (⟨h.length, hr⟩ : Fin T) trivial
    · have eq : {z | f h z = a} = {_z | Classical.arbitrary V = a} := by
        ext z
        simp [f, hr]
      rw [eq]
      exact MeasurableSet.const _
  · exact (law ⟨h.length, hr⟩ fun w => w ⟨h, rfl⟩ = a).trans
      ((hm ⟨h.length, hr⟩).2.2 ⟨h, rfl⟩ a)

end Tables

end WhichStep.Replay
