module

public import WhichStep.Replay.LooksEveryAgent

/-! # What a blame costs if every sampler reads nothing but the next-token law

Suppose that a noise `z'` contains a noise `z = noise z'` and that a sampler `f'` answers every
history on `z'` as `f` answers it on `z`. Then a method sees the same with `f'` as with `f`. So it
is right for `f'` exactly if it is right for `f`, it pays the same, and the blame is the same.

If different histories have different next-token laws, every sampler is of this kind for a sampler
that is a function of the next-token law and the noise (`exists_exact_extension`). So the price of a
blame does not fall if the method has to be right only for such samplers.

* `isRight_iff_of_noise`, `meanPrice_eq_of_noise`, `blame_eq_of_noise`: the two samplers agree.
* `neededForLawSamplers`: the price of a blame for samplers of this kind.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory ProbabilityTheory Set
open Basic.Sampling (MeasurableFibres sharedNoiseTable)
open Basic.Sequence (TokenKernel before)
open Basic.Testing
open scoped ENNReal

universe u w z

/-! ### A noise that contains the noise of another sampler -/

section Transport

variable {V : Type u} {U U' : Type*} {T : ℕ} {s : Fin T → V} {f : List V → U → V}
  {f' : List V → U' → V} {noise : U' → U} {ι : Type w} {menu : ι → Look T}

omit f f' in
theorem useUp_noise (r : Fin T) (ω : Fin T → ℕ → U') :
    useUp r (fun i k => noise (ω i k)) = fun i k => noise (useUp r ω i k) := by
  funext i k
  by_cases h : i = r
  · subst h
    simp [useUp]
  · simp [useUp, h]

variable (same : ∀ h : List V, h.length < T → f' h = f h ∘ noise)

include same

theorem tableOf_noise (r : Fin T) (y : U') : tableOf f r (noise y) = tableOf f' r y :=
  Sigma.ext rfl (heq_of_eq (funext fun (h : List.Vector V r) =>
    (congrFun (same h.1 (by rw [h.2]; exact r.2)) y).symm))

theorem offRecord_noise (ω : Fin T → ℕ → U') :
    offRecord f s (fun i k => noise (ω i k)) = offRecord f' s ω := by
  funext r k h
  exact (congrFun (same h.1.1 (by rw [h.1.2]; exact r.2)) _).symm

variable [DecidableEq V]

theorem read_noise (l : Look T) (ω : Fin T → ℕ → U') :
    l.read f s (fun i k => noise (ω i k)) =
      Prod.map id (fun σ i k => noise (σ i k)) (l.read f' s ω) := by
  induction l generalizing ω with
  | done => rfl
  | trial r next ih =>
    have run : f' (before [] s r) = f (before [] s r) ∘ noise :=
      same _ (by rw [length_before_nil]; exact r.2)
    simp only [Look.read, tableOf_noise same, useUp_noise, run, Function.comp_apply, ih]
    rfl

theorem carryOut_noise (j : ι ⊕ Fin T) (ω : Fin T → ℕ → U') :
    carryOut menu f s j (fun i k => noise (ω i k)) =
      Prod.map id (fun σ i k => noise (σ i k)) (carryOut menu f' s j ω) := by
  cases j with
  | inl w => exact read_noise same (menu w) ω
  | inr r => simp [carryOut, useUp_noise]

theorem namesNear_noise (M : LookMethod V T ι) (b ε : ℝ) (ω : Fin T → ℕ → U') :
    NamesNear (carryOut menu f s) M b ε (fun i k => noise (ω i k)) ↔
      NamesNear (carryOut menu f' s) M b ε ω := by
  simp only [NamesNear, seen_map (carryOut_noise same)]

theorem pays_noise [Fintype ι] (c : ι → ℝ) (M : LookMethod V T ι) (ω : Fin T → ℕ → U') :
    pays menu c f s M (fun i k => noise (ω i k)) = pays menu c f' s M ω := by
  simp only [pays, asked, seen_map (carryOut_noise same)]

end Transport

section Same

variable {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V} {T : ℕ} {s : Fin T → V}
  {U U' : Type*} [MeasurableSpace U] [MeasurableSpace U'] {μ : Measure U} {μ' : Measure U'}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] {f : List V → U → V} {f' : List V → U' → V}
  {noise : U' → U}

omit [IsProbabilityMeasure μ'] in
/-- If a noise contains the noise of another sampler, so does the whole supply. -/
theorem measurePreserving_supply_noise [IsProbabilityMeasure μ']
    (preserve : MeasurePreserving noise μ' μ) :
    MeasurePreserving (fun (ω : Fin T → ℕ → U') i k => noise (ω i k)) (supply μ' T)
      (supply μ T) := by
  have stream : MeasurePreserving (fun (w : ℕ → U') k => noise (w k)) (freshNoise μ')
      (freshNoise μ) := by
    refine ⟨measurable_pi_iff.mpr fun k => preserve.measurable.comp (measurable_pi_apply k), ?_⟩
    have h := Measure.infinitePi_map_pi (μ := fun _ : ℕ => μ') (f := fun _ => noise)
      fun _ => preserve.measurable
    rw [preserve.map_eq] at h
    exact h
  exact measurePreserving_pi _ _ fun _ => stream

omit [IsProbabilityMeasure μ] [DecidableEq V] in
/-- The answers of a supply to the unrecorded histories are measurable. -/
theorem measurable_offRecord [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (fib : ∀ h, MeasurableFibres (f h)) :
    Measurable (offRecord f s : (Fin T → ℕ → U) → OffRecord s) :=
  measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun k => measurable_pi_iff.mpr fun h =>
    (measurable_to_countable' fun b => fib h.1.1 b).comp
      ((measurable_pi_apply k).comp (measurable_pi_apply r))

variable (preserve : MeasurePreserving noise μ' μ)
  (same : ∀ h : List V, h.length < T → f' h = f h ∘ noise) (fib : ∀ h, MeasurableFibres (f h))
  {ι : Type w} [Fintype ι] {menu : ι → Look T} {C : Type z} [MeasurableSpace C] {κ : Measure C}
  {M : C → OffRecord s → LookMethod V T ι} (hM : ∀ x, IsMeasurableMethod (M x))

include preserve same fib hM

/-- A method is right for one of the two samplers if it is right for the other one. -/
theorem isRight_iff_of_noise (b ε δ : ℝ) :
    IsRight menu f' s μ' κ M b ε δ ↔ IsRight menu f s μ κ M b ε δ := by
  let _ : MeasurableSpace V := ⊤
  have : DiscreteMeasurableSpace V := ⟨fun _ => trivial⟩
  let _ : MeasurableSpace ι := ⊤
  have : DiscreteMeasurableSpace ι := ⟨fun _ => trivial⟩
  let _ : MeasurableSpace (Table V T) := ⊤
  let _ : MeasurableSpace (List (Table V T)) := ⊤
  have single : MeasurableSingletonClass (ι ⊕ Fin T) := ⟨by
    rintro (w | r)
    · simpa using (measurableSet_singleton w).inl_image (β := Fin T)
    · simpa using (measurableSet_singleton r).inr_image (α := ι)⟩
  have eq (x : C) : (supply μ' T).real
        {ω | NamesNear (carryOut menu f' s) (M x (offRecord f' s ω)) b ε ω} =
      (supply μ T).real {ω | NamesNear (carryOut menu f s) (M x (offRecord f s ω)) b ε ω} := by
    have event : MeasurableSet {ω : Fin T → ℕ → U |
        NamesNear (carryOut menu f s) (M x (offRecord f s ω)) b ε ω} :=
      ((measurable_offRecord fib).prodMk measurable_id)
        (measurableSet_namesNear (measurable_carryOut fib menu) (hM x) b ε)
    rw [← (measurePreserving_supply_noise preserve).measureReal_preimage event.nullMeasurableSet]
    congr 1
    ext ω
    simp only [mem_preimage, Set.mem_ofPred_eq, offRecord_noise same, namesNear_noise same]
  simp only [IsRight, eq]

/-- A method pays the same for the two samplers. -/
theorem meanPrice_eq_of_noise (c : ι → ℝ) :
    meanPrice menu c f' s μ' κ M = meanPrice menu c f s μ κ M := by
  let _ : MeasurableSpace V := ⊤
  have : DiscreteMeasurableSpace V := ⟨fun _ => trivial⟩
  let _ : MeasurableSpace ι := ⊤
  have : DiscreteMeasurableSpace ι := ⟨fun _ => trivial⟩
  let _ : MeasurableSpace (Table V T) := ⊤
  let _ : MeasurableSpace (List (Table V T)) := ⊤
  have single : MeasurableSingletonClass (ι ⊕ Fin T) := ⟨by
    rintro (w | r)
    · simpa using (measurableSet_singleton w).inl_image (β := Fin T)
    · simpa using (measurableSet_singleton r).inr_image (α := ι)⟩
  refine lintegral_congr fun x => ?_
  have cost : Measurable fun ω : Fin T → ℕ → U => pays menu c f s (M x (offRecord f s ω)) ω :=
    Finset.measurable_sum _ fun w _ => ((measurable_asked (measurable_carryOut fib menu) (hM x)
      (.inl w)).comp ((measurable_offRecord fib).prodMk measurable_id)).const_mul _
  rw [← (measurePreserving_supply_noise preserve).lintegral_comp cost]
  simp only [offRecord_noise same, pays_noise same]

omit [DecidableEq V] fib hM in
/-- The two samplers have the same blames. -/
theorem blame_eq_of_noise [DecidableEq V] (sampler : IsSampler K T μ f)
    (sampler' : IsSampler K T μ' f') (pos : ∀ r, 0 < K (before [] s r) (s r)) (g : List V → ℝ)
    {t : Fin T} {a : V} (ha : a ≠ s t) : blame μ' f' g s t a = blame μ f g s t a := by
  rw [blame_eq_value sampler pos]
  refine blame_eq_value_of_rows sampler' pos (fun h hh _ => ?_) g ha
  funext b
  rw [posteriorKernel_eq_div sampler' s _ hh, posteriorKernel_eq_div sampler s _ hh]
  congr 1
  simp only [sharedNoiseTable, same h hh,
    same (before [] s ⟨h.length, hh⟩) (by rw [length_before_nil]; exact hh)]
  exact preserve.measureReal_preimage
    ((sampler.fibres _ _).inter (sampler.fibres _ _)).nullMeasurableSet

end Same

/-- **Samplers that read nothing but the next-token law.** -/
theorem neededForLawSamplers : NeededForLawSamplers.{u, w, z} := by
  intro V _ _ K hK g T s pos separate t a ha
  obtain ⟨U₀, _, μ₀, f₀, _, sampler₀, plain, price⟩ := neededForEveryAgent.{u, w, z} hK pos ha
  obtain ⟨U', _, μ', S₀, noise, _, fibres, exact, preserve, read⟩ :=
    exists_exact_extension hK separate sampler₀
  have sampler' : IsSampler K T μ' fun h => S₀ (K h) :=
    ⟨fun h => fibres _, fun h _ => exact _ (hK h)⟩
  refine ⟨U', _, μ', S₀, inferInstance, sampler',
    (blame_eq_of_noise preserve read sampler₀ sampler' pos g ha).trans plain, ?_⟩
  intro ι _ menu c hc ε δ hε small hδ C _ κ _ M hM right
  rw [meanPrice_eq_of_noise preserve read sampler₀.fibres hM]
  refine price hc hε small hδ hM fun {U} _ {μ} _ {f} sampler => ?_
  obtain ⟨U₁, _, μ₁, S₁, noise₁, _, fibres₁, exact₁, preserve₁, read₁⟩ :=
    exists_exact_extension hK separate sampler
  have sampler₁ : IsSampler K T μ₁ fun h => S₁ (K h) :=
    ⟨fun h => fibres₁ _, fun h _ => exact₁ _ (hK h)⟩
  have h := right sampler₁
  rw [blame_eq_of_noise preserve₁ read₁ sampler sampler₁ pos g ha] at h
  exact (isRight_iff_of_noise preserve₁ read₁ sampler.fibres hM _ _ _).mp h

end WhichStep.Replay
