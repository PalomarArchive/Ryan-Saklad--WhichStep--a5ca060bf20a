module

public import WhichStep.Replay.LinkedNoises

/-! # Linked noises: the steps up to a change and the later steps

Cut the noises into those of the first `k` steps and those of the `m` later steps. Take a history of
length `k` and go on from it with the later noises. For a linked sampler the new tokens have the law
of the kernel, both over all noises (`later_law`) and given the first `k` tokens of the run
(`given_law`). In the second case the history may differ from the run in its last token, because the
answers along such a history still form one chain with the run up to that step.

Conversely, noises that look right for the later steps can be completed: the first steps get
independent noises of their own (`exists_first_steps`).
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence
open Basic.Probability (IsRowStochastic measureReal_cond_eq_div)
open Basic.Sampling (MeasurableFibres clocks draw draw_law draw_measurableFibres
  isCoupling_sharedNoiseTable sharedNoiseTable)
open Replay

namespace Linked

variable {V : Type} {k m : ℕ} {Ω : Type}

/-! ### Two blocks of steps -/

section Blocks

/-- The history before one of the first `k` steps reads only the first block. -/
theorem before_append_first (x : Fin k → V) (c : Fin m → V) (r : Fin k) :
    before [] (Fin.append x c) (Fin.castAdd m r) = before [] x r := by
  rw [before, before, List.ofFn_fin_append, Fin.val_castAdd,
    List.take_append_of_le_length (by simp)]

/-- The history before a later step is the first block and the beginning of the second. -/
theorem before_append_later (x : Fin k → V) (c : Fin m → V) (r : Fin m) :
    before [] (Fin.append x c) (Fin.natAdd k r) = before (List.ofFn x) c r := by
  simp [before, List.ofFn_fin_append, List.take_append, List.take_of_length_le]

/-- The noises of the steps after the first `k`. -/
def later (u : Fin (k + m) → Ω) : Fin m → Ω := fun r => u (Fin.natAdd k r)

/-- The run that goes on from the history `h` with the later noises. -/
def goOn (f : List V → Ω → V) (h : List V) (u : Fin (k + m) → Ω) : Fin m → V :=
  rollout f h m (later u)

/-- The noises for which the first `k` tokens of the run are `x`. -/
def start (m : ℕ) (f : List V → Ω → V) (x : Fin k → V) : Set (Fin (k + m) → Ω) :=
  {u | ∀ r, f (before [] x r) (u (Fin.castAdd m r)) = x r}

variable [MeasurableSpace Ω] {f : List V → Ω → V}

/-- The later noises depend measurably on all noises. -/
theorem measurable_later : Measurable (later : (Fin (k + m) → Ω) → Fin m → Ω) :=
  measurable_pi_iff.mpr fun r => measurable_pi_apply (Fin.natAdd k r)

/-- The continuation of a history has measurable fibres. -/
theorem measurableFibres_goOn (fibres : ∀ h, MeasurableFibres (f h)) (h : List V) :
    MeasurableFibres (goOn f h : (Fin (k + m) → Ω) → Fin m → V) := fun c =>
  measurable_later (measurableFibres_rollout f fibres h m c)

private theorem measurableSet_answers {n : ℕ} (fibres : ∀ h, MeasurableFibres (f h))
    (g : Fin n → List V) (i : Fin n → Fin (k + m)) (y : Fin n → V) :
    MeasurableSet {u : Fin (k + m) → Ω | ∀ r, f (g r) (u (i r)) = y r} := by
  rw [show {u : Fin (k + m) → Ω | ∀ r, f (g r) (u (i r)) = y r} =
    ⋂ r, {u | f (g r) (u (i r)) = y r} by ext u; simp]
  exact MeasurableSet.iInter fun r => (fibres (g r) (y r)).preimage (measurable_pi_apply (i r))

/-- The start of the run is a measurable event. -/
theorem measurableSet_start (fibres : ∀ h, MeasurableFibres (f h)) (x : Fin k → V) :
    MeasurableSet (start m f x) :=
  measurableSet_answers fibres _ _ _

end Blocks

/-! ### The laws of the later tokens -/

section Laws

variable [Fintype V] {K : TokenKernel V} [MeasurableSpace Ω] {P : Measure (Fin (k + m) → Ω)}
  {f : List V → Ω → V}

private theorem sum_prod_rows (hK : IsRowStochastic K) {n : ℕ} (g : Fin n → List V) :
    ∑ y : Fin n → V, ∏ r, K (g r) (y r) = 1 := by
  rw [← Fintype.prod_sum fun r a => K (g r) a]
  exact Finset.prod_eq_one fun r _ => (hK (g r)).sum_eq_one

omit [Fintype V] in
/-- The answers along a chain of histories split into two independent blocks. -/
theorem law_blocks (hP : LooksRight K 0 P f) (x y₀ : Fin k → V) (c y : Fin m → V) :
    P.real {u | (∀ r, f (before [] x r) (u (Fin.castAdd m r)) = y₀ r) ∧
      ∀ r, f (before (List.ofFn x) c r) (later u r) = y r} =
        (∏ r, K (before [] x r) (y₀ r)) * ∏ r, K (before (List.ofFn x) c r) (y r) := by
  have key := hP.law [] rfl (Fin.append x c) (Fin.append y₀ y)
  simpa only [Fin.forall_fin_add, Fin.prod_univ_add, before_append_first, before_append_later,
    Fin.append_left, Fin.append_right, later] using key

variable [IsProbabilityMeasure P]

private theorem law_marginals (hK : IsRowStochastic K) (hP : LooksRight K 0 P f) (x y₀ : Fin k → V)
    (c y : Fin m → V) :
    P.real {u | ∀ r, f (before [] x r) (u (Fin.castAdd m r)) = y₀ r} =
        ∏ r, K (before [] x r) (y₀ r) ∧
      P.real {u | ∀ r, f (before (List.ofFn x) c r) (later u r) = y r} =
        ∏ r, K (before (List.ofFn x) c r) (y r) := by
  let σ (u : Fin (k + m) → Ω) : Fin k → V := fun r => f (before [] x r) (u (Fin.castAdd m r))
  let τ (u : Fin (k + m) → Ω) : Fin m → V := fun r => f (before (List.ofFn x) c r) (later u r)
  have hσ : MeasurableFibres σ := fun y => by
    simpa only [σ, funext_iff] using measurableSet_answers hP.fibres _ _ y
  have hτ : MeasurableFibres τ := fun y => by
    simpa only [τ, funext_iff, later] using measurableSet_answers hP.fibres _ _ y
  have both := isCoupling_sharedNoiseTable (μ := P) hσ hτ
  have table (y₀ : Fin k → V) (y : Fin m → V) : sharedNoiseTable P σ τ y₀ y =
      (∏ r, K (before [] x r) (y₀ r)) * ∏ r, K (before (List.ofFn x) c r) (y r) := by
    rw [← law_blocks hP x y₀ c y]
    simp only [sharedNoiseTable, σ, τ, funext_iff]
  have row := both.row y₀
  have col := both.col y
  simp only [table, ← Finset.mul_sum, ← Finset.sum_mul, sum_prod_rows hK, mul_one, one_mul,
    σ, τ, funext_iff] at row col
  exact ⟨row.symm, col.symm⟩

/-- **Over all noises** the tokens after a history of length `k` have the law of the kernel. -/
theorem later_law (hK : IsRowStochastic K) (hP : LooksRight K 0 P f) (x : Fin k → V)
    (c : Fin m → V) : P.real {u | goOn f (List.ofFn x) u = c} = traceMass K (List.ofFn x) m c := by
  simp only [goOn, rollout_eq_iff, traceMass_prod]
  exact (law_marginals hK hP x x c c).2

/-- **Given the first `k` tokens `x` of the run** the tokens after a history of length `k` have the
law of the kernel, if this history differs from `x` at most in its last token. -/
theorem given_law (hK : IsRowStochastic K) (hP : LooksRight K 0 P f) {x x' : Fin k → V}
    (pos : ∀ r, 0 < K (before [] x r) (x r)) (same : ∀ r, before [] x' r = before [] x r)
    (c : Fin m → V) :
    (ProbabilityTheory.cond P (start m f x)).real {u | goOn f (List.ofFn x') u = c} =
      traceMass K (List.ofFn x') m c := by
  have mass : P.real (start m f x) = ∏ r, K (before [] x r) (x r) :=
    (law_marginals hK hP x x c c).1
  have both := law_blocks hP x' x c c
  simp only [same] at both
  have meet : start m f x ∩ {u | goOn f (List.ofFn x') u = c} =
      {u | (∀ r, f (before [] x r) (u (Fin.castAdd m r)) = x r) ∧
        ∀ r, f (before (List.ofFn x') c r) (later u r) = c r} := by
    ext u
    simp only [start, goOn, rollout_eq_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [measureReal_cond_eq_div P (measurableSet_start hP.fibres x), meet, both, mass,
    traceMass_prod, mul_div_cancel_left₀ _ (Finset.prod_pos fun r _ => pos r).ne']

end Laws

/-! ### Independent noises for the first steps -/

section Extension

variable [Fintype V] {K : TokenKernel V}

/-- **Steps can be added in front.** Let the noises of `m` steps look right after the histories of
length `k`. Then `k` steps with independent noises can be put before them. The later tokens keep
their joint law, over all noises and given the first `k` tokens of the run. -/
theorem exists_first_steps (hK : IsRowStochastic K) {Ω' : Type} [MeasurableSpace Ω']
    {P' : Measure (Fin m → Ω')} [IsProbabilityMeasure P'] {f' : List V → Ω' → V}
    (hP' : LooksRight K k P' f') :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure (Fin (k + m) → Ω)) (f : List V → Ω → V),
      IsProbabilityMeasure P ∧ LooksRight K 0 P f ∧
      (∀ h h', sharedNoiseTable P (goOn f h) (goOn f h') =
        sharedNoiseTable P' (rollout f' h m) (rollout f' h' m)) ∧
      ∀ x : Fin k → V, (∀ r, 0 < K (before [] x r) (x r)) → ∀ h h',
        sharedNoiseTable (ProbabilityTheory.cond P (start m f x)) (goOn f h) (goOn f h') =
          sharedNoiseTable P' (rollout f' h m) (rollout f' h' m) := by
  obtain ⟨token⟩ : Nonempty V := by
    by_contra none
    have _ : IsEmpty V := not_nonempty_iff.mp none
    simpa using hK.sum_eq_one []
  let _ : Inhabited V := ⟨token⟩
  let ρ := tapeLaw (clocks V) k
  let link (q : (Fin k → V → ℝ) × (Fin m → Ω')) : Fin (k + m) → (V → ℝ) ⊕ Ω' :=
    Fin.append (fun r => .inl (q.1 r)) fun r => .inr (q.2 r)
  let f (h : List V) : (V → ℝ) ⊕ Ω' → V := Sum.elim (draw (K h)) (f' h)
  have link_first (q) (r : Fin k) : link q (Fin.castAdd m r) = .inl (q.1 r) :=
    Fin.append_left _ _ r
  have link_later (q) (r : Fin m) : link q (Fin.natAdd k r) = .inr (q.2 r) :=
    Fin.append_right _ _ r
  have link_meas : Measurable link := measurable_pi_iff.mpr fun r => by
    refine Fin.addCases (fun r => ?_) (fun r => ?_) r
    · simp only [link_first]
      exact measurable_inl.comp ((measurable_pi_apply r).comp measurable_fst)
    · simp only [link_later]
      exact measurable_inr.comp ((measurable_pi_apply r).comp measurable_snd)
  let P := (ρ.prod P').map link
  have fibres (h : List V) : MeasurableFibres (f h) := fun a =>
    measurableSet_sum_iff.mpr ⟨draw_measurableFibres (K h) a, hP'.fibres h a⟩
  -- the later tokens read only the second block
  have goes (h : List V) (q) : goOn f h (link q) = rollout f' h m q.2 := by
    rw [goOn, rollout_eq_iff]
    intro r
    rw [later, link_later]
    exact (rollout_apply f' h m q.2 r).symm
  -- the law of the first block
  have first (x y : Fin k → V) : ρ.real {z | ∀ r, draw (K (before [] x r)) (z r) = y r} =
      ∏ r, K (before [] x r) (y r) := by
    rw [show {z : Fin k → V → ℝ | ∀ r, draw (K (before [] x r)) (z r) = y r} =
      Set.univ.pi fun r => {z | draw (K (before [] x r)) z = y r} by ext z; simp,
      measureReal_def, tapeLaw_pi, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun r _ => draw_law _ (hK _) _
  have meas (h h' : List V) (c c' : Fin m → V) :
      MeasurableSet {u : Fin (k + m) → (V → ℝ) ⊕ Ω' | goOn f h u = c ∧ goOn f h' u = c'} :=
    (measurableFibres_goOn fibres h c).inter (measurableFibres_goOn fibres h' c')
  refine ⟨_, inferInstance, P, f,
    (Measure.isProbabilityMeasure_map_iff link_meas.aemeasurable).mpr inferInstance,
    ⟨fibres, fun h hh x y => ?_⟩, fun h h' => ?_, fun x pos h h' => ?_⟩
  · obtain rfl : h = [] := List.length_eq_zero_iff.mp hh
    let x₁ : Fin k → V := fun r => x (Fin.castAdd m r)
    let x₂ : Fin m → V := fun r => x (Fin.natAdd k r)
    have cut : Fin.append x₁ x₂ = x := Fin.append_castAdd_natAdd
    have box : link ⁻¹' {u | ∀ r, f (before [] x r) (u r) = y r} =
        {z | ∀ r, draw (K (before [] x₁ r)) (z r) = y (Fin.castAdd m r)} ×ˢ
          {w | ∀ r, f' (before (List.ofFn x₁) x₂ r) (w r) = y (Fin.natAdd k r)} := by
      ext q
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, ← cut, Fin.forall_fin_add,
        before_append_first, before_append_later, link_first, link_later, f, Sum.elim_inl,
        Sum.elim_inr]
    have event : MeasurableSet {u : Fin (k + m) → (V → ℝ) ⊕ Ω' |
        ∀ r, f (before [] x r) (u r) = y r} := by
      rw [show {u : Fin (k + m) → (V → ℝ) ⊕ Ω' | ∀ r, f (before [] x r) (u r) = y r} =
        ⋂ r, {u | f (before [] x r) (u r) = y r} by ext u; simp]
      exact MeasurableSet.iInter fun r => (fibres _ _).preimage (measurable_pi_apply r)
    rw [map_measureReal_apply link_meas event, box, measureReal_prod_prod, first,
      hP'.law _ (by simp), Fin.prod_univ_add, ← cut]
    simp only [before_append_first, before_append_later]
  · funext c c'
    rw [sharedNoiseTable, map_measureReal_apply link_meas (meas h h' c c')]
    have box : link ⁻¹' {u | goOn f h u = c ∧ goOn f h' u = c'} =
        Set.univ ×ˢ {w | rollout f' h m w = c ∧ rollout f' h' m w = c'} := by
      ext q
      simp [goes]
    rw [box, measureReal_prod_prod, probReal_univ, one_mul]
    rfl
  · funext c c'
    have box : link ⁻¹' (start m f x ∩ {u | goOn f h u = c ∧ goOn f h' u = c'}) =
        {z | ∀ r, draw (K (before [] x r)) (z r) = x r} ×ˢ
          {w | rollout f' h m w = c ∧ rollout f' h' m w = c'} := by
      ext q
      simp only [start, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, goes,
        link_first, f, Sum.elim_inl]
    have box' : link ⁻¹' start m f x =
        {z | ∀ r, draw (K (before [] x r)) (z r) = x r} ×ˢ Set.univ := by
      ext q
      simp only [start, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, link_first, f,
        Sum.elim_inl, Set.mem_univ, and_true]
    have first_meas := measurableSet_start (m := m) fibres x
    rw [sharedNoiseTable, measureReal_cond_eq_div P first_meas,
      map_measureReal_apply link_meas (first_meas.inter (meas h h' c c')),
      map_measureReal_apply link_meas first_meas, box, box', measureReal_prod_prod,
      measureReal_prod_prod, probReal_univ, mul_one, first,
      mul_div_cancel_left₀ _ (Finset.prod_pos fun r _ => pos r).ne']
    rfl

end Extension

end Linked

end WhichStep.Joint
