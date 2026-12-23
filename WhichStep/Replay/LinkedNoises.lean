module

public import WhichStep.Replay.TwoWorldsShort

/-! # Linked noises: what is left if the steps do not draw independently

A sampler gives every step its own noise, independent of the noises of all other steps. Runs
cannot show that this is so. Here the noises of the later steps have any joint law, and the agent
only has to look right (`LooksRight`): along every chain of histories, each one a beginning of the
next, the answers are independent and have the laws of the kernel. This is all that runs show, also
if some of their tokens are overwritten. The noises of the steps before are independent of these.

* `IsSampler.looksRight`: independent noises look right.
* `looksRight_pair_iff`: the same for a run and its replay.
* `looksRight_rescue_iff`: let `V` and `V'` be the chances of success without and with the change.
  The chance that the run fails and the replay succeeds can be every number from `max 0 (V' - V)`
  to `min (1 - V) V'`, and no other.
* `looksRight_blame_iff`: let `p` be the probability of the later tokens of a run. The chance that
  the change saves this run can be every number from `max 0 (1 - (1 - V') / p)` to `min 1 (V' / p)`,
  and no other.
* `rescue_mass_range`, `blame_mass_range`: both ranges as statements about all joint laws of the
  later tokens of a run and of its replay.

The last range is the one of the quick bounds `prod_mul_blame_le_rerunBlame` and
`prod_mul_one_sub_blame_le`. For independent noises the blame lies in the interval of `BlameRange`,
which is a part of this range. In `Examples/LinkedNoises` this interval is the point `1/2` and the
range is `[0, 1]`.

For the proof let the noise of every step hold one complete path for each history and some fresh
noise. The paths have any joint law. The sampler follows the path of its history. If a token is
overwritten, it leaves the path and uses the fresh noise. Then nothing can be seen (`sum_follow`).
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Decision (expectation)
open Basic.Probability (IsCoupling IsProbVec IsRowStochastic coupling_eventMass_prod_div_range
  coupling_eventMass_prod_range eventMass eventMass_add_compl eventMass_def eventMass_singleton
  measureReal_cond_eq_div pushMass toMeasure toMeasure_real_singleton)
open Basic.Sampling (MeasurableFibres clocks draw draw_law draw_measurableFibres
  isCoupling_sharedNoiseTable measureReal_mem_eq_eventMass measureReal_pair_mem_eq_eventMass
  sharedNoiseTable)
open Basic.Sequence (TokenKernel before before_succ before_zero isProbVec_traceMass
  measurableFibres_rollout rollout rollout_eq_iff sum_cons tapeLaw tapeLaw_pi traceMass
  traceMass_cons traceMass_prod)
open Basic.Compatibility (tablePolytope)

universe u v

/-! ### Agents that look right -/

section Runs

variable {V : Type u} {U : Type v} [MeasurableSpace U] {K : TokenKernel V} {n m : ℕ}

/-- **Every run looks right.** The noises of the `m` steps after the histories of length `n` have
the joint law `P`, and they may depend on each other. Go along a path `x` from a history `h` of
length `n` and ask `f` at every step for the next token. The answers `y` are independent and have
the laws of the kernel `K`. An answer need not be the token of the path at this step, so this is
also what one sees when tokens are overwritten. -/
structure LooksRight (K : TokenKernel V) (n : ℕ) {m : ℕ} (P : Measure (Fin m → U))
    (f : List V → U → V) : Prop where
  fibres : ∀ h, MeasurableFibres (f h)
  law : ∀ h : List V, h.length = n → ∀ x y : Fin m → V,
    P.real {u | ∀ r, f (before h x r) (u r) = y r} = ∏ r, K (before h x r) (y r)

/-- **Independent noises look right.** -/
theorem IsSampler.looksRight {μ : Measure U} [IsProbabilityMeasure μ] {f : List V → U → V}
    (hf : IsSampler K (n + m) μ f) : LooksRight K n (tapeLaw μ m) f where
  fibres := hf.fibres
  law h hh x y := by
    have box : {u : Fin m → U | ∀ r, f (before h x r) (u r) = y r} =
        univ.pi fun r => {z | f (before h x r) z = y r} := by
      ext u
      simp
    rw [box, measureReal_def, tapeLaw_pi, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun r _ => hf.law _ ?_ _
    have := r.isLt
    simp only [before, List.length_append, List.length_take, List.length_ofFn]
    omega

variable {P : Measure (Fin m → U)} {f : List V → U → V}

/-- A single run has the law that the kernel gives it. -/
theorem LooksRight.run_law (hP : LooksRight K n P f) {h : List V} (hh : h.length = n)
    (x : Fin m → V) : P.real {u | rollout f h m u = x} = traceMass K h m x := by
  simp only [rollout_eq_iff, traceMass_prod]
  exact hP.law h hh x x

/-- The joint law of a run and its replay has the two laws of the kernel as marginals. -/
theorem LooksRight.isCoupling [Fintype V] [IsFiniteMeasure P] (hP : LooksRight K n P f)
    {h h' : List V} (hh : h.length = n) (hh' : h'.length = n) :
    IsCoupling (traceMass K h m) (traceMass K h' m)
      (sharedNoiseTable P (rollout f h m) (rollout f h' m)) := by
  have key := isCoupling_sharedNoiseTable (μ := P) (measurableFibres_rollout f hP.fibres h m)
    (measurableFibres_rollout f hP.fibres h' m)
  simpa only [hP.run_law hh, hP.run_law hh'] using key

private theorem measurableFibres_runs [Fintype V] (fibres : ∀ g, MeasurableFibres (f g)) :
    MeasurableFibres fun u (h : List.Vector V n) => rollout f h.1 m u := by
  intro w
  have eq : {u : Fin m → U | (fun h : List.Vector V n => rollout f h.1 m u) = w} =
      ⋂ h : List.Vector V n, {u | rollout f h.1 m u = w h} := by
    ext u
    simp [funext_iff]
  rw [eq]
  exact MeasurableSet.iInter fun h => measurableFibres_rollout f fibres _ _ _

end Runs

/-! ### Follow a path until a token is overwritten -/

section Follow

variable {V : Type u} {K : TokenKernel V} {n m : ℕ}

private theorem before_inj {h h' : List V} (len : h.length = h'.length) {x x' : Fin m → V}
    {r r' : Fin m} (e : before h x r = before h' x' r') : h = h' ∧ r = r' := by
  have same := congrArg List.length e
  have := r.isLt
  have := r'.isLt
  simp only [before, List.length_append, List.length_take, List.length_ofFn] at same
  exact ⟨List.append_inj_left e len, Fin.ext (by omega)⟩

/-- **Nothing can be seen.** Draw a path `x` from the kernel and go along another path `c`. As long
as the two agree, the answer is the next token of `x`. After that it is drawn afresh. Then the
answers are independent and have the laws of the kernel. -/
private theorem sum_follow [Fintype V] [DecidableEq V] (hK : IsRowStochastic K) (m : ℕ)
    (h : List V) (c y : Fin m → V) :
    ∑ x, traceMass K h m x * ∏ r, (if before h x r = before h c r then
      (if x r = y r then 1 else 0) else K (before h c r) (y r)) =
        ∏ r, K (before h c r) (y r) := by
  induction m generalizing h with
  | zero => simp
  | succ m ih =>
    rw [sum_cons]
    simp only [traceMass_cons, Fin.prod_univ_succ, before_zero, before_succ, Fin.cons_zero,
      Fin.cons_succ, Fin.tail_cons, ite_true]
    have later (v : V) : ∑ w, traceMass K (h ++ [v]) m w *
        ∏ r : Fin m, (if before (h ++ [v]) w r = before (h ++ [c 0]) (Fin.tail c) r then
          (if w r = y r.succ then 1 else 0) else
            K (before (h ++ [c 0]) (Fin.tail c) r) (y r.succ)) =
        ∏ r : Fin m, K (before (h ++ [c 0]) (Fin.tail c) r) (y r.succ) := by
      by_cases hv : v = c 0
      · rw [hv]
        exact ih (h ++ [c 0]) (Fin.tail c) (Fin.tail y)
      · have off (w : Fin m → V) (r : Fin m) :
            before (h ++ [v]) w r ≠ before (h ++ [c 0]) (Fin.tail c) r := fun e =>
          hv (by simpa using (before_inj (by simp) e).1)
        simp only [off, ite_false, ← Finset.sum_mul, (isProbVec_traceMass hK _ _).sum_eq_one,
          one_mul]
    calc _ = ∑ v, K h v * (if v = y 0 then 1 else 0) *
          ∏ r : Fin m, K (before (h ++ [c 0]) (Fin.tail c) r) (y r.succ) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← later v, Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ => by ring
      _ = _ := by
          rw [← Finset.sum_mul]
          simp

/-- The sampler that follows paths. Its noise holds one path of `m` tokens for every history of
length `n`, and a fresh noise for the sampler `f₀`. On the path of a history it gives the next
token of this path, and everywhere else it answers like `f₀`. -/
private noncomputable def follow {U₀ : Type v} (f₀ : List V → U₀ → V) (g : List V)
    (z : (List.Vector V n → Fin m → V) × U₀) : V := by
  classical
  exact if e : ∃ (h : List.Vector V n) (r : Fin m), before h.1 (z.1 h) r = g then
    z.1 e.choose e.choose_spec.choose else f₀ g z.2

private theorem follow_before [DecidableEq V] {U₀ : Type v} (f₀ : List V → U₀ → V)
    (h : List.Vector V n) (c : Fin m → V) (r : Fin m) (w : List.Vector V n → Fin m → V)
    (z : U₀) : follow f₀ (before h.1 c r) (w, z) =
      if before h.1 (w h) r = before h.1 c r then w h r else f₀ (before h.1 c r) z := by
  have start {h' : List.Vector V n} {r' : Fin m}
      (e : before h'.1 (w h') r' = before h.1 c r) : h' = h ∧ r' = r := by
    obtain ⟨eh, er⟩ := before_inj (h'.2.trans h.2.symm) e
    exact ⟨Subtype.ext eh, er⟩
  unfold follow
  by_cases on : before h.1 (w h) r = before h.1 c r
  · have e : ∃ (h' : List.Vector V n) (r' : Fin m), before h'.1 (w h') r' = before h.1 c r :=
      ⟨h, r, on⟩
    obtain ⟨eh, er⟩ := start e.choose_spec.choose_spec
    rw [ite_eq_left on]
    exact (dite_eq_left e).trans (congrArg₂ w eh er)
  · have e : ¬ ∃ (h' : List.Vector V n) (r' : Fin m), before h'.1 (w h') r' = before h.1 c r := by
      rintro ⟨h', r', e⟩
      obtain ⟨rfl, rfl⟩ := start e
      exact on e
    rw [ite_eq_right on]
    exact dite_eq_right e

private theorem prod_real_eq_sum {W Ω : Type*} [Fintype W] [MeasurableSpace W]
    [MeasurableSingletonClass W] [MeasurableSpace Ω] {M : W → ℝ} (prob : IsProbVec M)
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] {S : Set (W × Ω)} (hS : MeasurableSet S) :
    ((toMeasure M prob).prod ρ).real S = ∑ w, M w * ρ.real {z | (w, z) ∈ S} := by
  rw [measureReal_def, Measure.prod_apply hS, lintegral_fintype,
    ENNReal.toReal_sum fun w _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [ENNReal.toReal_mul, mul_comm]
  exact congrArg (· * _) (toMeasure_real_singleton prob w)

private theorem measurableFibres_prod {W Ω : Type*} [MeasurableSpace W]
    [MeasurableSingletonClass W] [Countable W] [MeasurableSpace Ω] {φ : W × Ω → V}
    (h : ∀ w, MeasurableFibres fun z => φ (w, z)) : MeasurableFibres φ := by
  intro a
  have eq : {q | φ q = a} = ⋃ w, {w} ×ˢ {z | φ (w, z) = a} := by
    ext ⟨w, z⟩
    simp
  rw [eq]
  exact MeasurableSet.iUnion fun w => (measurableSet_singleton w).prod (h w a)

/-- Runs from all histories of length `n` can have every joint law with the right marginals. -/
private theorem exists_looksRight [Fintype V] [DecidableEq V] (hK : IsRowStochastic K)
    {M : (List.Vector V n → Fin m → V) → ℝ}
    (hM : M ∈ tablePolytope fun h : List.Vector V n => traceMass K h.1 m) :
    ∃ (U : Type u) (_ : MeasurableSpace U) (P : Measure (Fin m → U)) (f : List V → U → V),
      IsProbabilityMeasure P ∧ LooksRight K n P f ∧
        ∀ w, P.real {u | (fun h : List.Vector V n => rollout f h.1 m u) = w} = M w := by
  obtain ⟨start⟩ : Nonempty V := by
    by_contra none
    have _ : IsEmpty V := not_nonempty_iff.mp none
    simpa using hK.sum_eq_one []
  let _ : Inhabited V := ⟨start⟩
  let _ : MeasurableSpace (List.Vector V n → Fin m → V) := ⊤
  have _ : MeasurableSingletonClass (List.Vector V n → Fin m → V) := ⟨fun _ => trivial⟩
  have prob : IsProbVec M := ⟨hM.1, hM.2.1⟩
  let f₀ : List V → (V → ℝ) → V := fun g => draw (K g)
  let ρ := tapeLaw (clocks V) m
  let link (q : (List.Vector V n → Fin m → V) × (Fin m → V → ℝ)) :
      Fin m → (List.Vector V n → Fin m → V) × (V → ℝ) := fun r => (q.1, q.2 r)
  have link_meas : Measurable link := measurable_pi_iff.mpr fun r =>
    measurable_fst.prodMk ((measurable_pi_apply r).comp measurable_snd)
  let P := ((toMeasure M prob).prod ρ).map link
  have fibres (g : List V) : MeasurableFibres
      (follow f₀ g : (List.Vector V n → Fin m → V) × (V → ℝ) → V) := by
    refine measurableFibres_prod fun w a => ?_
    unfold follow
    by_cases e : ∃ (h : List.Vector V n) (r : Fin m), before h.1 (w h) r = g
    · simp only [e, dite_true]
      exact MeasurableSet.const (w e.choose e.choose_spec.choose = a)
    · simp only [e, dite_false]
      exact draw_measurableFibres (K g) a
  have chance {S : Set (Fin m → (List.Vector V n → Fin m → V) × (V → ℝ))}
      (hS : MeasurableSet S) : P.real S = ∑ w, M w * ρ.real {z | link (w, z) ∈ S} := by
    rw [map_measureReal_apply link_meas hS, prod_real_eq_sum prob ρ (link_meas hS)]
    rfl
  refine ⟨_, inferInstance, P, follow f₀,
    (Measure.isProbabilityMeasure_map_iff link_meas.aemeasurable).mpr inferInstance,
    ⟨fibres, fun h hh c y => ?_⟩, fun w₁ => ?_⟩
  · have meas : MeasurableSet {u : Fin m → (List.Vector V n → Fin m → V) × (V → ℝ) |
        ∀ r, follow f₀ (before h c r) (u r) = y r} := by
      have box : {u : Fin m → (List.Vector V n → Fin m → V) × (V → ℝ) |
          ∀ r, follow f₀ (before h c r) (u r) = y r} =
            univ.pi fun r => {z | follow f₀ (before h c r) z = y r} := by
        ext u
        simp
      rw [box]
      exact MeasurableSet.univ_pi fun r => fibres _ _
    have part (w : List.Vector V n → Fin m → V) :
        ρ.real {z | link (w, z) ∈ {u | ∀ r, follow f₀ (before h c r) (u r) = y r}} =
          ∏ r, (if before h (w ⟨h, hh⟩) r = before h c r then
            (if w ⟨h, hh⟩ r = y r then 1 else 0) else K (before h c r) (y r)) := by
      have box : {z : Fin m → V → ℝ |
          link (w, z) ∈ {u | ∀ r, follow f₀ (before h c r) (u r) = y r}} =
            univ.pi fun r => {z | (if before h (w ⟨h, hh⟩) r = before h c r then w ⟨h, hh⟩ r
              else f₀ (before h c r) z) = y r} := by
        ext z
        simp only [mem_ofPred_eq, mem_pi, mem_univ, true_implies]
        exact forall_congr' fun r => by rw [← follow_before f₀ ⟨h, hh⟩ c r w (z r)]
      rw [box, measureReal_def, tapeLaw_pi, ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun r _ => ?_
      by_cases on : before h (w ⟨h, hh⟩) r = before h c r
      · by_cases hit : w ⟨h, hh⟩ r = y r <;> simp [on, hit]
      · simp only [on, ite_false]
        exact draw_law _ (hK _) _
    rw [chance meas, ← sum_follow hK m h c y]
    simp only [part, ← hM.2.2 ⟨h, hh⟩, pushMass, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp [ite_mul]
  · have runs (w : List.Vector V n → Fin m → V) (z : Fin m → V → ℝ) :
        (fun h : List.Vector V n => rollout (follow f₀) h.1 m (link (w, z))) = w := by
      funext h
      rw [rollout_eq_iff]
      intro r
      exact (follow_before f₀ h (w h) r w (z r)).trans (ite_eq_left rfl)
    rw [chance (measurableFibres_runs fibres w₁)]
    simp only [mem_ofPred_eq, runs]
    rw [Finset.sum_eq_single w₁ (fun w _ hw => by simp [hw]) (by simp)]
    simp

end Follow

/-! ### Which joint laws and which chances can occur -/

section Range

variable {V : Type u} [Fintype V] {K : TokenKernel V}

/-- **A run and its replay with linked noises.** Let the `m` later steps read noises with any joint
law, and let every run look right. Then the later tokens of a run and of its replay can have
exactly the joint laws with the right two marginals. -/
theorem looksRight_pair_iff (hK : IsRowStochastic K) (m : ℕ) {h h' : List V}
    (len : h.length = h'.length) (ne : h ≠ h') (J : (Fin m → V) → (Fin m → V) → ℝ) :
    (∃ (U : Type u) (_ : MeasurableSpace U) (P : Measure (Fin m → U)) (f : List V → U → V),
      IsProbabilityMeasure P ∧ LooksRight K h.length P f ∧
        sharedNoiseTable P (rollout f h m) (rollout f h' m) = J) ↔
      IsCoupling (traceMass K h m) (traceMass K h' m) J := by
  classical
  refine ⟨?_, fun hJ => ?_⟩
  · rintro ⟨U, _, P, f, _, hP, rfl⟩
    exact hP.isCoupling rfl len.symm
  -- the two histories, and the joint law as a law on tables with two entries
  let e (b : Bool) : List.Vector V h.length := if b then ⟨h', len.symm⟩ else ⟨h, rfl⟩
  have inj : Function.Injective e := by
    have diff : e false ≠ e true := fun same => ne (congrArg Subtype.val same)
    intro b b' same
    cases b <;> cases b' <;> first | rfl | exact absurd same diff | exact absurd same.symm diff
  let two (w : Bool → Fin m → V) : ℝ := J (w false) (w true)
  have sum_two (F : (Fin m → V) → (Fin m → V) → ℝ) :
      ∑ w : Bool → Fin m → V, F (w false) (w true) = ∑ x, ∑ y, F x y := by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Equiv.boolArrowEquivProd _) _ _ fun _ => rfl
  have two_mem : two ∈ tablePolytope fun b => traceMass K (e b).1 m := by
    refine ⟨fun w => hJ.nonneg _ _, ?_, fun b x => ?_⟩
    · rw [sum_two J]
      simp only [hJ.row]
      exact (isProbVec_traceMass hK h m).sum_eq_one
    · cases b
      · refine (sum_two fun a b => if a = x then J a b else 0).trans ?_
        simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, hJ.row]
        simp [e]
      · refine (sum_two fun a b => if b = x then J a b else 0).trans ?_
        rw [Finset.sum_comm]
        simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, hJ.col]
        simp [e]
  obtain ⟨M, hM, ext⟩ := exists_table_extension
    (p := fun g : List.Vector V h.length => traceMass K g.1 m)
    (fun g => isProbVec_traceMass hK _ _) inj two_mem
  obtain ⟨U, _, P, f, prob, hP, eq⟩ := exists_looksRight hK hM
  refine ⟨U, _, P, f, prob, hP, funext fun x => funext fun y => ?_⟩
  have key := measureReal_mem_eq_eventMass P (measurableFibres_runs (n := h.length) (m := m)
    hP.fibres) {w | (fun b => w (e b)) = fun b => if b then y else x}
  rw [eventMass_def] at key
  simp only [eq] at key
  have both := congrFun ext fun b => if b then y else x
  refine Eq.trans ?_ (key.trans both)
  simp only [sharedNoiseTable, mem_ofPred_eq, funext_iff (f := fun b => _), Bool.forall_bool]
  simp [e]

/-! ### Chances of success -/

variable {g : List V → ℝ}

/-- The chance of success after `h` is the mass of the continuations that succeed. -/
theorem value_eq_eventMass (hg : ∀ h, g h = 0 ∨ g h = 1) (m : ℕ) (h : List V) :
    value K g m h = eventMass (traceMass K h m) {x | g (h ++ List.ofFn x) = 1} := by
  classical
  rw [value, expectation, eventMass_def]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases hg (h ++ List.ofFn x) with e | e <;> simp [e]

/-- The chance of failure after `h` is the mass of the continuations that fail. -/
theorem one_sub_value_eq_eventMass (hK : IsRowStochastic K) (hg : ∀ h, g h = 0 ∨ g h = 1)
    (m : ℕ) (h : List V) :
    1 - value K g m h = eventMass (traceMass K h m) {x | g (h ++ List.ofFn x) = 0} := by
  have total := eventMass_add_compl (traceMass K h m) {x | g (h ++ List.ofFn x) = 1}
  have compl : {x : Fin m → V | g (h ++ List.ofFn x) = 1}ᶜ = {x | g (h ++ List.ofFn x) = 0} := by
    ext x
    rcases hg (h ++ List.ofFn x) with e | e <;> simp [e]
  rw [compl, (isProbVec_traceMass hK h m).sum_eq_one] at total
  rw [value_eq_eventMass hg]
  linarith

section Events

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {m : ℕ}
  {X Y : Ω → Fin m → V}

/-- **A rescue is a rectangle.** The run goes on from `h` with the random tokens `X`, and the replay
goes on from `h'` with the random tokens `Y`. The chance that the run fails and the replay succeeds
is the mass of a rectangle under the joint law of `X` and `Y`. -/
theorem integral_rescues_eq_eventMass (hX : MeasurableFibres X) (hY : MeasurableFibres Y)
    (hg : ∀ h, g h = 0 ∨ g h = 1) (h h' : List V) :
    ∫ ω, rescues g (h ++ List.ofFn (X ω)) (h' ++ List.ofFn (Y ω)) ∂ν =
      eventMass (Function.uncurry (sharedNoiseTable ν X Y))
        ({x | g (h ++ List.ofFn x) = 0} ×ˢ {y | g (h' ++ List.ofFn y) = 1}) := by
  rw [← measureReal_pair_mem_eq_eventMass ν hX hY]
  refine (integral_congr_ae (ae_of_all _ fun ω => ?_)).trans (integral_indicator_one
    ((hX.measurableSet_preimage {x | g (h ++ List.ofFn x) = 0}).inter
      (hY.measurableSet_preimage {y | g (h' ++ List.ofFn y) = 1})))
  rcases hg (h ++ List.ofFn (X ω)) with e | e <;>
    rcases hg (h' ++ List.ofFn (Y ω)) with e' | e' <;>
      simp [rescues, e, e']

/-- The chance that the replay from `h'` succeeds, given that the run has the later tokens `s`, is
the mass of a rectangle divided by the probability of `s`. -/
theorem integral_given_run_eq_eventMass_div (hX : MeasurableFibres X) (hY : MeasurableFibres Y)
    (hg : ∀ h, g h = 0 ∨ g h = 1) (h' : List V) (s : Fin m → V) :
    ∫ ω, g (h' ++ List.ofFn (Y ω)) ∂ProbabilityTheory.cond ν {ω | X ω = s} =
      eventMass (Function.uncurry (sharedNoiseTable ν X Y))
        ({s} ×ˢ {y | g (h' ++ List.ofFn y) = 1}) / ν.real {ω | X ω = s} := by
  have mean : ∫ ω, g (h' ++ List.ofFn (Y ω)) ∂ProbabilityTheory.cond ν {ω | X ω = s} =
      (ProbabilityTheory.cond ν {ω | X ω = s}).real (Y ⁻¹' {y | g (h' ++ List.ofFn y) = 1}) := by
    refine (integral_congr_ae (ae_of_all _ fun ω => ?_)).trans
      (integral_indicator_one (hY.measurableSet_preimage _))
    rcases hg (h' ++ List.ofFn (Y ω)) with e | e <;> simp [e]
  rw [mean, measureReal_cond_eq_div ν (hX s), ← measureReal_pair_mem_eq_eventMass ν hX hY]
  rfl

end Events

/-- Over all joint laws of the two continuations, the chance that the first fails and the second
succeeds takes exactly the values from `max 0 (V' - V)` to `min (1 - V) V'`. -/
theorem rescue_mass_range (hK : IsRowStochastic K) (hg : ∀ h, g h = 0 ∨ g h = 1) (m : ℕ)
    (h h' : List V) :
    {r | ∃ J, IsCoupling (traceMass K h m) (traceMass K h' m) J ∧
      eventMass (Function.uncurry J)
        ({x | g (h ++ List.ofFn x) = 0} ×ˢ {y | g (h' ++ List.ofFn y) = 1}) = r} =
      Icc (max 0 (value K g m h' - value K g m h)) (min (1 - value K g m h) (value K g m h')) := by
  have hp := isProbVec_traceMass hK h m
  have hq := isProbVec_traceMass hK h' m
  have range := coupling_eventMass_prod_range hp.nonneg hq.nonneg
    (hp.sum_eq_one.trans hq.sum_eq_one.symm) {x | g (h ++ List.ofFn x) = 0}
      {y | g (h' ++ List.ofFn y) = 1}
  rwa [← one_sub_value_eq_eventMass hK hg, ← value_eq_eventMass hg, hp.sum_eq_one,
    show 1 - value K g m h + value K g m h' - 1 = value K g m h' - value K g m h by ring] at range

/-- Over all joint laws of the two continuations, the chance that the second succeeds, given that
the first is `s`, takes exactly the values from `max 0 (1 - (1 - V') / p)` to `min 1 (V' / p)`. Here
`p > 0` is the probability of `s`. -/
theorem blame_mass_range (hK : IsRowStochastic K) (hg : ∀ h, g h = 0 ∨ g h = 1) {m : ℕ}
    (h h' : List V) {s : Fin m → V} (pos : 0 < traceMass K h m s) :
    {r | ∃ J, IsCoupling (traceMass K h m) (traceMass K h' m) J ∧
      eventMass (Function.uncurry J) ({s} ×ˢ {y | g (h' ++ List.ofFn y) = 1}) /
        traceMass K h m s = r} =
      Icc (max 0 (1 - (1 - value K g m h') / traceMass K h m s))
        (min 1 (value K g m h' / traceMass K h m s)) := by
  have range := coupling_eventMass_prod_div_range (isProbVec_traceMass hK h m)
    (isProbVec_traceMass hK h' m) {s} {y | g (h' ++ List.ofFn y) = 1}
      (by rwa [eventMass_singleton])
  rwa [← value_eq_eventMass hg, eventMass_singleton, show (traceMass K h m s + value K g m h' - 1) /
    traceMass K h m s = 1 - (1 - value K g m h') / traceMass K h m s by field_simp; ring] at range

/-- **How often a change can rescue a run if noises may be linked.** Let `V` and `V'` be the
chances of success after the histories `h` and `h'`. If every run looks right, then the chance that
the run from `h` fails and the run from `h'` succeeds can have exactly the values from
`max 0 (V' - V)` to `min (1 - V) V'`. For independent noises this chance is `pairMean`. -/
theorem looksRight_rescue_iff (hK : IsRowStochastic K) (hg : ∀ h, g h = 0 ∨ g h = 1) (m : ℕ)
    {h h' : List V} (len : h.length = h'.length) (ne : h ≠ h') (r : ℝ) :
    (∃ (U : Type u) (_ : MeasurableSpace U) (P : Measure (Fin m → U)) (f : List V → U → V),
      IsProbabilityMeasure P ∧ LooksRight K h.length P f ∧
        ∫ u, rescues g (h ++ List.ofFn (rollout f h m u)) (h' ++ List.ofFn (rollout f h' m u)) ∂P =
          r) ↔
      r ∈ Icc (max 0 (value K g m h' - value K g m h))
        (min (1 - value K g m h) (value K g m h')) := by
  rw [← rescue_mass_range hK hg]
  constructor
  · rintro ⟨U, _, P, f, _, hP, rfl⟩
    exact ⟨_, hP.isCoupling rfl len.symm, (integral_rescues_eq_eventMass
      (measurableFibres_rollout f hP.fibres h m) (measurableFibres_rollout f hP.fibres h' m) hg h
        h').symm⟩
  · rintro ⟨J, hJ, rfl⟩
    obtain ⟨U, _, P, f, prob, hP, rfl⟩ := (looksRight_pair_iff hK m len ne J).mpr hJ
    exact ⟨U, _, P, f, prob, hP, integral_rescues_eq_eventMass
      (measurableFibres_rollout f hP.fibres h m) (measurableFibres_rollout f hP.fibres h' m) hg h
        h'⟩

/-- **The blame if noises may be linked.** A run went on from the history `h` with the tokens `s`,
which have the probability `p > 0`. The change puts it on the history `h'`, where the chance of
success is `V'`. If every run looks right, then the chance that the replay succeeds, given this
run, can have exactly the values from `max 0 (1 - (1 - V') / p)` to `min 1 (V' / p)`. -/
theorem looksRight_blame_iff (hK : IsRowStochastic K) (hg : ∀ h, g h = 0 ∨ g h = 1) {m : ℕ}
    {h h' : List V} (len : h.length = h'.length) (ne : h ≠ h') {s : Fin m → V}
    (pos : 0 < traceMass K h m s) (r : ℝ) :
    (∃ (U : Type u) (_ : MeasurableSpace U) (P : Measure (Fin m → U)) (f : List V → U → V),
      IsProbabilityMeasure P ∧ LooksRight K h.length P f ∧
        ∫ u, g (h' ++ List.ofFn (rollout f h' m u))
          ∂ProbabilityTheory.cond P {u | rollout f h m u = s} = r) ↔
      r ∈ Icc (max 0 (1 - (1 - value K g m h') / traceMass K h m s))
        (min 1 (value K g m h' / traceMass K h m s)) := by
  rw [← blame_mass_range hK hg h h' pos]
  constructor
  · rintro ⟨U, _, P, f, _, hP, rfl⟩
    refine ⟨_, hP.isCoupling rfl len.symm, ?_⟩
    rw [integral_given_run_eq_eventMass_div (measurableFibres_rollout f hP.fibres h m)
      (measurableFibres_rollout f hP.fibres h' m) hg h' s, hP.run_law rfl]
  · rintro ⟨J, hJ, rfl⟩
    obtain ⟨U, _, P, f, prob, hP, rfl⟩ := (looksRight_pair_iff hK m len ne J).mpr hJ
    refine ⟨U, _, P, f, prob, hP, ?_⟩
    rw [integral_given_run_eq_eventMass_div (measurableFibres_rollout f hP.fibres h m)
      (measurableFibres_rollout f hP.fibres h' m) hg h' s, hP.run_law rfl]

end Range

end WhichStep.Replay
