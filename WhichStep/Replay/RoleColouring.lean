module

public import WhichStep.Replay.LastTwoSteps
public import WhichStep.Replay.RescueColouringStatement
public import WhichStep.Replay.RoleColouringStatement

/-! # How often claims about a colouring in two roles do not fit

`RoleColouringStatement.lean` describes the claims. The run claims a colour for a vertex at one of
two places. The replay claims two colours for the two places of a test. This file proves that the
claims do not fit with probability at least `b / (4 k)`, where `k` is the number of edges and every
colouring leaves at least `b` edges with two ends of one colour, and that a finite sampler with a
best colouring attains this.

*Why.* Fix the noise of the third step. The run then has one colour for every vertex at every place,
and the replay has two colours for every test. If the claims fitted for both tests of an edge at
both places, then the second end would have the same colour at both places, and the first end would
have another one. So the first places would give the edge two colours. Hence at least `b` of the
`4 k` pairs of a place and a test do not fit (`badEdges_le_card_misfits`). The place and the test
are drawn at different steps, so every pair has the probability `1 / (4 k)`.

The same three steps can be the beginning of a longer run, and their tokens can have other names.
So the bounds are proved for every kernel with these three steps (`HasRoleSteps`), when a claim that
does not fit costs `r` later on.

* `HasRoleSteps.le_pairMean`: every sampler pays at least `r * b / (4 k)`.
* `PlaysColouring.pairMean_eq`: a sampler that plays a colouring pays exactly this for its own
  number of bad edges.
* `le_misfit`, `misfit_roleSampler`: the two statements for the claims alone.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open scoped Finset
open Basic.Decision (integrable_comp_of_measurableFibres)
open Basic.Probability (IsRowStochastic fairCoin_eq_uniformVec isProbVec_fairCoin isProbVec_pushMass
  isProbVec_uniformVec pushMass pushMass_fst_uniformVec pushMass_part pushMass_perm
  pushMass_snd_uniformVec pushMass_uniformVec_of_moves toMeasure uniformVec uniformVec_apply)
open Basic.Sampling (IsCalibrated MeasurableFibres)
open Basic.Sequence (TokenKernel)

universe u v w

variable {n c : ℕ} {E : Type u} [Fintype E] {first second : E → Fin n}

/-! ### Counting the tests that do not fit -/

/-- **Two colourings of the places do not help.** Let every vertex `v` have a colour `x s v` at each
place `s`, and let every test have two colours `y i` that it allows. Then the number of pairs of a
place and a test with different colours is at least the number of edges whose ends have the same
colour at the first place. -/
theorem badEdges_le_card_misfits (x : Bool → Fin n → Fin c) {y : E × Bool → Fin c × Fin c}
    (allowed : ∀ i, (y i).1 = (y i).2 ↔ i.2 = true) :
    badEdges first second (x false) ≤ #{p : Bool × E × Bool |
      x p.1 (placeVertex first second p.2 p.1) ≠ placeColour (y p.2) p.1} := by
  classical
  refine (Finset.card_le_card ?_).trans (Finset.card_image_le (f := fun p => p.2.1))
  intro e he
  rw [Finset.mem_filter] at he
  by_contra none
  have fits (s t : Bool) : x s (placeVertex first second (e, t) s) = placeColour (y (e, t)) s := by
    by_contra ne
    exact none (Finset.mem_image.mpr ⟨(s, e, t), by simpa using ne, rfl⟩)
  have h₁ : x false (first e) = (y (e, false)).1 := fits false false
  have h₂ : x true (second e) = (y (e, false)).2 := fits true false
  have h₃ : x false (second e) = (y (e, true)).1 := fits false true
  have h₄ : x true (second e) = (y (e, true)).2 := fits true true
  have equal : (y (e, true)).1 = (y (e, true)).2 := (allowed (e, true)).mpr rfl
  have different : (y (e, false)).1 ≠ (y (e, false)).2 := fun eq => by
    simpa using (allowed (e, false)).mp eq
  exact different (by rw [← h₁, ← h₂, he.2, h₃, equal, h₄])

omit [Fintype E] in
/-- With at least two colours, every test has two allowed colours that agree with the colouring `χ`
at its first place. They also agree with it at the second place, unless the test belongs to an edge
whose ends have the same colour and asks for different ones. -/
theorem exists_testColours (two : 2 ≤ c) (first second : E → Fin n) (χ : Fin n → Fin c) :
    ∃ ψ : ∀ i : E × Bool, AllowedColours c i.2, ∀ i,
      (ψ i).1.1 = χ (placeVertex first second i false) ∧
      ((ψ i).1.2 = χ (placeVertex first second i true) ↔
        ¬(i.2 = false ∧ χ (first i.1) = χ (second i.1))) := by
  have _ : Nontrivial (Fin c) := Fin.nontrivial_iff_two_le.mpr two
  have each (i : E × Bool) : ∃ y : AllowedColours c i.2,
      y.1.1 = χ (placeVertex first second i false) ∧
      (y.1.2 = χ (placeVertex first second i true) ↔
        ¬(i.2 = false ∧ χ (first i.1) = χ (second i.1))) := by
    obtain ⟨e, _ | _⟩ := i
    · by_cases bad : χ (first e) = χ (second e)
      · obtain ⟨z, hz⟩ := exists_ne (χ (first e))
        exact ⟨⟨(χ (first e), z), by simpa using hz.symm⟩, rfl, by simpa [placeVertex, ← bad]⟩
      · exact ⟨⟨(χ (first e), χ (second e)), by simpa using bad⟩, rfl, by simp [placeVertex, bad]⟩
    · exact ⟨⟨(χ (second e), χ (second e)), by simp⟩, rfl, by simp [placeVertex]⟩
  choose ψ hψ using each
  exact ⟨ψ, hψ⟩

/-- For the colours of `exists_testColours`, the pairs of a place and a test that do not fit are as
many as the edges whose ends have the same colour. -/
theorem card_misfits_eq {χ : Fin n → Fin c} {ψ : ∀ i : E × Bool, AllowedColours c i.2}
    (hψ : ∀ i, (ψ i).1.1 = χ (placeVertex first second i false) ∧
      ((ψ i).1.2 = χ (placeVertex first second i true) ↔
        ¬(i.2 = false ∧ χ (first i.1) = χ (second i.1)))) :
    #{p : Bool × E × Bool |
      χ (placeVertex first second p.2 p.1) ≠ placeColour (ψ p.2).1 p.1} =
        badEdges first second χ := by
  classical
  have inj : Function.Injective fun e : E => (true, e, false) := fun e e' eq => by simpa using eq
  rw [badEdges, ← Finset.card_image_of_injective _ inj]
  congr 1
  ext ⟨s, e, t⟩
  have h := hψ (e, t)
  cases s with
  | false =>
    refine iff_of_false (fun mem => (Finset.mem_filter.mp mem).2 h.1.symm) fun mem => ?_
    obtain ⟨_, _, eq⟩ := Finset.mem_image.mp mem
    simp at eq
  | true =>
    have key : χ (placeVertex first second (e, t) true) ≠ (ψ (e, t)).1.2 ↔
        t = false ∧ χ (first e) = χ (second e) := by
      rw [ne_comm, ne_eq, h.2, not_not]
    constructor
    · intro mem
      obtain ⟨rfl, bad⟩ := key.mp (Finset.mem_filter.mp mem).2
      exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bad⟩, rfl⟩
    · intro mem
      obtain ⟨_, bad, eq⟩ := Finset.mem_image.mp mem
      simp only [Prod.mk.injEq, true_and] at eq
      obtain ⟨rfl, rfl⟩ := eq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        key.mpr ⟨rfl, (Finset.mem_filter.mp bad).2⟩⟩

/-! ### Three steps of claims at the beginning of a run -/

variable [DecidableEq E]

section Steps

variable {V : Type w} [DecidableEq V]

/-- After the histories `h` of a run and `h'` of its replay, the next three steps are the claims of
`roleKernel`. The tokens are written with the names `tok`. -/
structure HasRoleSteps (K : TokenKernel V) (first second : E → Fin n) (tok : RoleToken n c E → V)
    (h h' : List V) : Prop where
  /-- The run draws a fair bit. -/
  place : K h = pushMass (fun s => tok (.bit s)) (uniformVec Bool)
  /-- The replay has a blank token. -/
  still : K h' = Pi.single (tok .blank) 1
  /-- The run draws the vertex at its place of a uniform test. -/
  vertex : ∀ s, K (h ++ [tok (.bit s)]) =
    pushMass (fun i => tok (.vertex (placeVertex first second i s))) (uniformVec (E × Bool))
  /-- The replay draws a uniform test. -/
  test : K (h' ++ [tok .blank]) = pushMass (fun i => tok (.test i)) (uniformVec (E × Bool))
  /-- The run draws a uniform colour. -/
  colour : ∀ s v, K (h ++ [tok (.bit s)] ++ [tok (.vertex v)]) =
    pushMass (fun x => tok (.colour x)) (uniformVec (Fin c))
  /-- The replay draws a uniform pair of colours that its test allows. -/
  colours : ∀ i, K (h' ++ [tok .blank] ++ [tok (.test i)]) =
    pushMass (fun y => tok (.colours y.1)) (uniformVec (AllowedColours c i.2))

variable [Fintype V] {K : TokenKernel V} {tok : RoleToken n c E → V} {h h' : List V} {T : ℕ}
  {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ] {f : List V → U → V}
  {q : List V → List V → ℝ} {m : ℕ} {r : ℝ}

omit [Fintype E] [DecidableEq E] in
/-- The first step of claims. The run draws a place, and the replay learns nothing. -/
private theorem mean_place (hf : IsSampler K T μ f)
    (place : K h = pushMass (fun s => tok (.bit s)) (uniformVec Bool))
    (still : K h' = Pi.single (tok .blank) 1) (len : h.length < T) (len' : h'.length < T) (m : ℕ) :
    pairMean μ f q (m + 1) h h' =
      ∑ s, 1 / 2 * pairMean μ f q m (h ++ [tok (.bit s)]) (h' ++ [tok .blank]) := by
  have certain := ae_eq_of_single (hf.fibres h') (still ▸ hf.law h' len')
  have draw := integral_draw (hf.fibres h) (place ▸ hf.law h len)
    fun b => pairMean μ f q m (h ++ [b]) (h' ++ [tok .blank])
  simp only [uniformVec_apply, Fintype.card_bool, Nat.cast_ofNat] at draw
  rw [pairMean_succ hf.fibres, ← draw]
  refine integral_congr_ae ?_
  filter_upwards [certain] with z hz
  rw [hz]

omit [DecidableEq E] in
/-- **Every sampler.** Let the next three steps of a run and its replay be claims about a
colouring, and let `m` more steps follow. Suppose that the question `q` has a mean of at least `r`
after claims that do not fit, and a mean of at least `0` after claims that fit. If every colouring
leaves at least `b` of the `k` edges with two ends of one colour, then the mean of the question
before the claims is at least `r * b / (4 k)`. -/
theorem HasRoleSteps.le_pairMean [Nonempty E] (steps : HasRoleSteps K first second tok h h')
    (hf : IsSampler K T μ f) (len : h.length + 3 ≤ T) (len' : h'.length + 3 ≤ T) (hr : 0 ≤ r)
    (cost : ∀ s v x (i : E × Bool) (y : Fin c × Fin c), (y.1 = y.2 ↔ i.2 = true) →
      (if v = placeVertex first second i s ∧ x = placeColour y s then 0 else r) ≤
        pairMean μ f q m (h ++ [tok (.bit s)] ++ [tok (.vertex v)] ++ [tok (.colour x)])
          (h' ++ [tok .blank] ++ [tok (.test i)] ++ [tok (.colours y)]))
    {b : ℕ} (bad : ∀ χ : Fin n → Fin c, b ≤ badEdges first second χ) :
    r * b / (4 * Fintype.card E) ≤ pairMean μ f q (m + 3) h h' := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  have _ : Nonempty (Fin n) := ⟨first e₀⟩
  have sizes (s : Bool) : (h ++ [tok (.bit s)]).length < T ∧ (h' ++ [tok .blank]).length < T ∧
      (∀ v, (h ++ [tok (.bit s)] ++ [tok (.vertex v)]).length < T) ∧
      ∀ i, (h' ++ [tok .blank] ++ [tok (.test i)]).length < T := by
    refine ⟨?_, ?_, fun v => ?_, fun i => ?_⟩ <;>
      simp only [List.length_append, List.length_singleton] <;> omega
  -- the mean after the third step, for one noise `z` of this step
  let D (s : Bool) (v : Fin n) (i : E × Bool) (z : U) : ℝ :=
    pairMean μ f q m
      (h ++ [tok (.bit s)] ++ [tok (.vertex v)] ++ [f (h ++ [tok (.bit s)] ++ [tok (.vertex v)]) z])
      (h' ++ [tok .blank] ++ [tok (.test i)] ++ [f (h' ++ [tok .blank] ++ [tok (.test i)]) z])
  have int (s v i) : Integrable (D s v i) μ := integrable_pairMean hf.fibres q m _ _
  -- what the pair of the place `s` and the test `i` costs for this noise, whatever the run says
  let L (s : Bool) (i : E × Bool) (z : U) : ℝ := r ⊓ D s (placeVertex first second i s) i z
  have intL (s i) : Integrable (L s i) μ := (integrable_const r).inf (int s _ i)
  have answers : ∀ᵐ z ∂μ, (∀ s v, ∃ x : Fin c,
      f (h ++ [tok (.bit s)] ++ [tok (.vertex v)]) z = tok (.colour x)) ∧
      ∀ i : E × Bool, ∃ y : AllowedColours c i.2,
        f (h' ++ [tok .blank] ++ [tok (.test i)]) z = tok (.colours y.1) := by
    filter_upwards [
      ae_all_iff.mpr fun s => ae_all_iff.mpr fun v =>
        ae_exists_draw (steps.colour s v ▸ hf.law _ ((sizes s).2.2.1 v)),
      ae_all_iff.mpr fun i => ae_exists_draw (steps.colours i ▸ hf.law _ ((sizes true).2.2.2 i))]
      with z hz hz' using ⟨hz, hz'⟩
  have below (s v i) : ∫ z, L s i z ∂μ ≤ ∫ z, D s v i z ∂μ := by
    refine integral_mono_ae (intL s i) (int s v i) ?_
    filter_upwards [answers] with z hz
    by_cases eq : v = placeVertex first second i s
    · rw [eq]
      exact inf_le_right
    · obtain ⟨x, hx⟩ := hz.1 s v
      obtain ⟨y, hy⟩ := hz.2 i
      refine inf_le_left.trans ?_
      have := cost s v x i y.1 y.2
      rw [ite_eq_right fun both => eq both.1] at this
      simpa only [D, hx, hy] using this
  -- the second step: whatever the run draws, the test of the replay is uniform
  have second_step (s : Bool) : ∑ i, 1 / (2 * Fintype.card E : ℝ) * ∫ z, L s i z ∂μ ≤
      pairMean μ f q (m + 2) (h ++ [tok (.bit s)]) (h' ++ [tok .blank]) := by
    let G (b : V) : ℝ := Finset.univ.inf' Finset.univ_nonempty fun v =>
      pairMean μ f q (m + 1) (h ++ [tok (.bit s)] ++ [tok (.vertex v)]) (h' ++ [tok .blank] ++ [b])
    have draw := integral_draw (hf.fibres (h' ++ [tok .blank]))
      (steps.test ▸ hf.law _ (sizes s).2.1) G
    have card : (Fintype.card (E × Bool) : ℝ) = 2 * Fintype.card E := by
      rw [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, mul_comm, Nat.cast_ofNat]
    simp only [uniformVec_apply, card] at draw
    calc ∑ i, 1 / (2 * Fintype.card E : ℝ) * ∫ z, L s i z ∂μ
        ≤ ∑ i, 1 / (2 * Fintype.card E : ℝ) * G (tok (.test i)) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Finset.le_inf' _ _ fun v _ => ?_
          rw [pairMean_succ hf.fibres]
          exact below s v i
      _ = ∫ z, G (f (h' ++ [tok .blank]) z) ∂μ := draw.symm
      _ ≤ _ := by
          rw [pairMean_succ hf.fibres]
          refine integral_mono_ae (integrable_comp_of_measurableFibres (hf.fibres _) G)
            (integrable_pairMean hf.fibres q (m + 1) _ _) ?_
          filter_upwards [ae_exists_draw (steps.vertex s ▸ hf.law _ (sizes s).1)] with z hz
          obtain ⟨i, hi⟩ := hz
          rw [hi]
          exact Finset.inf'_le _ (Finset.mem_univ _)
  -- the third step: for almost every noise at least `b` pairs cost `r`
  have count : r * b ≤ ∑ s, ∑ i, ∫ z, L s i z ∂μ := by
    have all : r * b = ∫ _ : U, r * b ∂μ := by rw [integral_const, probReal_univ, one_smul]
    simp only [← integral_finsetSum _ fun i _ => intL _ i]
    rw [← integral_finsetSum _ fun s _ => integrable_finsetSum _ fun i _ => intL s i, all]
    refine integral_mono_ae (integrable_const _)
      (integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun i _ => intL s i) ?_
    filter_upwards [answers] with z hz
    choose x hx using hz.1
    choose y hy using hz.2
    have many := (bad (x false)).trans
      (badEdges_le_card_misfits (first := first) (second := second) x fun i => (y i).2)
    calc r * b ≤ r * #{p : Bool × E × Bool |
          x p.1 (placeVertex first second p.2 p.1) ≠ placeColour (y p.2).1 p.1} := by
          gcongr
      _ = ∑ s, ∑ i,
          if x s (placeVertex first second i s) ≠ placeColour (y i).1 s then r else 0 := by
          rw [← Fintype.sum_prod_type', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
            mul_comm]
      _ ≤ ∑ s, ∑ i, L s i z := by
          refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun i _ => ?_
          have price := cost s (placeVertex first second i s)
            (x s (placeVertex first second i s)) i (y i).1 (y i).2
          have value : D s (placeVertex first second i s) i z = pairMean μ f q m
              (h ++ [tok (.bit s)] ++ [tok (.vertex (placeVertex first second i s))] ++
                [tok (.colour (x s (placeVertex first second i s)))])
              (h' ++ [tok .blank] ++ [tok (.test i)] ++ [tok (.colours (y i).1)]) := by
            simp only [D, hx, hy]
          refine le_inf ?_ ?_
          · split_ifs
            exacts [le_rfl, hr]
          · rw [value]
            refine le_trans (le_of_eq ?_) price
            by_cases fits : x s (placeVertex first second i s) = placeColour (y i).1 s <;>
              simp [fits]
  rw [show m + 3 = m + 2 + 1 from rfl, mean_place hf steps.place steps.still (by omega) (by omega)]
  calc r * b / (4 * Fintype.card E)
      ≤ (∑ s, ∑ i, ∫ z, L s i z ∂μ) / (4 * Fintype.card E) := by gcongr
    _ = ∑ s : Bool, 1 / 2 * ∑ i, 1 / (2 * Fintype.card E : ℝ) * ∫ z, L s i z ∂μ := by
        simp only [← Finset.mul_sum]
        ring
    _ ≤ _ := Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (second_step s) (by norm_num)

end Steps

/-! ### A sampler for every colouring -/

/-- The noise of one step: a fair bit, a test and a permutation of the colours. -/
abbrev RoleNoise (c : ℕ) (E : Type u) : Type u := Bool × (E × Bool) × Equiv.Perm (Fin c)

section Noise

variable [Nonempty E] {V : Type w} [DecidableEq V] [MeasurableSpace (RoleNoise c E)]
  [MeasurableSingletonClass (RoleNoise c E)]

/-- The uniform law of the noise. -/
noncomputable abbrev roleLaw (c : ℕ) (E : Type u) [Fintype E] [DecidableEq E] [Nonempty E]
    [MeasurableSpace (RoleNoise c E)] : Measure (RoleNoise c E) :=
  toMeasure (uniformVec (RoleNoise c E)) isProbVec_uniformVec

/-- The bit in the noise is fair. -/
theorem isCalibrated_noiseBit (e : Bool → V) :
    IsCalibrated (roleLaw c E) (fun z => e z.1) (pushMass e (uniformVec Bool)) :=
  isCalibrated_part pushMass_fst_uniformVec e

/-- The test in the noise is uniform. -/
theorem isCalibrated_noiseTest (e : E × Bool → V) :
    IsCalibrated (roleLaw c E) (fun z => e z.2.1) (pushMass e (uniformVec (E × Bool))) :=
  isCalibrated_part (pushMass_part pushMass_snd_uniformVec pushMass_fst_uniformVec) e

omit [MeasurableSpace (RoleNoise c E)] [MeasurableSingletonClass (RoleNoise c E)] in
private theorem pushMass_noisePerm :
    pushMass (fun z : RoleNoise c E => z.2.2) (uniformVec _) = uniformVec (Equiv.Perm (Fin c)) :=
  pushMass_part pushMass_snd_uniformVec pushMass_snd_uniformVec

/-- The permutation in the noise moves a colour to a uniform one. -/
theorem isCalibrated_noiseColour (x : Fin c) (e : Fin c → V) :
    IsCalibrated (roleLaw c E) (fun z => e (z.2.2 x)) (pushMass e (uniformVec (Fin c))) :=
  isCalibrated_part (pushMass_part pushMass_noisePerm (pushMass_perm x)) e

/-- A permutation of the colours keeps the pairs that a test allows. -/
def permuteAllowed {same : Bool} (y : AllowedColours c same) (τ : Equiv.Perm (Fin c)) :
    AllowedColours c same :=
  ⟨(τ y.1.1, τ y.1.2), τ.injective.eq_iff.trans y.2⟩

/-- A uniform permutation moves an allowed pair to a uniform allowed pair. -/
theorem pushMass_permuteAllowed {same : Bool} (y : AllowedColours c same) :
    pushMass (permuteAllowed y) (uniformVec _) = uniformVec (AllowedColours c same) := by
  have move (b b' : AllowedColours c same) :
      ∃ σ : Equiv.Perm (Fin c), σ b.1.1 = b'.1.1 ∧ σ b.1.2 = b'.1.2 := by
    cases same with
    | true =>
      have hb : b.1.1 = b.1.2 := b.2.mpr rfl
      have hb' : b'.1.1 = b'.1.2 := b'.2.mpr rfl
      refine ⟨Equiv.swap b.1.1 b'.1.1, Equiv.swap_apply_left _ _, ?_⟩
      rw [← hb, ← hb', Equiv.swap_apply_left]
    | false =>
      have ne (b : AllowedColours c false) : b.1.1 ≠ b.1.2 := fun eq => by simpa using b.2.mp eq
      have inj (b : AllowedColours c false) :
          Function.Injective fun i : Bool => if i then b.1.1 else b.1.2 := by
        intro i j
        cases i <;> cases j <;> simp [ne b, (ne b).symm]
      obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ _ (inj b) (inj b')
      exact ⟨σ, hσ true, hσ false⟩
  refine pushMass_uniformVec_of_moves fun b b' => ?_
  obtain ⟨σ, h₁, h₂⟩ := move b b'
  refine ⟨Equiv.mulLeft σ, fun τ => ?_⟩
  simp [permuteAllowed, Subtype.ext_iff, Prod.ext_iff, ← h₁, ← h₂]

/-- The permutation in the noise moves an allowed pair of colours to a uniform allowed pair. -/
theorem isCalibrated_noiseColours {same : Bool} (y : AllowedColours c same)
    (e : Fin c × Fin c → V) :
    IsCalibrated (roleLaw c E) (fun z => e (z.2.2 y.1.1, z.2.2 y.1.2))
      (pushMass (fun y => e y.1) (uniformVec (AllowedColours c same))) :=
  isCalibrated_part (pushMass_part pushMass_noisePerm (pushMass_permuteAllowed y))
    fun y : AllowedColours c same => e y.1

omit [DecidableEq E] [Nonempty E] [DecidableEq V] in
/-- All answers that read this noise have measurable fibres. -/
theorem measurableFibres_noise (σ : RoleNoise c E → V) : MeasurableFibres σ :=
  fun _ => (Set.toFinite _).measurableSet

/-- The steps `f` play the colouring `χ` after the histories `h` of a run and `h'` of its replay.
The run takes its place, its test and a permutation of the colours from the noise, and it gives the
vertex its colour in `χ`. The replay gives every test the colours `ψ`. The permutation moves all
colours together. -/
structure PlaysColouring (first second : E → Fin n) (tok : RoleToken n c E → V) (h h' : List V)
    (χ : Fin n → Fin c) (ψ : ∀ i : E × Bool, AllowedColours c i.2)
    (f : List V → RoleNoise c E → V) : Prop where
  place : ∀ z, f h z = tok (.bit z.1)
  still : ∀ z, f h' z = tok .blank
  vertex : ∀ s z, f (h ++ [tok (.bit s)]) z = tok (.vertex (placeVertex first second z.2.1 s))
  test : ∀ z, f (h' ++ [tok .blank]) z = tok (.test z.2.1)
  colour : ∀ s v z, f (h ++ [tok (.bit s)] ++ [tok (.vertex v)]) z = tok (.colour (z.2.2 (χ v)))
  colours : ∀ i z, f (h' ++ [tok .blank] ++ [tok (.test i)]) z =
    tok (.colours (z.2.2 (ψ i).1.1, z.2.2 (ψ i).1.2))

omit [DecidableEq V] in
/-- **A sampler that plays a colouring.** In the setting of `HasRoleSteps.le_pairMean` let the
question have the mean `r` after claims that do not fit and the mean `0` after claims that fit. If
the steps play the colouring `χ`, and the tests take the colours of `exists_testColours`, then the
mean of the question before the claims is `r / (4 k)` times the number of edges with two ends of one
colour. -/
theorem PlaysColouring.pairMean_eq [Fintype V] {tok : RoleToken n c E → V} {h h' : List V}
    {χ : Fin n → Fin c} {ψ : ∀ i : E × Bool, AllowedColours c i.2}
    {f : List V → RoleNoise c E → V} (plays : PlaysColouring first second tok h h' χ ψ f)
    (hψ : ∀ i, (ψ i).1.1 = χ (placeVertex first second i false) ∧
      ((ψ i).1.2 = χ (placeVertex first second i true) ↔
        ¬(i.2 = false ∧ χ (first i.1) = χ (second i.1))))
    {q : List V → List V → ℝ} {m : ℕ} {r : ℝ}
    (cost : ∀ s v x (i : E × Bool) (y : Fin c × Fin c), (y.1 = y.2 ↔ i.2 = true) →
      pairMean (roleLaw c E) f q m
        (h ++ [tok (.bit s)] ++ [tok (.vertex v)] ++ [tok (.colour x)])
        (h' ++ [tok .blank] ++ [tok (.test i)] ++ [tok (.colours y)]) =
          if v = placeVertex first second i s ∧ x = placeColour y s then 0 else r) :
    pairMean (roleLaw c E) f q (m + 3) h h' =
      r * badEdges first second χ / (4 * Fintype.card E) := by
  have fibres (g : List V) : MeasurableFibres (f g) := measurableFibres_noise _
  have card : (Fintype.card (E × Bool) : ℝ) = 2 * Fintype.card E := by
    rw [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, mul_comm, Nat.cast_ofNat]
  -- the third step
  have third (s : Bool) (i : E × Bool) : pairMean (roleLaw c E) f q (m + 1)
      (h ++ [tok (.bit s)] ++ [tok (.vertex (placeVertex first second i s))])
      (h' ++ [tok .blank] ++ [tok (.test i)]) =
        if χ (placeVertex first second i s) ≠ placeColour (ψ i).1 s then r else 0 := by
    rw [pairMean_succ fibres]
    have same (z : RoleNoise c E) : pairMean (roleLaw c E) f q m
        (h ++ [tok (.bit s)] ++ [tok (.vertex (placeVertex first second i s))] ++
          [f (h ++ [tok (.bit s)] ++ [tok (.vertex (placeVertex first second i s))]) z])
        (h' ++ [tok .blank] ++ [tok (.test i)] ++ [f (h' ++ [tok .blank] ++ [tok (.test i)]) z]) =
          if χ (placeVertex first second i s) ≠ placeColour (ψ i).1 s then r else 0 := by
      rw [plays.colour, plays.colours, cost _ _ _ _ (z.2.2 (ψ i).1.1, z.2.2 (ψ i).1.2)
        (permuteAllowed (ψ i) z.2.2).2]
      have moved : placeColour (z.2.2 (ψ i).1.1, z.2.2 (ψ i).1.2) s =
          z.2.2 (placeColour (ψ i).1 s) := by
        cases s <;> rfl
      rw [moved]
      by_cases eq : χ (placeVertex first second i s) = placeColour (ψ i).1 s <;> simp [eq]
    simp only [same, integral_const, probReal_univ, one_smul]
  -- the second step
  have second_step (s : Bool) : pairMean (roleLaw c E) f q (m + 2) (h ++ [tok (.bit s)])
      (h' ++ [tok .blank]) = ∑ i, 1 / (2 * Fintype.card E : ℝ) *
        if χ (placeVertex first second i s) ≠ placeColour (ψ i).1 s then r else 0 := by
    have draw := integral_draw (measurableFibres_noise (c := c) (E := E) fun z => z.2.1)
      (isCalibrated_noiseTest id) fun i =>
        if χ (placeVertex first second i s) ≠ placeColour (ψ i).1 s then r else 0
    simp only [uniformVec_apply, card, id_eq] at draw
    rw [pairMean_succ fibres, ← draw]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [plays.vertex, plays.test, third]
  have draw := integral_draw (measurableFibres_noise (c := c) (E := E) fun z => z.1)
    (isCalibrated_noiseBit id) fun s =>
      pairMean (roleLaw c E) f q (m + 2) (h ++ [tok (.bit s)]) (h' ++ [tok .blank])
  simp only [uniformVec_apply, Fintype.card_bool, id_eq] at draw
  rw [show m + 3 = m + 2 + 1 from rfl, pairMean_succ fibres]
  simp only [plays.place, plays.still]
  rw [draw]
  simp only [second_step]
  have total : (badEdges first second χ : ℝ) = ∑ s, ∑ i,
      if χ (placeVertex first second i s) ≠ placeColour (ψ i).1 s then 1 else 0 := by
    rw [← card_misfits_eq hψ, Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  calc ∑ s : Bool, 1 / (2 : ℝ) * ∑ i, 1 / (2 * Fintype.card E : ℝ) *
        (if χ (placeVertex first second i s) ≠ placeColour (ψ i).1 s then r else 0)
      = ∑ s, ∑ i, r / (4 * Fintype.card E) *
          if χ (placeVertex first second i s) ≠ placeColour (ψ i).1 s then 1 else 0 := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
    _ = r * badEdges first second χ / (4 * Fintype.card E) := by
        simp only [← Finset.mul_sum]
        rw [total]
        ring

end Noise

/-! ### The claims alone -/

section Claims

open RoleToken

private theorem nonempty_allowedColours (two : 2 ≤ c) (same : Bool) :
    Nonempty (AllowedColours c same) := by
  have _ : Nontrivial (Fin c) := Fin.nontrivial_iff_two_le.mpr two
  obtain ⟨x, z, ne⟩ := exists_pair_ne (Fin c)
  cases same with
  | false => exact ⟨⟨(x, z), by simpa using ne⟩⟩
  | true => exact ⟨⟨(x, x), by simp⟩⟩

variable [Nonempty E]

/-- The kernel gives a probability vector after every history. -/
theorem isRowStochastic_roleKernel (two : 2 ≤ c) :
    IsRowStochastic (roleKernel (c := c) first second) := by
  have _ := nonempty_allowedColours two
  have _ : Nonempty (Fin c) := ⟨⟨0, by omega⟩⟩
  intro h
  unfold roleKernel
  split
  · exact isProbVec_pushMass _ isProbVec_fairCoin
  · exact isProbVec_pushMass _ isProbVec_fairCoin
  · exact isProbVec_pushMass _ isProbVec_uniformVec
  · exact isProbVec_pushMass _ isProbVec_uniformVec
  · exact isProbVec_pushMass _ isProbVec_uniformVec
  · exact isProbVec_pushMass _ isProbVec_uniformVec
  · exact Basic.Decision.isProbVec_single _

omit [Nonempty E] in
/-- The three steps after the change are the claims. -/
theorem hasRoleSteps_roleKernel : HasRoleSteps (roleKernel (c := c) first second) first second id
    [bit false] [bit true] where
  place := congrArg (pushMass bit) fairCoin_eq_uniformVec
  still := rfl
  vertex _ := rfl
  test := rfl
  colour _ _ := rfl
  colours _ := rfl

/-- **Every sampler.** Let there be an edge, and let every colouring leave at least `b` of the `k`
edges with two ends of one colour. Then the claims do not fit with probability at least
`b / (4 k)`. -/
theorem le_misfit {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
    {f : List (RoleToken n c E) → U → RoleToken n c E}
    (hf : IsSampler (roleKernel first second) 4 μ f) {b : ℕ}
    (bad : ∀ χ : Fin n → Fin c, b ≤ badEdges first second χ) :
    b / (4 * Fintype.card E : ℝ) ≤
      pairMean μ f (misfit first second) 3 [bit false] [bit true] := by
  have key := hasRoleSteps_roleKernel.le_pairMean (q := misfit first second) (m := 0) (r := 1) hf
    le_rfl le_rfl zero_le_one (fun s v x i y _ => by rw [pairMean_zero]; exact le_rfl) bad
  rwa [one_mul] at key

/-- The sampler that plays the colouring `χ`. The tests take the colours `ψ`, and the permutation in
the noise moves all colours together. -/
def roleSampler (first second : E → Fin n) (χ : Fin n → Fin c)
    (ψ : ∀ i : E × Bool, AllowedColours c i.2) :
    List (RoleToken n c E) → RoleNoise c E → RoleToken n c E
  | [], z => bit z.1
  | [bit false], z => bit z.1
  | [bit false, bit s], z => vertex (placeVertex first second z.2.1 s)
  | [bit true, _], z => test z.2.1
  | [_, _, vertex v], z => colour (z.2.2 (χ v))
  | [_, _, test i], z => colours (z.2.2 (ψ i).1.1, z.2.2 (ψ i).1.2)
  | _, _ => blank

variable [MeasurableSpace (RoleNoise c E)] [MeasurableSingletonClass (RoleNoise c E)]
  {χ : Fin n → Fin c} {ψ : ∀ i : E × Bool, AllowedColours c i.2}

/-- The sampler has the laws of the kernel. -/
theorem isSampler_roleSampler :
    IsSampler (roleKernel first second) 4 (roleLaw c E) (roleSampler first second χ ψ) := by
  refine ⟨fun h => measurableFibres_noise _, fun h short => ?_⟩
  clear short
  unfold roleKernel
  split
  · rw [fairCoin_eq_uniformVec]
    exact isCalibrated_noiseBit bit
  · rw [fairCoin_eq_uniformVec]
    exact isCalibrated_noiseBit bit
  · rename_i s
    exact isCalibrated_noiseTest fun i => vertex (placeVertex first second i s)
  · exact isCalibrated_noiseTest test
  · rename_i a b v
    have eq : roleSampler first second χ ψ [a, b, vertex v] = fun z => colour (z.2.2 (χ v)) := by
      funext z
      rw [roleSampler]
    rw [eq]
    exact isCalibrated_noiseColour (χ v) colour
  · rename_i a b i
    have eq : roleSampler first second χ ψ [a, b, test i] =
        fun z => colours (z.2.2 (ψ i).1.1, z.2.2 (ψ i).1.2) := by
      funext z
      rw [roleSampler]
    rw [eq]
    exact isCalibrated_noiseColours (ψ i) colours
  · have eq : roleSampler first second χ ψ h = fun _ => blank := by
      funext z
      rw [roleSampler] <;> assumption
    rw [eq]
    exact isCalibrated_const _ _

/-- **The bound is attained.** Let the tests take the colours of `exists_testColours`. Then the
sampler that plays the colouring `χ` lets the claims not fit with probability exactly `1 / (4 k)`
times the number of edges with two ends of one colour. -/
theorem misfit_roleSampler (hψ : ∀ i, (ψ i).1.1 = χ (placeVertex first second i false) ∧
      ((ψ i).1.2 = χ (placeVertex first second i true) ↔
        ¬(i.2 = false ∧ χ (first i.1) = χ (second i.1)))) :
    pairMean (roleLaw c E) (roleSampler first second χ ψ) (misfit first second) 3 [bit false]
      [bit true] = badEdges first second χ / (4 * Fintype.card E) := by
  have plays : PlaysColouring first second id [bit false] [bit true] χ ψ
      (roleSampler first second χ ψ) :=
    ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  have key := plays.pairMean_eq hψ (q := misfit first second) (m := 0) (r := 1)
    fun s v x i y _ => by rw [pairMean_zero]; rfl
  rwa [one_mul] at key

end Claims

end WhichStep.Replay
