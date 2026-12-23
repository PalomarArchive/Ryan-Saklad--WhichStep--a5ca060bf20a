module

public import WhichStep.Replay.TwoWorldsRange

/-! # The last two steps of two runs, when the chances of success climb a staircase

Two runs read one noise. Each has two steps left. The first of these draws one of `N` tokens with
the numbers `0, …, N - 1`, uniformly in both runs. After the token with the number `r` the first run
succeeds with probability `(r + φ) / N` and the second with probability `(r + φ') / N`. The marks
`φ` and `φ'` are `0` or `1`, and they may depend on the run and on the token.

How likely is it that the first run fails and the second succeeds? Every token with `φ = 0` and
`φ' = 1` costs `1 / N ^ 2`, and nothing else has to cost anything.

* `card_div_sq_le_lastTwo`: under every joint law of the two runs the chance is at least the number
  of these tokens, divided by `N ^ 2`.
* `lastTwo_eq_card_div_sq`: if both runs draw the same token and the last step compares one uniform
  number with `r + φ` and `r + φ'`, the chance is exactly this.

So two such steps turn a relation between two histories into a cost. `RescueThreeColours.lean` and
`TwoChangesBlocks.lean` build kernels from graphs and from matrices in this way.

The file also has the lemmas that these constructions share: one step on one noise
(`pairMean_succ`), the opposite outcome after the change (`pairMean_rescues_add_opposite`), the
outcome that reads the last token (`lastIs`), and steps that read a part of a uniform noise
(`isCalibrated_part`).
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open scoped Finset
open Basic.Decision (integrable_comp_of_measurableFibres integral_comp_eq_sum_fibres)
open Basic.Probability (IsCoupling bernoulliVec bernoulliVec_apply_false isProbVec_uniformVec
  pushMass pushMass_comp pushMass_integral pushMass_sum pushMass_uniformVec_apply toMeasure
  toMeasure_real_setOf uniformVec uniformVec_apply)
open Basic.Sampling (IsCalibrated MeasurableFibres sharedNoiseTable)
open Basic.Sequence (JointPolicy TokenKernel coupledTrace)

universe u v

/-! ### One step on one noise -/

section Step

variable {V : Type u} {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
  {f : List V → U → V}

/-- With no step left, the mean of a question is its value at the two histories. -/
theorem pairMean_zero (c : List V → List V → ℝ) (h h' : List V) :
    pairMean μ f c 0 h h' = c h h' := by
  simp [pairMean]

/-- A step whose token is certain gives this token for almost every noise. -/
theorem ae_eq_of_single [DecidableEq V] {σ : U → V} {b : V} (fib : MeasurableFibres σ)
    (law : IsCalibrated μ σ (Pi.single b 1)) : ∀ᵐ z ∂μ, σ z = b := by
  have one : μ.real {z | σ z = b} = 1 := by rw [law b, Pi.single_eq_same]
  rw [measureReal_def, ENNReal.toReal_eq_one_iff] at one
  exact (mem_ae_iff_prob_eq_one (fib b)).mpr one

variable [Fintype V]

/-- **One step on one noise.** The mean of a question about two continuations is the average, over
the noise of the next step, of the mean after the two next tokens. -/
theorem pairMean_succ (fibres : ∀ h, MeasurableFibres (f h)) (c : List V → List V → ℝ) (m : ℕ)
    (h h' : List V) :
    pairMean μ f c (m + 1) h h' = ∫ z, pairMean μ f c m (h ++ [f h z]) (h' ++ [f h' z]) ∂μ := by
  rw [integral_comp_eq_sum_fibres (MeasurableFibres.prodMk (fibres h) (fibres h'))
    fun p => pairMean μ f c m (h ++ [p.1]) (h' ++ [p.2]), Fintype.sum_prod_type,
    pairMean_eq_coupledTrace_mean fibres, coupledTrace_mean_succ]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
  rw [pairMean_eq_coupledTrace_mean fibres]
  simp [sharedNoiseTable, Prod.ext_iff]

/-- The mean after the two next tokens is integrable in the noise of the next step. -/
theorem integrable_pairMean (fibres : ∀ h, MeasurableFibres (f h)) (c : List V → List V → ℝ)
    (m : ℕ) (h h' : List V) :
    Integrable (fun z => pairMean μ f c m (h ++ [f h z]) (h' ++ [f h' z])) μ :=
  integrable_comp_of_measurableFibres (MeasurableFibres.prodMk (fibres h) (fibres h'))
    fun p => pairMean μ f c m (h ++ [p.1]) (h' ++ [p.2])

/-- The mean of a function of the next token, when this token is `e x` for a draw `x` from `p`. -/
theorem integral_draw [DecidableEq V] {X : Type*} [Fintype X] {e : X → V} {p : X → ℝ}
    {σ : U → V} (fib : MeasurableFibres σ) (law : IsCalibrated μ σ (pushMass e p)) (G : V → ℝ) :
    ∫ z, G (σ z) ∂μ = ∑ x, p x * G (e x) := by
  rw [integral_comp_eq_sum_fibres fib, ← pushMass_integral e p G]
  exact Finset.sum_congr rfl fun b _ => by rw [law b]

/-- If the next token is `e x` for a draw `x`, then for almost every noise it is one of the
tokens `e x`. -/
theorem ae_exists_draw [DecidableEq V] {X : Type*} [Fintype X] {e : X → V} {p : X → ℝ}
    {σ : U → V} (law : IsCalibrated μ σ (pushMass e p)) : ∀ᵐ z ∂μ, ∃ x, σ z = e x := by
  have null (b : V) : ∀ᵐ z ∂μ, σ z = b → ∃ x, b = e x := by
    by_cases hb : ∃ x, b = e x
    · exact .of_forall fun _ _ => hb
    · have zero : μ.real {z | σ z = b} = 0 := by
        rw [law b]
        exact Finset.sum_eq_zero fun x _ => ite_eq_right fun hx => hb ⟨x, hx.symm⟩
      rw [measureReal_eq_zero_iff] at zero
      rw [ae_iff]
      simpa [hb] using zero
  filter_upwards [ae_all_iff.mpr null] with z hz
  exact hz _ rfl

/-- **The opposite outcome after the change.** Two runs continue the histories `h` and `h'` on one
noise. Let the outcome `g'` agree with `g` on all transcripts that start with `h`, and let it be
`1 - g` on all transcripts that start with `h'`. Take the chance that the first run fails and the
second succeeds, for `g` and for `g'`. The two chances add up to the chance that the first run
fails. -/
theorem pairMean_rescues_add_opposite {K : TokenKernel V} {T : ℕ} (hf : IsSampler K T μ f)
    {g g' : List V → ℝ} (m : ℕ) {h h' : List V} (fits : h.length + m ≤ T)
    (same : ∀ w, g' (h ++ w) = g (h ++ w)) (opposite : ∀ w, g' (h' ++ w) = 1 - g (h' ++ w)) :
    pairMean μ f (rescues g) m h h' + pairMean μ f (rescues g') m h h' = 1 - value K g m h := by
  induction m generalizing h h' with
  | zero =>
    have eq := same []
    have eq' := opposite []
    rw [List.append_nil] at eq eq'
    rw [pairMean_zero, pairMean_zero, value_at_end, rescues, rescues, eq, eq']
    ring
  | succ m ih =>
    have next (z : U) := ih (h := h ++ [f h z]) (h' := h' ++ [f h' z]) (by simp; omega)
      (fun w => by simpa using same (f h z :: w)) fun w => by simpa using opposite (f h' z :: w)
    have mean : ∫ z, value K g m (h ++ [f h z]) ∂μ = value K g (m + 1) h := by
      rw [integral_comp_eq_sum_fibres (hf.fibres h) fun b => value K g m (h ++ [b]),
        value_one_step]
      exact Finset.sum_congr rfl fun b _ => by rw [hf.law h (by omega) b]
    rw [pairMean_succ hf.fibres, pairMean_succ hf.fibres, ← integral_add
      (integrable_pairMean hf.fibres _ _ _ _) (integrable_pairMean hf.fibres _ _ _ _)]
    simp_rw [next]
    rw [integral_sub (integrable_const _) (integrable_comp_of_measurableFibres (hf.fibres h)
      fun b => value K g m (h ++ [b])), integral_const, probReal_univ, one_smul, mean]

end Step

/-! ### The last two steps -/

section LastTwo

variable {V : Type u} [Fintype V]

/-- If success has values in `[0, 1]`, the chance that the first run fails and the second succeeds
is at least the difference of the two chances of success. -/
private theorem sub_le_rescue {p q : V → ℝ} {J : V → V → ℝ} (hJ : IsCoupling p q J)
    {a b : V → ℝ} (unit : ∀ c, a c ∈ Icc (0 : ℝ) 1) (unit' : ∀ c, b c ∈ Icc (0 : ℝ) 1) :
    max 0 (∑ c, q c * b c - ∑ c, p c * a c) ≤ ∑ c, ∑ c', J c c' * ((1 - a c) * b c') := by
  refine max_le (Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun c' _ =>
    mul_nonneg (hJ.nonneg c c') (mul_nonneg (sub_nonneg.mpr (unit c).2) (unit' c').1)) ?_
  have key := hJ.potentials_le_reward (fun c c' => (1 - a c) * b c') (u := fun c => -a c)
    (v := b) fun c c' => by nlinarith [mul_nonneg (unit c).1 (sub_nonneg.mpr (unit' c').2)]
  simp only [mul_neg, Finset.sum_neg_distrib] at key
  linarith

variable {P : Type*} {N : ℕ}

/-- The token with the number `r` is the unit cell from `r` to `r + 1`. This is the length of the
part of the cells in `S` that lies below `x`, up to a constant. -/
private noncomputable def covered (rank : P ≃ Fin N) (S : Finset P) (x : ℝ) : ℝ :=
  ∑ i ∈ S, (min x (rank i + 1) - min x (rank i))

private theorem covered_sub_le [Fintype P] (rank : P ≃ Fin N) (S : Finset P) (x y : ℝ) :
    covered rank S y - covered rank S x ≤ max 0 (y - x) := by
  have mono (i : P) {x y : ℝ} (hxy : x ≤ y) :
      min x ((rank i : ℝ) + 1) - min x (rank i) ≤ min y ((rank i : ℝ) + 1) - min y (rank i) := by
    rcases le_total y (rank i) with h | h
    · rw [min_eq_left h, min_eq_left (h.trans (by linarith)), min_eq_left (hxy.trans h),
        min_eq_left ((hxy.trans h).trans (by linarith))]
      simp
    · rw [min_eq_right h]
      rcases le_total x (rank i) with h' | h'
      · rw [min_eq_left h', min_eq_left (h'.trans (by linarith)), sub_self, sub_nonneg]
        exact le_min h (by linarith)
      · rw [min_eq_right h']
        exact sub_le_sub_right (min_le_min_right _ hxy) _
  rcases le_total y x with h | h
  · exact le_max_of_le_left (sub_nonpos.mpr (Finset.sum_le_sum fun i _ => mono i h))
  · refine le_max_of_le_right ?_
    have all : covered rank S y - covered rank S x ≤
        covered rank Finset.univ y - covered rank Finset.univ x := by
      simp only [covered, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ =>
        sub_nonneg.mpr (mono i h)
    have total (x : ℝ) : covered rank Finset.univ x = min x N - min x 0 := by
      have telescope := Finset.sum_range_sub (fun j : ℕ => min x (j : ℝ)) N
      rw [← Nat.cast_zero (R := ℝ), ← telescope, covered,
        ← Fin.sum_univ_eq_sum_range (fun j : ℕ => min x ((j + 1 : ℕ) : ℝ) - min x (j : ℝ)) N,
        ← rank.sum_comp]
      simp
    rw [total, total] at all
    have top : min y (N : ℝ) - min x N ≤ y - x := by
      rcases le_total x (N : ℝ) with h' | h'
      · rw [min_eq_left h']
        exact sub_le_sub_right (min_le_left _ _) _
      · rw [min_eq_right h', min_eq_right (h'.trans h)]
        linarith
    have bottom : min x (0 : ℝ) ≤ min y 0 := min_le_min_right _ h
    linarith

private theorem covered_natCast (rank : P ≃ Fin N) (S : Finset P) (a : ℕ) :
    covered rank S a = ∑ i ∈ S, if (rank i : ℕ) < a then 1 else 0 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · have h' : ((rank i : ℕ) : ℝ) + 1 ≤ a := by exact_mod_cast h
    rw [min_eq_right h', min_eq_right (by linarith)]
    ring
  · have h' : (a : ℝ) ≤ (rank i : ℕ) := by exact_mod_cast not_lt.mp h
    rw [min_eq_left h', min_eq_left (by linarith), sub_self]

/-- **The last two steps, for every joint law.** Let `rank` number the elements of `P` from `0` to
`N - 1`. Two runs each draw a token `pick u`, for a uniform `u` in `P`. After the token `pick u` the
first run succeeds with probability `(rank u + φ u) / N` and the second with probability
`(rank u + φ' u) / N`, where the marks `φ u` and `φ' u` are `0` or `1`. Then under every joint law
of the two runs the first fails and the second succeeds with probability at least the number of `u`
with `φ u = 0` and `φ' u = 1`, divided by `N ^ 2`. -/
theorem card_div_sq_le_lastTwo [DecidableEq V] [Fintype P] {K : TokenKernel V} {g : List V → ℝ}
    (unit : ∀ h, g h ∈ Icc (0 : ℝ) 1) (rank : P ≃ Fin N) {pick : P → V} {φ φ' : P → Bool}
    {J : JointPolicy V} {h h' : List V} (draw : K h = pushMass pick (uniformVec P))
    (draw' : K h' = pushMass pick (uniformVec P))
    (chance : ∀ u, value K g 1 (h ++ [pick u]) = (rank u + (φ u).toNat) / N)
    (chance' : ∀ u, value K g 1 (h' ++ [pick u]) = (rank u + (φ' u).toNat) / N)
    (first : IsCoupling (K h) (K h') (J h h'))
    (second : ∀ b b', IsCoupling (K (h ++ [b])) (K (h' ++ [b'])) (J (h ++ [b]) (h' ++ [b']))) :
    (#{u | φ u = false ∧ φ' u = true} : ℝ) / N ^ 2 ≤
      ∑ x, ∑ y, coupledTrace J h h' 2 x y * rescues g (h ++ List.ofFn x) (h' ++ List.ofFn y) := by
  classical
  let S : Finset P := {u | φ u = false ∧ φ' u = true}
  let Θ := covered rank S
  have card : (Fintype.card P : ℝ) = N := by rw [Fintype.card_congr rank, Fintype.card_fin]
  -- the last step, for every pair of tokens
  have last (b b' : V) : -((N : ℝ)⁻¹ * Θ (N * value K g 1 (h ++ [b]))) +
      (N : ℝ)⁻¹ * Θ (N * value K g 1 (h' ++ [b'])) ≤
        ∑ c, ∑ c', J (h ++ [b]) (h' ++ [b']) c c' *
          rescues g (h ++ [b] ++ [c]) (h' ++ [b'] ++ [c']) := by
    refine le_trans ?_ (sub_le_rescue (second b b') (fun c => unit (h ++ [b] ++ [c]))
      fun c => unit (h' ++ [b'] ++ [c]))
    have bound := covered_sub_le rank S (N * value K g 1 (h ++ [b])) (N * value K g 1 (h' ++ [b']))
    simp only [value_one_step, value_at_end] at bound ⊢
    rw [← mul_sub] at bound
    have scaled := mul_le_mul_of_nonneg_left bound (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N))
    refine le_trans (by rw [mul_sub]; exact (neg_add_eq_sub _ _).le) (scaled.trans ?_)
    rw [mul_max_of_nonneg _ _ (by positivity), mul_zero, ← mul_assoc]
    refine max_le (le_max_left _ _) ?_
    rcases Nat.eq_zero_or_pos N with zero | pos
    · simp [zero]
    · rw [inv_mul_cancel₀ (by positivity), one_mul]
      exact le_max_right _ _
  -- the marks of the drawn token
  have mark (u : P) : Θ ((rank u : ℕ) + (φ' u).toNat : ℕ) - Θ ((rank u : ℕ) + (φ u).toNat : ℕ) =
      if u ∈ S then 1 else 0 := by
    simp only [Θ, covered_natCast, ← Finset.sum_sub_distrib]
    rw [← Finset.sum_ite_eq' S u fun _ => (1 : ℝ)]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hφ, hφ'⟩ : φ i = false ∧ φ' i = true := by simpa [S] using hi
    by_cases eq : i = u
    · subst eq
      simp [hφ, hφ']
    · have ne : (rank i : ℕ) ≠ rank u := fun h => eq (rank.injective (Fin.ext h))
      have one (b : Bool) : (rank i : ℕ) < rank u + b.toNat ↔ (rank i : ℕ) < rank u := by
        have := b.toNat_le
        omega
      simp [one, eq]
  have key := first.potentials_le_reward _ last
  rw [draw, draw', pushMass_integral, pushMass_integral, ← Finset.sum_add_distrib] at key
  calc (#{u | φ u = false ∧ φ' u = true} : ℝ) / N ^ 2
      = ∑ u : P, (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * if u ∈ S then 1 else 0 := by
        rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, S]
        ring
    _ ≤ _ := le_of_eq (Finset.sum_congr rfl fun u _ => ?_)
    _ ≤ _ := key
    _ = _ := ?_
  · have pos : (N : ℝ) ≠ 0 := by
      have := (rank u).pos
      positivity
    rw [← mark u, chance, chance', mul_div_cancel₀ _ pos, mul_div_cancel₀ _ pos, uniformVec_apply,
      card]
    push_cast
    ring
  · rw [coupledTrace_mean_succ]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [coupledTrace_mean_succ]
    simp

variable {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
  {f : List V → U → V}

/-- **The last two steps, attained.** Let `rank` number the elements of `P` from `0` to `N - 1`, and
let `π z` be a uniform draw from `P`. Let both runs draw the token `pick (π z)`. After the token
`pick u` let the first run succeed when `rank (π z) < rank u + φ u` and the second when
`rank (π z) < rank u + φ' u`, on the same noise `z`. Then the first run fails and the second
succeeds with probability exactly the number of `u` with `φ u = 0` and `φ' u = 1`, divided by
`N ^ 2`. -/
theorem lastTwo_eq_card_div_sq [Fintype P] {g : List V → ℝ} (fibres : ∀ h, MeasurableFibres (f h))
    (rank : P ≃ Fin N) {pick : P → V} {φ φ' : P → Bool} {h h' : List V} {π : U → P}
    (fib : MeasurableFibres π) (law : IsCalibrated μ π (uniformVec P))
    (draw : ∀ z, f h z = pick (π z)) (draw' : ∀ z, f h' z = pick (π z))
    (last : ∀ u z, g (h ++ [pick u] ++ [f (h ++ [pick u]) z]) =
      if (rank (π z) : ℕ) < rank u + (φ u).toNat then 1 else 0)
    (last' : ∀ u z, g (h' ++ [pick u] ++ [f (h' ++ [pick u]) z]) =
      if (rank (π z) : ℕ) < rank u + (φ' u).toNat then 1 else 0) :
    pairMean μ f (rescues g) 2 h h' = (#{u | φ u = false ∧ φ' u = true} : ℝ) / N ^ 2 := by
  classical
  have card : (Fintype.card P : ℝ) = N := by rw [Fintype.card_congr rank, Fintype.card_fin]
  have both (u w : P) : (1 - if (rank w : ℕ) < rank u + (φ u).toNat then (1 : ℝ) else 0) *
      (if (rank w : ℕ) < rank u + (φ' u).toNat then 1 else 0) =
        if w = u then (if φ u = false ∧ φ' u = true then 1 else 0) else 0 := by
    by_cases eq : w = u
    · subst eq
      cases hφ : φ w <;> cases hφ' : φ' w <;> simp
    · have ne : (rank w : ℕ) ≠ rank u := fun h => eq (rank.injective (Fin.ext h))
      have one (b : Bool) : (rank w : ℕ) < rank u + b.toNat ↔ (rank w : ℕ) < rank u := by
        have := b.toNat_le
        omega
      simp only [one, eq, ite_false]
      split_ifs <;> simp
  have draw_mean (G : P → ℝ) : ∫ z, G (π z) ∂μ = (∑ u, G u) / N := by
    rw [integral_comp_eq_sum_fibres fib, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [law u, uniformVec_apply, card]
    ring
  have second (u : P) : ∫ w, (if π w = u then (if φ u = false ∧ φ' u = true then (1 : ℝ) else 0)
      else 0) ∂μ = (if φ u = false ∧ φ' u = true then 1 else 0) / N := by
    rw [draw_mean fun w => if w = u then (if φ u = false ∧ φ' u = true then (1 : ℝ) else 0) else 0,
      Finset.sum_ite_eq' Finset.univ u, ite_eq_left (Finset.mem_univ u)]
  rw [pairMean_succ fibres]
  simp_rw [draw, draw', pairMean_succ fibres, pairMean_zero, rescues, last, last', both, second]
  rw [draw_mean fun u => (if φ u = false ∧ φ' u = true then (1 : ℝ) else 0) / N,
    ← Finset.sum_div, div_div, ← sq, Finset.card_filter]
  push_cast
  rfl

end LastTwo

/-! ### The outcome that reads the last token -/

section LastIs

variable {V : Type u} [DecidableEq V]

/-- The outcome that is `1` if the last token is `a`, and `0` otherwise. -/
def lastIs (a : V) (h : List V) : ℝ :=
  if h.getLast? = some a then 1 else 0

/-- After one more token `b` the outcome is `1` if `b` is `a`, and `0` otherwise. -/
theorem lastIs_append (a : V) (h : List V) (b : V) :
    lastIs a (h ++ [b]) = if b = a then 1 else 0 := by
  simp [lastIs]

/-- The outcome lies in the interval `[0, 1]`. -/
theorem lastIs_mem_Icc (a : V) (h : List V) : lastIs a h ∈ Icc (0 : ℝ) 1 := by
  unfold lastIs
  split_ifs <;> simp

/-- With one token left, the expected outcome is the chance of drawing `a`. -/
theorem value_lastIs [Fintype V] (K : TokenKernel V) (a : V) (h : List V) :
    value K (lastIs a) 1 h = K h a := by
  simp [value_one_step, value_at_end, lastIs_append]

end LastIs

/-! ### Uniform noise -/

section Uniform

/-- With a uniform noise, a step that answers `e (π z)` has the law of `e x` for a draw `x` with
the law of the part `π z` of the noise. -/
theorem isCalibrated_part {V : Type u} [DecidableEq V] {N X : Type*} [Fintype N] [Nonempty N]
    [MeasurableSpace N] [MeasurableSingletonClass N] [Fintype X] [DecidableEq X] {π : N → X}
    {p : X → ℝ} (law : pushMass π (uniformVec N) = p) (e : X → V) :
    IsCalibrated (toMeasure (uniformVec N) isProbVec_uniformVec) (fun z => e (π z))
      (pushMass e p) := by
  intro a
  rw [toMeasure_real_setOf, ← law, pushMass_comp]
  rfl

/-- A step that always answers `a` has the law that is certain of `a`. -/
theorem isCalibrated_const {V N : Type*} [DecidableEq V] [MeasurableSpace N] (ν : Measure N)
    [IsProbabilityMeasure ν] (a : V) : IsCalibrated ν (fun _ => a) (Pi.single a 1) := by
  intro b
  by_cases hb : a = b
  · subst hb
    simp
  · simp [hb]

/-- Let `rank` number the elements of `P` from `0` to `N - 1`. A uniform draw from `P` has a number
below `a` with probability `a / N`. -/
theorem pushMass_rank_lt {P : Type*} [Fintype P] {N : ℕ} (rank : P ≃ Fin N) (pos : 0 < N) {a : ℕ}
    (le : a ≤ N) :
    pushMass (fun u => decide ((rank u : ℕ) < a)) (uniformVec P) = bernoulliVec (a / N) := by
  have card : Fintype.card P = N := by rw [Fintype.card_congr rank, Fintype.card_fin]
  have below : pushMass (fun u => decide ((rank u : ℕ) < a)) (uniformVec P) true = a / N := by
    rw [pushMass_uniformVec_apply, card, ← Finset.card_map rank.toEmbedding]
    congr 2
    have image : ({u | decide ((rank u : ℕ) < a) = true} : Finset P).map rank.toEmbedding =
        ({i | (i : ℕ) < a} : Finset (Fin N)) := by
      ext i
      simp
    rw [image, Fin.card_filter_val_lt, min_eq_right le]
  have total := pushMass_sum (fun u => decide ((rank u : ℕ) < a)) (uniformVec P)
  have _ : Nonempty P := ⟨rank.symm ⟨0, pos⟩⟩
  rw [Fintype.sum_bool, below, isProbVec_uniformVec.sum_eq_one] at total
  funext b
  cases b
  · rw [bernoulliVec_apply_false]
    linarith
  · exact below

end Uniform

end WhichStep.Replay
