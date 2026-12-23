module

public import WhichStep.Replay.AmplifiedCount
public import WhichStep.Replay.WeightedGapRounds

/-! # Amplification by sequential tests with a hidden role

Keep a history for each role of the run and one history for the replay. Evolve all
three using the same fresh noises. While both roles still fit the replay, every new
round forces a mismatch on at least a fixed fraction of tests. The continuation
cost is the sum of the two pair means, so any one mismatch suffices.
-/

@[expose] public section

namespace WhichStep.Replay.Amplify

open MeasureTheory
open Basic.Decision (integrable_comp_of_measurableFibres)
open Basic.Probability (pushMass uniformVec uniformVec_apply)
open Basic.Sequence (TokenKernel)

universe v

variable {n c d T m : ℕ} {E V : Type} [Fintype E] [Nonempty E]
  [Fintype V] [DecidableEq V] {K : TokenKernel V} {first second : E → Fin n}
  {tok : RoleToken n c E → V} {P Fit : ℕ → (Bool → List V) → List V → Prop}
  {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
  {f : List V → U → V} {q : List V → List V → ℝ} {β : ℝ}

/-- The two roles together pay at least the interpolated price. The vertices chosen
by the sampler may depend arbitrarily on the noise that draws the replay test. -/
theorem Round.progress {h : Bool → List V} {h' : List V} {r s : ℝ}
    (steps : Round K first second tok h h') (hf : IsSampler K T μ f)
    (len : ∀ b, (h b).length + 2 ≤ T) (len' : h'.length + 2 ≤ T)
    (hβ : 0 ≤ β) (hrs : s ≤ r)
    (bad : ∀ χ : Fin n → Fin c, β * Fintype.card E ≤ badEdges first second χ)
    (cost : ∀ (v : Bool → Fin n) (x : Bool → Fin c) (i : E × Bool)
        (y : AllowedColours c i.2),
      let C := ∑ b, pairMean μ f q m
        (h b ++ [tok (.vertex (v b))] ++ [tok (.colour (x b))])
        (h' ++ [tok (.test i)] ++ [tok (.colours y.1)])
      s ≤ C ∧ ((∀ b, v b = placeVertex first second i b ∧ x b = placeColour y.1 b) ∨ r ≤ C)) :
    s + β / 4 * (r - s) ≤ ∑ b, pairMean μ f q (m + 2) (h b) h' := by
  have nonempty : Nonempty (Fin n) := ⟨first (Classical.choice ‹Nonempty E›)⟩
  let C (t : V) (v : Bool → Fin n) :=
    ∑ b, pairMean μ f q (m + 1) (h b ++ [tok (.vertex (v b))]) (h' ++ [t])
  -- Select the cheapest vertex pair separately for each replay token.
  have least (t : V) : ∃ v, ∀ w, C t v ≤ C t w := by
    obtain ⟨v, _, hv⟩ := Finset.exists_min_image Finset.univ (C t) Finset.univ_nonempty
    exact ⟨v, fun w => hv w (Finset.mem_univ _)⟩
  choose best hb using least
  have outer : (∑ i : E × Bool, (1 / (Fintype.card (E × Bool) : ℝ)) *
      C (tok (.test i)) (best (tok (.test i)))) ≤
      ∑ b, pairMean μ f q (m + 2) (h b) h' := by
    have draw := integral_draw (hf.fibres h') (steps.test ▸ hf.law h' (by omega))
      fun t => C t (best t)
    simp only [uniformVec_apply] at draw
    simp only [← draw, pairMean_succ hf.fibres q (m + 1)]
    rw [← integral_finsetSum _ fun b _ => integrable_pairMean hf.fibres q (m + 1) (h b) h']
    refine integral_mono_ae (integrable_comp_of_measurableFibres (hf.fibres h')
      (fun t => C t (best t)))
      (integrable_finsetSum _ fun b _ => integrable_pairMean hf.fibres q (m + 1) (h b) h') ?_
    filter_upwards [ae_all_iff.mpr fun b =>
      ae_exists_draw (steps.vertex b ▸ hf.law (h b) (by have := len b; omega))] with z hz
    choose w hw using hz
    simpa only [C, hw] using hb (f h' z) (fun b => placeVertex first second (w b) b)
  let v (i : E × Bool) := best (tok (.test i))
  let a (i : E × Bool) (b : Bool) := h b ++ [tok (.vertex (v i b))]
  let a' (i : E × Bool) := h' ++ [tok (.test i)]
  let D (i : E × Bool) (z : U) := ∑ b, pairMean μ f q m
    (a i b ++ [f (a i b) z]) (a' i ++ [f (a' i) z])
  have int (i) : Integrable (D i) μ :=
    integrable_finsetSum _ fun b _ => integrable_pairMean hf.fibres q m (a i b) (a' i)
  have avg (i : E × Bool) : C (tok (.test i)) (best (tok (.test i))) = ∫ z, D i z ∂μ := by
    unfold D
    rw [integral_finsetSum _ fun b _ => integrable_pairMean hf.fibres q m (a i b) (a' i)]
    simp only [C, pairMean_succ hf.fibres]
    rfl
  have all (b : Bool) (u : Fin n) : (h b ++ [tok (.vertex u)]).length < T := by
    have := len b
    simp only [List.length_append, List.length_singleton]
    omega
  have all' (i : E × Bool) : (h' ++ [tok (.test i)]).length < T := by
    simp only [List.length_append, List.length_singleton]
    omega
  refine le_trans ?_ outer
  simp_rw [avg]
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun i _ => int i, ← integral_const_mul]
  have base : s + β / 4 * (r - s) = ∫ _ : U, s + β / 4 * (r - s) ∂μ := by
    rw [integral_const, probReal_univ, one_smul]
  rw [base]
  refine integral_mono_ae (integrable_const _)
    ((integrable_finsetSum _ fun i _ => int i).const_mul _) ?_
  filter_upwards [
    ae_all_iff.mpr fun b => ae_all_iff.mpr fun u =>
      ae_exists_draw (steps.colour b u ▸ hf.law _ (all b u)),
    ae_all_iff.mpr fun i => ae_exists_draw (steps.colours i ▸ hf.law _ (all' i))]
    with z hz hy
  choose x hx using hz
  choose y hy' using hy
  have pay (i : E × Bool) :
      s ≤ D i z ∧ ((∀ b, v i b = placeVertex first second i b ∧
        x b (v i b) = placeColour (y i).1 b) ∨ r ≤ D i z) := by
    simpa only [D, a, a', hx, hy'] using cost (v i) (fun b => x b (v i b)) i (y i)
  rw [Finset.mul_sum]
  refine Amplified.many hβ hrs bad x y (fun i => D i z) (fun i => (pay i).1) ?_
  intro b i ne
  rcases (pay i).2 with fits | high
  · exact (ne (by rw [← (fits b).1, (fits b).2])).elim
  exact high

/-- One choice of role and repeated fresh tests give a lower bound for every
history-dependent sampler. A final cost of one eighth suffices when the
claims fail to fit on at least one side. -/
theorem Tests.lower {a b : List V} (tests : Tests K first second tok d T P Fit)
    (hf : IsSampler K T μ f) (hβ : 0 < β) (leβ : β ≤ 1)
    (bad : ∀ χ : Fin n → Fin c, β * Fintype.card E ≤ badEdges first second χ)
    (place : K a = pushMass (fun s => tok (.bit s)) (uniformVec Bool))
    (still : K b = Pi.single (tok .blank) 1) (ha : a.length < T) (hb : b.length < T)
    (ini : P 0 (fun s => a ++ [tok (.bit s)]) (b ++ [tok .blank]))
    (nn : ∀ x y, 0 ≤ q x y)
    (tail : ∀ h h', P d h h' → ¬ Fit d h h' → 1/8 ≤ ∑ s, pairMean μ f q m (h s) h') :
    (1 - (1 - β / 4)^d) / 16 ≤ pairMean μ f q (m + 2 * d + 1) a b := by
  let C (k : ℕ) (h : Bool → List V) (h' : List V) :=
    ∑ s, pairMean μ f q (m + 2 * k) (h s) h'
  let rate (k : ℕ) := (1 - (1 - β / 4)^k) / 8
  have bound (k : ℕ) : rate k ≤ 1 / 8 := by
    have hpow := pow_nonneg (show 0 ≤ 1 - β / 4 by linarith) k
    unfold rate
    linarith
  have price (k j : ℕ) (hj : j + k = d) (h : Bool → List V) (h' : List V)
      (hp : P j h h') :
      rate k ≤ C k h h' ∧ (¬ Fit j h h' → 1 / 8 ≤ C k h h') := by
    induction k generalizing j h h' with
    | zero =>
      rw [Nat.add_zero] at hj
      subst j
      constructor
      · simp only [rate, pow_zero, sub_self, zero_div]
        exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => nn _ _
      · exact tail h h' hp
    | succ k ih =>
      have near : j < d := by omega
      have step := tests.steps j near h h' hp
      obtain ⟨len, len'⟩ := tests.len j near h h' hp
      have interpolate (s : ℝ) (hs : s ≤ 1/8) (ok : Fit j h h' → s ≤ rate k) :
          s + β / 4 * (1 / 8 - s) ≤ C (k + 1) h h' := by
        refine step.progress (q := q) (m := m + 2 * k) hf len len' hβ.le hs bad ?_
        intro v x i y
        obtain ⟨next, prev⟩ := tests.keep j near h h' hp v x i y
        obtain ⟨lo, hi⟩ := ih (j + 1) (by omega) _ _ next
        by_cases fit : Fit (j + 1) (fun t => h t ++ [tok (.vertex (v t))] ++ [tok (.colour (x t))])
            (h' ++ [tok (.test i)] ++ [tok (.colours y.1)])
        · exact ⟨(ok (prev fit).1).trans lo, Or.inl (prev fit).2⟩
        exact ⟨hs.trans (hi fit), Or.inr (hi fit)⟩
      constructor
      · have eq : rate (k+1) = rate k + β / 4 * (1 / 8 - rate k) := by
          unfold rate
          rw [pow_succ]
          ring
        rw [eq]
        exact interpolate _ (bound k) (fun _ => le_rfl)
      · intro fail
        simpa only [sub_self, mul_zero, add_zero] using
          interpolate (1/8) le_rfl (fun fit => (fail fit).elim)
  have sum := (price d 0 (Nat.zero_add _) _ _ ini).1
  have certain := ae_eq_of_single (hf.fibres b) (still ▸ hf.law b hb)
  have draw := integral_draw (hf.fibres a) (place ▸ hf.law a ha)
    fun t => pairMean μ f q (m + 2 * d) (a ++ [t]) (b ++ [tok .blank])
  simp only [uniformVec_apply, Fintype.card_bool, Nat.cast_ofNat, ← Finset.mul_sum] at draw
  rw [pairMean_succ hf.fibres]
  calc
    _ = 1 / 2 * rate d := by unfold rate; ring
    _ ≤ 1 / 2 * C d (fun s => a ++ [tok (.bit s)]) (b ++ [tok .blank]) :=
      mul_le_mul_of_nonneg_left sum (by norm_num)
    _ = _ := by
      unfold C
      rw [← draw]
      exact integral_congr_ae (certain.mono fun z hz => by simp only [hz])

end WhichStep.Replay.Amplify
