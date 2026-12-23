module

public import WhichStep.Replay.PartnerCDF
public import WhichStep.Replay.PartnerRanksLaw

/-! # Conditional ranks and sequential inversion of a path

Use the CDF of the next real coordinate given the padded past. The inverse
computes successive quantiles using the coordinates already decoded. Atomless
conditionals are required only at prefixes visited with probability one.
-/

@[expose] public section

namespace WhichStep.Replay.ContinuousPartners

open MeasureTheory ProbabilityTheory PartnerCDF
open scoped unitInterval

variable {m : ℕ}

private noncomputable def decode (k : Fin m → Kernel (Fin m → ℝ) ℝ) :
    ℕ → (Fin m → I) → Fin m → ℝ
  | 0 => fun _ _ => 0
  | n + 1 => fun u i => if i.val = n then quantile (k i (decode k n u)) (u i)
      else decode k n u i

private theorem measurable_decode (k : Fin m → Kernel (Fin m → ℝ) ℝ)
    (mk : ∀ i, IsMarkovKernel (k i)) (n : ℕ) : Measurable (decode k n) := by
  induction n with
  | zero => simp only [decode]; exact measurable_const
  | succ n ih =>
    apply Measurable.of_eval
    intro i
    have := mk i
    by_cases h : i.val = n
    · simp only [decode, h, ↓reduceIte]
      exact (measurable_quantile_kernel (k i)).comp (ih.prodMk (measurable_pi_apply i))
    · simp only [decode, h, ↓reduceIte]
      exact (measurable_pi_apply i).comp ih

private theorem decode_adapted (k : Fin m → Kernel (Fin m → ℝ) ℝ) (n : ℕ)
    (u : Fin m → I) : realPrefix n (decode k m u) =
      realPrefix n (decode k m (rankPrefix n u)) := by
  have same (l : ℕ) (i : Fin m) (hi : i.val < n) :
      decode k l u i = decode k l (rankPrefix n u) i := by
    induction l generalizing i with
    | zero => rfl
    | succ l ih =>
      by_cases h : i.val = l
      · have all : decode k l u = decode k l (rankPrefix n u) := by
          funext j
          by_cases hj : j.val < n
          · exact ih j hj
          · have free (t : ℕ) (ht : t ≤ j.val) (v : Fin m → I) : decode k t v j = 0 := by
              induction t with
              | zero => rfl
              | succ t ih =>
                simp only [decode, ite_eq_right (show j.val ≠ t by omega), ih (by omega)]
            rw [free l (by omega), free l (by omega)]
        simp only [decode, ite_eq_left h, all]
        rw [show rankPrefix n u i = u i from ite_eq_left hi]
      · simp only [decode, ite_eq_right h, ih i hi]
  funext i
  by_cases hi : i.val < n
  · exact (ite_eq_left hi).trans ((same _ i hi).trans (ite_eq_left hi).symm)
  · simp [realPrefix, hi]

private theorem decode_inverse (k : Fin m → Kernel (Fin m → ℝ) ℝ)
    (x : Fin m → ℝ) (u : Fin m → I)
    (inv : ∀ i : Fin m, quantile (k i (realPrefix i x)) (u i) = x i) :
    decode k m u = x := by
  have step (n : ℕ) : decode k n u = realPrefix n x := by
    induction n with
    | zero => funext i; simp [decode, realPrefix]
    | succ n ih =>
      funext i
      by_cases h : i.val = n
      · subst n
        simp only [decode, ↓reduceIte, ih, inv]
        simp [realPrefix]
      · simp only [decode, ite_eq_right h, ih]
        simp [realPrefix, show i.val < n + 1 ↔ i.val < n by omega]
  rw [step]
  funext i
  exact ite_eq_left i.isLt

private theorem pathRanks_of_kernel (μ : Measure (Fin m → ℝ)) [IsProbabilityMeasure μ]
    (K : ℕ → Kernel (Fin m → ℝ) (Fin m → ℝ)) (mk : ∀ i < m, IsMarkovKernel (K i))
    (rows : PrefixRows m realPrefix μ K)
    (k : Fin m → Kernel (Fin m → ℝ) ℝ) (km : ∀ i, IsMarkovKernel (k i))
    (obs : ∀ (i : Fin m) h, (K i h).map (fun x => x i) = k i h)
    (ka : ∀ i : Fin m, ∀ᵐ h ∂μ.map (realPrefix i), NullSingletonClass (k i h)) :
    PathRanks μ K := by
  let E (x : Fin m → ℝ) (i : Fin m) := rank (k i (realPrefix i x)) (x i)
  have me : Measurable E := by
    apply Measurable.of_eval
    intro i
    have := km i
    have input : Measurable (fun x : Fin m → ℝ => (realPrefix i x, x i)) := by fun_prop
    have out := (measurable_rank_kernel (k i)).comp input
    simpa only [Function.comp_def, E] using out
  have adapt (i : Fin m) (n : ℕ) (le : i.val < n) (x : Fin m → ℝ) :
      E (realPrefix n x) i = E x i := by
    unfold E
    rw [realPrefix_nested le.le]
    simp [realPrefix, le]
  have law (i : Fin m) : ∀ᵐ h ∂μ.map (realPrefix i),
      (K i h).map (fun z => E z i) = volume := by
    have := km i
    filter_upwards [ka i, prefix_retained μ K mk rows i] with h ha hp
    calc
      _ = (K i h).map (rank (k i h) ∘ (fun x => x i)) := by
        apply Measure.map_congr
        filter_upwards [hp] with z hz
        simp only [E, hz, Function.comp_apply]
      _ = (k i h).map (rank (k i h)) := by
        rw [← Measure.map_map (measurable_rank _) (measurable_pi_apply i)]
        rw [obs i h]
      _ = volume := map_rank _
  have coord (i : Fin m) : ∀ᵐ x ∂μ,
      quantile (k i (realPrefix i x)) (E x i) = x i := by
    have := km i
    let f (p : (Fin m → ℝ) × (Fin m → ℝ)) := rank (k i p.1) (p.2 i)
    have input : Measurable (fun p : (Fin m → ℝ) × (Fin m → ℝ) => (p.1, p.2 i)) :=
      by fun_prop
    have mf : Measurable f := by
      simpa only [Function.comp_def, f] using (measurable_rank_kernel (k i)).comp input
    have prod : ∀ᵐ p ∂(μ.map (realPrefix i) ⊗ₘ K i),
        quantile (k i p.1) (f p) = p.2 i := by
      apply Measure.ae_compProd_of_ae_ae
      · have quant := (measurable_quantile_kernel (k i)).comp (measurable_fst.prodMk mf)
        simp only [Function.comp_def] at quant
        exact measurableSet_eq_fun quant (by fun_prop)
      filter_upwards [ka i] with h ha
      have inv := quantile_rank_ae (k i h)
      apply ae_of_ae_map (measurable_pi_apply (X := fun _ : Fin m => ℝ) i).aemeasurable
        (p := fun y => quantile (k i h) (rank (k i h) y) = y)
      rwa [obs i h]
    rw [← rows i i.isLt] at prod
    have inv := ae_of_ae_map (by fun_prop) prod
    simpa only [f, E, show ∀ x : Fin m → ℝ, realPrefix (i.val + 1) x i = x i from
      fun x => ite_eq_left (Nat.lt_succ_self _)] using inv
  refine ⟨E, decode k m, me, measurable_decode k km m, ?_,
    rank_product_law μ K mk rows me adapt law, ?_, fun n _ => decode_adapted k n, ?_⟩
  · filter_upwards [ae_all_iff.mpr coord] with x hx using decode_inverse k x (E x) hx
  · intro n _ x
    funext i
    by_cases hi : i.val < n
    · simp [rankPrefix, hi, adapt i n hi]
    · simp [rankPrefix, hi]
  · intro i
    exact ae_of_ae_map (measurable_realPrefix i).aemeasurable (law i)

/-- Almost surely atomless next coordinates admit measurable triangular rank and
quantile maps. The rank path has product uniform law and the path is recovered
almost surely. The prefix dependence of both maps is pointwise. -/
theorem pathRanks (μ : Measure (Fin m → ℝ)) [IsProbabilityMeasure μ]
    (K : ℕ → Kernel (Fin m → ℝ) (Fin m → ℝ)) (mk : ∀ i < m, IsMarkovKernel (K i))
    (rows : PrefixRows m realPrefix μ K)
    (atomless : ∀ i : Fin m, ∀ᵐ h ∂μ.map (realPrefix i),
      NullSingletonClass ((K i h).map (fun x => x i))) :
    PathRanks μ K := by
  let k (i : Fin m) := (K i).map (fun x => x i)
  have km (i : Fin m) : IsMarkovKernel (k i) := by
    have := mk i i.isLt
    exact Kernel.IsMarkovKernel.map (K i) (measurable_pi_apply i)
  have ka (i : Fin m) : ∀ᵐ h ∂μ.map (realPrefix i), NullSingletonClass (k i h) := by
    simpa only [k, Kernel.map_apply _ (measurable_pi_apply i)] using atomless i
  exact pathRanks_of_kernel μ K mk rows k km
    (fun i h => (Kernel.map_apply (K i) (measurable_pi_apply i) h).symm) ka

end WhichStep.Replay.ContinuousPartners
