module

public import WhichStep.Replay.PartnerRanksStatement

/-! # Conditionally uniform adapted coordinates have product law -/

@[expose] public section

namespace WhichStep.Replay.ContinuousPartners

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

variable {m : ℕ} (μ : Measure (Fin m → ℝ)) [IsProbabilityMeasure μ]
  (K : ℕ → Kernel (Fin m → ℝ) (Fin m → ℝ))

theorem realPrefix_nested {i j : ℕ} (le : i ≤ j) (x : Fin m → ℝ) :
    realPrefix i (realPrefix j x) = realPrefix i x := by
  funext k
  by_cases h : k.val < i
  · simp [realPrefix, h, h.trans_le le]
  · simp [realPrefix, h]

/-- The given next-prefix kernel preserves the past almost surely. -/
theorem prefix_retained (mk : ∀ i < m, IsMarkovKernel (K i))
    (rows : PrefixRows m realPrefix μ K) (i : Fin m) :
    ∀ᵐ h ∂μ.map (realPrefix i), ∀ᵐ z ∂K i h, realPrefix i z = h := by
  have := mk i i.isLt
  apply Measure.ae_ae_of_ae_compProd (p := fun p => realPrefix i p.2 = p.1)
  rw [← rows i i.isLt]
  refine (ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) measurable_fst)).mpr ?_
  exact Filter.Eventually.of_forall fun x => realPrefix_nested (Nat.le_succ _) x

/-- Uniformity of the next coordinate conditional on the past determines the
whole path law, provided each coordinate depends only on its prefix. -/
theorem rank_product_law (mk : ∀ i < m, IsMarkovKernel (K i))
    (rows : PrefixRows m realPrefix μ K) {E : (Fin m → ℝ) → Fin m → I}
    (me : Measurable E)
    (adapt : ∀ (i : Fin m) (n : ℕ), i.val < n → ∀ x, E (realPrefix n x) i = E x i)
    (law : ∀ i : Fin m, ∀ᵐ h ∂μ.map (realPrefix i),
      (K i h).map (fun z => E z i) = volume) :
    μ.map E = volume := by
  symm
  apply Measure.pi_eq
  intro s hs
  let good (a : Finset (Fin m)) := {x | ∀ i ∈ a, E x i ∈ s i}
  have mg (a : Finset (Fin m)) : MeasurableSet (good a) := by
    simp only [good, ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun _ => ((measurable_pi_apply i).comp me) (hs i)
  have coord (i : Fin m) : Measurable (fun z => E z i) := (measurable_pi_apply i).comp me
  have mass (a : Finset (Fin m)) : μ (good a) = ∏ i ∈ a, volume (s i) := by
    induction a using Finset.induction_on_max with
    | empty => simp [good]
    | insert i a lt ih =>
      have := mk i i.isLt
      have new : i ∉ a := fun h => lt_irrefl _ (lt _ h)
      have past (x : Fin m → ℝ) : realPrefix i x ∈ good a ↔ x ∈ good a := by
        constructor
        · intro h j hj
          rw [← adapt j i (lt j hj) x]
          exact h j hj
        · intro h j hj
          rw [adapt j i (lt j hj) x]
          exact h j hj
      let next := (fun z => E z i) ⁻¹' s i
      have mn : MeasurableSet next := coord i (hs i)
      have split : good (insert i a) =
          (fun x => (realPrefix i x, realPrefix (i.val + 1) x)) ⁻¹' (good a ×ˢ next) := by
        ext x
        simp only [mem_preimage, mem_prod, past x, next,
          adapt i _ (Nat.lt_succ_self _) x]
        simp [good, and_comm]
      rw [split, ← Measure.map_apply (by fun_prop) ((mg a).prod mn), rows i i.isLt,
        Measure.compProd_apply_prod (mg a) mn, Finset.prod_insert new]
      have const : (fun h => K i h next) =ᵐ[μ.map (realPrefix i)] fun _ => volume (s i) := by
        filter_upwards [law i] with h hh
        rw [← hh, Measure.map_apply (coord i) (hs i)]
      rw [lintegral_congr_ae (ae_restrict_of_ae const), setLIntegral_const,
        Measure.map_apply (measurable_realPrefix _) (mg a)]
      have pre : realPrefix i ⁻¹' good a = good a := Set.ext past
      rw [pre, ih]
  rw [Measure.map_apply me (MeasurableSet.pi Set.countable_univ fun i _ => hs i)]
  simpa [good, Set.pi] using mass Finset.univ

end WhichStep.Replay.ContinuousPartners
