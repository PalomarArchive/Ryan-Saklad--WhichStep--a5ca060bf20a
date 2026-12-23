module

public import WhichStep.Replay.PartnerRanksStatement

/-! # Transporting bicausality to path ranks

Each new rank is uniform conditionally on the joint pair of rank prefixes. The map of a
prescribed row only needs to be uniform at almost every prefix of its own marginal.
-/

@[expose] public section

namespace WhichStep.Replay.ContinuousPartners

open MeasureTheory ProbabilityTheory
open scoped unitInterval

private theorem push_step {Ω X Y G : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace G]
    {ρ : Measure Ω} [IsFiniteMeasure ρ] {P : Ω → X} {V : Ω → Y} {F : X → G} {g : Y → I}
    {K : Kernel X Y} [IsMarkovKernel K] (hP : Measurable P) (hV : Measurable V)
    (hF : Measurable F) (hg : Measurable g)
    (law : ρ.map (fun z => (P z, V z)) = ρ.map P ⊗ₘ K)
    (cal : ∀ᵐ z ∂ρ, (K (P z)).map g = volume)
    {A : Ω → G} {B : Ω → I} (ha : ∀ z, A z = F (P z)) (hb : ∀ z, B z = g (V z)) :
    ρ.map (fun z => (A z, B z)) = (ρ.map A).prod volume := by
  have hm : Measurable (Prod.map F g) := by fun_prop
  have eq := congrArg (Measure.map (Prod.map F g)) law
  rw [Measure.map_map hm (hP.prodMk hV)] at eq
  rw [show A = F ∘ P from funext ha, show B = g ∘ V from funext hb]
  refine eq.trans ?_
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.prod_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left (κ := K) (hm hs)) hP,
    lintegral_map (measurable_measure_prodMk_left hs) (hF.comp hP)]
  refine lintegral_congr_ae ?_
  filter_upwards [cal] with z hz
  rw [← hz, Measure.map_apply hg (measurable_prodMk_left hs)]
  rfl

private theorem rank_at_next {m : ℕ} {E : (Fin m → ℝ) → Fin m → I}
    (pe : ∀ i ≤ m, ∀ x, rankPrefix i (E x) = rankPrefix i (E (realPrefix i x)))
    (i : Fin m) (x : Fin m → ℝ) : E x i = E (realPrefix (i + 1) x) i := by
  simpa only [rankPrefix, Nat.lt_succ_self, ↓reduceIte] using
    congrFun (pe (i + 1) (Nat.succ_le_of_lt i.isLt) x) i

/-- Pushing a bicausal plan through two adapted rank encodings gives a uniform next rank
on each side conditional on both rank prefixes. The two new ranks need not be independent
of one another. -/
theorem push_bicausal {m : ℕ} {μ ν : Measure (Fin m → ℝ)}
    {K L : ℕ → Kernel (Fin m → ℝ) (Fin m → ℝ)}
    (mk : ∀ i < m, IsMarkovKernel (K i)) (ml : ∀ i < m, IsMarkovKernel (L i))
    {ρ : ProbabilityMeasure ((Fin m → ℝ) × (Fin m → ℝ))}
    (plan : ρ ∈ bicausalPlans m realPrefix μ ν K L)
    {E F : (Fin m → ℝ) → Fin m → I} (he : Measurable E) (hf : Measurable F)
    (pe : ∀ i ≤ m, ∀ x, rankPrefix i (E x) = rankPrefix i (E (realPrefix i x)))
    (pf : ∀ i ≤ m, ∀ x, rankPrefix i (F x) = rankPrefix i (F (realPrefix i x)))
    (ce : ∀ i : Fin m, ∀ᵐ x ∂μ, (K i (realPrefix i x)).map (fun z => E z i) = volume)
    (cf : ∀ i : Fin m, ∀ᵐ x ∂ν, (L i (realPrefix i x)).map (fun z => F z i) = volume) :
    let q := (ρ : Measure _).map (Prod.map E F)
    ∀ i : Fin m, let P := Prod.map (rankPrefix i.val) (rankPrefix i.val)
      q.map (fun z => (P z, z.1 i)) = (q.map P).prod volume ∧
      q.map (fun z => (P z, z.2 i)) = (q.map P).prod volume := by
  intro q i P
  let T := Prod.map E F
  let U := Prod.map (realPrefix (m := m) i.val) (realPrefix (m := m) i.val)
  have ht : Measurable T := by unfold T; fun_prop
  have hu : Measurable U := by unfold U; fun_prop
  have hp : Measurable P := by unfold P; fun_prop
  have pushed (z) : (P ∘ T) z = (P ∘ T) (U z) :=
    Prod.ext (pe _ i.isLt.le z.1) (pf _ i.isLt.le z.2)
  have := mk i i.isLt
  have := ml i i.isLt
  have k := plan.2.2 i i.isLt
  dsimp only [q]
  rw [Measure.map_map (by fun_prop) ht, Measure.map_map hp ht,
    Measure.map_map (by fun_prop) ht]
  constructor
  · have c := ce i
    rw [← plan.1] at c
    refine push_step (Ω := (Fin m → ℝ) × (Fin m → ℝ)) (ρ := (ρ : Measure _))
      (K := (K i).prodMkRight _) (g := fun z => E z i)
      (V := fun z => realPrefix (i.val + 1) z.1)
      (A := P ∘ T) (B := fun z => E z.1 i) hu (by fun_prop) (hp.comp ht)
      ((measurable_pi_apply i).comp he)
      k.1 ?_ pushed ?_
    · simp only [Kernel.prodMkRight_apply, U]
      exact ae_of_ae_map measurable_fst.aemeasurable c
    · exact fun z => rank_at_next pe i z.1
  · have c := cf i
    rw [← plan.2.1] at c
    refine push_step (Ω := (Fin m → ℝ) × (Fin m → ℝ)) (ρ := (ρ : Measure _))
      (K := (L i).prodMkLeft _) (g := fun z => F z i)
      (V := fun z => realPrefix (i.val + 1) z.2)
      (A := P ∘ T) (B := fun z => F z.2 i) hu (by fun_prop) (hp.comp ht)
      ((measurable_pi_apply i).comp hf)
      k.2 ?_ pushed ?_
    · simp only [Kernel.prodMkLeft_apply, U]
      exact ae_of_ae_map measurable_snd.aemeasurable c
    · exact fun z => rank_at_next pf i z.2

end WhichStep.Replay.ContinuousPartners
