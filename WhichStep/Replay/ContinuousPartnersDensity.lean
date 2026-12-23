module

public import WhichStep.Replay.ContinuousPartnersWeak
public import WhichStep.Replay.PartnerPull
public import WhichStep.Replay.PartnerPush

/-! # Weak density from exact finite rank tables

For each resolution a triangular map of uniform paths matches the law of both strings of
rank labels. Pulling these maps back yields partner plans on real paths. The argument uses
only a measurable inverse almost surely on each marginal.
-/

@[expose] public section

namespace WhichStep.Replay.ContinuousPartners

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

variable {m : ℕ}

local notation "R" => (Fin m → I)
local notation "H" => (Fin m → ℝ)

private theorem partner_marginals {q : Measure (R × R)}
    (plan : PartnerPlan m rankPrefix volume volume q) :
    q.map Prod.fst = volume ∧ q.map Prod.snd = volume := by
  obtain ⟨T, _, ht, _, law, rfl, _⟩ := plan
  rw [Measure.map_map measurable_fst (by fun_prop), Measure.map_map measurable_snd (by fun_prop)]
  exact ⟨Measure.map_id, law⟩

/-- Weak approximation by partner plans follows from exact approximation on every finite rank
grid. The original paths may have unbounded coordinates and irregular conditional laws. -/
theorem partner_mem_closure_of_cells {μ ν : Measure H}
    {ρ : ProbabilityMeasure (H × H)} (left : (ρ : Measure (H × H)).map Prod.fst = μ)
    (right : (ρ : Measure (H × H)).map Prod.snd = ν)
    {E F : H → R} {D G : R → H}
    (he : Measurable E) (hf : Measurable F) (hd : Measurable D) (hg : Measurable G)
    (e : μ.map E = volume) (f : ν.map F = volume)
    (ide : ∀ᵐ x ∂μ, D (E x) = x) (idf : ∀ᵐ y ∂ν, G (F y) = y)
    (pe : ∀ i ≤ m, ∀ x, rankPrefix i (E x) = rankPrefix i (E (realPrefix i x)))
    (pf : ∀ i ≤ m, ∀ y, rankPrefix i (F y) = rankPrefix i (F (realPrefix i y)))
    (pd : ∀ i ≤ m, ∀ u, realPrefix i (D u) = realPrefix i (D (rankPrefix i u)))
    (pg : ∀ i ≤ m, ∀ v, realPrefix i (G v) = realPrefix i (G (rankPrefix i v)))
    (cells : ∀ n : ℕ,
      let P := Prod.map (rankCells (m := m) (n + 1)) (rankCells (m := m) (n + 1))
      ∃ q, PartnerPlan m rankPrefix volume volume q ∧
        q.map P = ((ρ : Measure (H × H)).map (Prod.map E F)).map P) :
    ρ ∈ closure {γ : ProbabilityMeasure _ | PartnerPlan m realPrefix μ ν γ} := by
  let η := ρ.map (Prod.map E F)
  have recover : η.map (Prod.map D G) = ρ := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [η, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rw [← left] at ide
    rw [← right] at idf
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable ide,
      ae_of_ae_map measurable_snd.aemeasurable idf] with z hx hy
    exact Prod.ext hx hy
  choose a ha using cells
  have prob (n) : IsProbabilityMeasure (a n) := by
    obtain ⟨T, _, ht, _, _, eq, _⟩ := (ha n).1
    rw [eq]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let q : ℕ → ProbabilityMeasure (R × R) := fun n => ⟨a n, prob n⟩
  have converge : Filter.Tendsto q Filter.atTop (nhds η) :=
    tendsto_of_rankCells fun n => ProbabilityMeasure.toMeasure_injective (ha n).2
  let uniform : ProbabilityMeasure R := ⟨volume, inferInstance⟩
  have close := decoded_mem_closure converge uniform uniform
    (fun n => ProbabilityMeasure.toMeasure_injective (partner_marginals (ha n).1).1)
    (fun n => ProbabilityMeasure.toMeasure_injective (partner_marginals (ha n).1).2) hd hg
  rw [recover] at close
  refine closure_mono ?_ close
  rintro _ ⟨n, rfl⟩
  exact pull_partner he hf hd hg e f ide idf pe pf pd pg (ha n).1

/-- An exact rank-table matcher suffices for weak approximation on any pair of paths
with adapted uniform coordinates. -/
theorem partner_dense_of_rank_tables {μ ν : Measure H} {K L : ℕ → Kernel H H}
    (mk : ∀ i < m, IsMarkovKernel (K i)) (ml : ∀ i < m, IsMarkovKernel (L i))
    (rk : PathRanks μ K) (rl : PathRanks ν L)
    (tables : ∀ {N : ℕ} [NeZero N] (η : Measure (R × R)) [IsProbabilityMeasure η],
      (∀ i : Fin m,
        let P := Prod.map (rankPrefix (m := m) i.val) (rankPrefix (m := m) i.val)
        η.map (fun z => (P z, z.1 i)) = (η.map P).prod volume ∧
        η.map (fun z => (P z, z.2 i)) = (η.map P).prod volume) →
      ∃ q, PartnerPlan m rankPrefix volume volume q ∧
        q.map (Prod.map (rankCells N) (rankCells N)) =
          η.map (Prod.map (rankCells N) (rankCells N))) :
    bicausalPlans m realPrefix μ ν K L ⊆
      closure {γ : ProbabilityMeasure _ | PartnerPlan m realPrefix μ ν γ} := by
  intro ρ plan
  obtain ⟨E, D, he, hd, ide, e, pe, pd, ce⟩ := rk
  obtain ⟨F, G, hf, hg, idf, f, pf, pg, cf⟩ := rl
  apply partner_mem_closure_of_cells plan.1 plan.2.1 he hf hd hg e f ide idf pe pf pd pg
  intro n
  exact tables (N := n + 1) ((ρ : Measure (H × H)).map (Prod.map E F))
    (push_bicausal mk ml plan he hf pe pf ce cf)

end WhichStep.Replay.ContinuousPartners
