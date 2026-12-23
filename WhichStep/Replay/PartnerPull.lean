module

public import WhichStep.Replay.PartnerRanksStatement

/-! # Pulling an adapted partner plan back to real paths

The rank maps need only admit measurable inverses almost surely. The inverse
property is transported through the terminal law of the rank partner plan.
-/

@[expose] public section

namespace WhichStep.Replay.ContinuousPartners

open MeasureTheory
open scoped unitInterval

variable {m : ℕ}

local notation "H" => (Fin m → ℝ)
local notation "R" => (Fin m → I)

/-- Decoding both coordinates of a partner plan between uniform ranks yields
a partner plan between the original laws whenever both coordinate changes
respect every prefix. -/
theorem pull_partner {μ ν : Measure H} {q : Measure (R × R)}
    {E F : H → R} {D G : R → H}
    (he : Measurable E) (hf : Measurable F) (hd : Measurable D) (hg : Measurable G)
    (e : μ.map E = volume) (f : ν.map F = volume)
    (ide : ∀ᵐ x ∂μ, D (E x) = x) (idf : ∀ᵐ y ∂ν, G (F y) = y)
    (pe : ∀ i ≤ m, ∀ x, rankPrefix i (E x) = rankPrefix i (E (realPrefix i x)))
    (pf : ∀ i ≤ m, ∀ y, rankPrefix i (F y) = rankPrefix i (F (realPrefix i y)))
    (pd : ∀ i ≤ m, ∀ u, realPrefix i (D u) = realPrefix i (D (rankPrefix i u)))
    (pg : ∀ i ≤ m, ∀ v, realPrefix i (G v) = realPrefix i (G (rankPrefix i v)))
    (plan : PartnerPlan m rankPrefix volume volume q) :
    PartnerPlan m realPrefix μ ν (q.map (Prod.map D G)) := by
  obtain ⟨T, S, ht, hs, hT, hq, hp⟩ := plan
  let A : ℕ → H → H := fun i x => realPrefix i (G (T i (rankPrefix i (E x))))
  let B : ℕ → H → H := fun i y => realPrefix i (D (S i (rankPrefix i (F y))))
  have a : A m = G ∘ T m ∘ E := by
    funext x
    have full : rankPrefix m (E x) = E x := by
      ext j
      simp [rankPrefix, j.isLt]
    change realPrefix m (G (T m (rankPrefix m (E x)))) = G (T m (E x))
    rw [full]
    ext j
    simp [realPrefix, j.isLt]
  have g : (volume : Measure R).map G = ν := by
    rw [← f, Measure.map_map hg hf]
    exact (Measure.map_congr (show G ∘ F =ᵐ[ν] id from idf)).trans Measure.map_id
  have fg : ∀ᵐ u ∂(volume : Measure R), F (G u) = u := by
    rw [← f, ae_map_iff hf.aemeasurable (p := fun u => F (G u) = u)
      (measurableSet_eq_fun (hf.comp hg) measurable_id)]
    filter_upwards [idf] with y hy using congrArg F hy
  have fg' : ∀ᵐ x ∂μ, F (G (T m (E x))) = T m (E x) := by
    have hh : ∀ᵐ u ∂(volume : Measure R), F (G (T m u)) = T m u :=
      ae_of_ae_map (ht m).aemeasurable (hT.symm ▸ fg)
    exact ae_of_ae_map he.aemeasurable (e.symm ▸ hh)
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (measurable_realPrefix i).comp
      (hg.comp ((ht i).comp ((measurable_rankPrefix i).comp he)))
  · intro i
    exact (measurable_realPrefix i).comp
      (hd.comp ((hs i).comp ((measurable_rankPrefix i).comp hf)))
  · rw [a, ← Measure.map_map hg ((ht m).comp he), ← Measure.map_map (ht m) he, e, hT, g]
  · have hm : Measurable (fun x => (x, T m x)) := measurable_id.prodMk (ht m)
    have hm' : Measurable (Prod.map D G) := hd.prodMap hg
    rw [hq, ← e, Measure.map_map hm he, Measure.map_map hm' (hm.comp he)]
    apply Measure.map_congr
    filter_upwards [ide] with x hx
    change (D (E x), G (T m (E x))) = (x, A m x)
    rw [a, hx]
    rfl
  · intro i hi
    have hstep : ∀ᵐ x ∂μ, T i (rankPrefix i (E x)) = rankPrefix i (T m (E x)) ∧
        S i (rankPrefix i (T m (E x))) = rankPrefix i (E x) :=
      ae_of_ae_map he.aemeasurable (e.symm ▸ hp i hi)
    filter_upwards [hstep, ide, fg'] with x h hx hu
    rw [a]
    constructor
    · change realPrefix i (G (T i (rankPrefix i (E (realPrefix i x))))) =
        realPrefix i (G (T m (E x)))
      rw [← pe i hi, h.1, ← pg i hi]
    · change realPrefix i (D (S i (rankPrefix i (F (realPrefix i (G (T m (E x)))))))) =
        realPrefix i x
      rw [← pf i hi, hu, h.2, ← pd i hi, hx]

end WhichStep.Replay.ContinuousPartners
