module

public import Mathlib.Data.Fin.Tuple.Sort
public import WhichStep.Joint.NessRate
public import WhichStep.Joint.NessScan

/-! # Probabilities of retaining a step during the NESS scan -/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Replay Basic.Sampling

variable {V Ω : Type} {T : ℕ} {s : Fin T → V} {D S R : Finset (Fin T)} {i : Fin T}
    {f : List V → Ω → V} {K : TokenKernel V}

/-- The set of random inputs reproducing the observed answer at step i. -/
def factualRow (s : Fin T → V) (f : List V → Ω → V) (i : Fin T) : Set Ω :=
  {z | f (before [] s i) z = s i}

/-- The fresh inputs which permit adding this step to the retained list. -/
def keepRow (s : Fin T → V) (D : Finset (Fin T)) (f : List V → Ω → V) (i : Fin T)
    (S : Finset (Fin T)) : Set Ω :=
  {z | CanKeep (fun h a => f h z = a) s D i S}

theorem keepRow_subset : keepRow s D f i S ⊆ factualRow s f i :=
  fun _ hz => hz.2 _ (.inl rfl)

theorem keepRow_mono (sub : S ⊆ R) : keepRow s D f i S ⊆ keepRow s D f i R :=
  fun _ hz => ⟨hz.1, fun h req => hz.2 h (Requested.anti sub req)⟩

theorem keepRow_response [Inhabited V] (w : Fin T → Ω) :
    CanKeep (fun h a => response f w h = a) s D i S ↔ w i ∈ keepRow s D f i S := by
  have eq (h) (want : Requested s (insert i S) i h) : response f w h = f h (w i) := by
    rcases want with rfl | ⟨_, x, _, rfl⟩ <;> exact response_at w _ _
  exact ⟨fun a => ⟨a.1, fun h r => (eq h r).symm.trans (a.2 h r)⟩,
    fun a => ⟨a.1, fun h r => (eq h r).trans (a.2 h r)⟩⟩

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem keepRow_measurable [Fintype V] (hf : IsSampler K T μ f) :
    MeasurableSet (keepRow s D f i S) := by
  by_cases skip : i ∈ D
  · have empty : keepRow s D f i S = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ h => h.1 skip
    rw [empty]
    exact MeasurableSet.empty
  let H := {h : List V // Requested s (insert i S) i h}
  have eq : keepRow s D f i S = ⋂ h : H, {z | f h.val z = s i} := by
    ext z
    rw [Set.mem_iInter]
    exact ⟨fun hz h => hz.2 h.val h.property, fun hz => ⟨skip, fun h r => hz ⟨h, r⟩⟩⟩
  rw [eq]
  exact MeasurableSet.iInter fun h => hf.fibres _ _

/-- The exact conditional probability of taking the retention branch. -/
noncomputable def keepRate (μ : Measure Ω) (s : Fin T → V) (D : Finset (Fin T))
    (f : List V → Ω → V) (i : Fin T) (S : Finset (Fin T)) : ℝ :=
  μ.real (keepRow s D f i S) / μ.real (factualRow s f i)

theorem keepRate_nonneg : 0 ≤ keepRate μ s D f i S :=
  div_nonneg measureReal_nonneg measureReal_nonneg

variable [IsProbabilityMeasure μ]

theorem keepRate_le_one : keepRate μ s D f i S ≤ 1 :=
  div_le_one_of_le₀ (measureReal_mono keepRow_subset) measureReal_nonneg

theorem keepRate_mono (sub : S ⊆ R) : keepRate μ s D f i S ≤ keepRate μ s D f i R :=
  div_le_div_of_nonneg_right (measureReal_mono (keepRow_mono sub)) measureReal_nonneg

variable {b : Finset (Fin T) → Fin T → ℝ}

omit [IsProbabilityMeasure μ] in
theorem factual_mass (hf : IsSampler K T μ f) :
    μ.real (factualRow s f i) = K (before [] s i) (s i) :=
  hf.law _ ((length_before_nil s i).trans_lt i.isLt) _

theorem keepRate_bound (hf : IsSampler K T μ f) (minima : ∀ A, RowMinima K s A (b A)) :
    keepRate μ s D f i S ≤ keepProb K s D b i S := by
  classical
  rw [keepRate, factual_mass hf, keepProb]
  split
  · rename_i skip
    have empty : keepRow s D f i S = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ h => h.1 skip
    simp [empty]
  obtain ⟨h, req, eq, _⟩ := minima (insert i S) i
  apply div_le_div_of_nonneg_right _ (by rw [← factual_mass hf]; exact measureReal_nonneg)
  rw [← eq, ← hf.law _ (req.length.trans_lt i.isLt)]
  exact measureReal_mono (fun _ hz => hz.2 _ req)

/-- The sampler prioritizing the recorded answer attains the largest
retention probability at every step and in every state. -/
theorem priority_rate [Fintype V] {f : List V → ℝ → V} (hK : IsRowStochastic K)
    (hf : IsSampler K T uniformRank f)
    (first : ∀ j : Fin T, ∀ h : List V, h.length = j.val →
      ∀ z ∈ Set.Ico (0 : ℝ) (K h (s j)), f h z = s j)
    (minima : ∀ A, RowMinima K s A (b A)) :
    keepRate uniformRank s D f = keepProb K s D b := by
  funext i S
  apply le_antisymm (keepRate_bound hf minima)
  by_cases skip : i ∈ D
  · rw [keepProb, ite_eq_left skip]
    exact keepRate_nonneg
  rw [keepProb, ite_eq_right skip, keepRate, factual_mass hf]
  apply div_le_div_of_nonneg_right _ ((hK _).1 _)
  obtain ⟨h, _, eq, least⟩ := minima (insert i S) i
  have sub : Set.Ico (0 : ℝ) (b (insert i S) i) ⊆ keepRow s D f i S := by
    intro z hz
    exact ⟨skip, fun k req => first i k req.length z ⟨hz.1, hz.2.trans_le (least k req)⟩⟩
  refine le_trans ?_ (measureReal_mono sub)
  rw [← eq, uniformRank_real_Ico le_rfl ((hK _).1 _) ((hK _).le_one _), sub_zero]

end WhichStep.Joint
