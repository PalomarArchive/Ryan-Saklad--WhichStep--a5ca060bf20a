module

public import WhichStep.Joint.NessLists
public import WhichStep.Joint.NessRateStatement

/-! # Upper bound on the posterior probability of an exact NESS list

Pick a least likely required row at each step. Every realization of the list
must reproduce the recorded answers on those rows. The event lies inside one
box in the space of independent random inputs.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability Structural
open Replay

variable {V : Type} {T : ℕ} {g : List V → Bool} {S : Finset (Fin T)}
    {K : TokenKernel V} {s : Fin T → V} {b : Fin T → ℝ}

theorem Requested.length {i : Fin T} {h : List V} (req : Requested s S i h) :
    h.length = i.val := by
  rcases req with rfl | ⟨_, x, _, rfl⟩ <;> exact length_before_nil _ _

theorem exists_row_minima [Fintype V] (K : TokenKernel V)
    (s : Fin T → V) (S : Finset (Fin T)) : ∃ b, RowMinima K s S b := by
  classical
  have least (i : Fin T) : ∃ h, Requested s S i h ∧
      ∀ k, Requested s S i k → K h (s i) ≤ K k (s i) := by
    let all := Finset.univ.image (fun x : Fin T → V => before [] x i)
    let A := all.filter (Requested s S i)
    have member (h) (req : Requested s S i h) : h ∈ A := by
      refine Finset.mem_filter.mpr ⟨?_, req⟩
      rcases req with rfl | ⟨_, x, _, rfl⟩
      · exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
    obtain ⟨h, hh, low⟩ := Finset.exists_min_image A (fun h => K h (s i))
      ⟨_, member _ (.inl rfl)⟩
    exact ⟨h, (Finset.mem_filter.mp hh).2, fun k req => low k (member k req)⟩
  choose h hh using least
  exact ⟨fun i => K (h i) (s i), fun i => ⟨h i, (hh i).1, rfl, (hh i).2⟩⟩

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : List V → Ω → V}

/-- Unconditional mass of a product of arbitrary per-step events. -/
theorem tape_box (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Fin T → Set Ω) :
    (tapeLaw μ T).real (Set.univ.pi B) = ∏ i, μ.real (B i) := by
  rw [measureReal_def, tapeLaw_pi, ENNReal.toReal_prod]
  rfl

theorem run_probability (hf : IsSampler K T μ f) (s : Fin T → V) :
    (tapeLaw μ T).real {w | rollout f [] T w = s} =
      ∏ i, K (before [] s i) (s i) := by
  let B := fun i => {z | f (before [] s i) z = s i}
  have box : {w | rollout f [] T w = s} = Set.univ.pi B := by
    ext w
    simp only [rollout_eq_iff, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, B]
  rw [box, tape_box]
  exact Finset.prod_congr rfl fun i _ =>
    hf.law _ ((length_before_nil s i).trans_lt i.isLt) (s i)

variable [Fintype V] [Inhabited V]

/-- One least likely row at each step suffices for the upper bound. -/
theorem ness_rate_le (hf : IsSampler K T μ f) (fail : g (List.ofFn s) = false)
    (minima : RowMinima K s S b)
    {ν : Type} {W : ν → Type}
    {N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)}
    (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g))
    (fin : ∀ u, FiniteReasons N u) :
    onRun μ f s (NessList N S) ≤ nessCeiling K s g S b := by
  classical
  let F := {w | rollout f [] T w = s}
  let law := ProbabilityTheory.cond (tapeLaw μ T) F
  let E := {w : Fin T → Ω | NessList N S (response f w)}
  have valid : ∀ᵐ w ∂law, Legal K s (response f w) := ae_legal hf
  have necessary : ∀ᵐ w ∂law, w ∈ E →
      Protects (fun h a => response f w h = a) s g S := by
    filter_upwards [valid] with w ok list
    exact (closed_iff_protects ok fail).mp (nessList_closed ref (fin _) list)
  change law.real E ≤ _
  unfold nessCeiling
  split
  · choose h req eq least using minima
    let B := fun i => {z | f (h i) z = s i}
    have cover : E ≤ᵐ[law] Set.univ.pi B := by
      filter_upwards [valid, necessary] with w ok need list
      intro i _
      change f (h i) (w i) = s i
      rcases req i with fact | ⟨hi, x, agree, hx⟩
      · rw [fact, ← response_at (f := f) w s i]
        exact ok.factual i
      · rw [hx, ← response_at (f := f) w x i]
        exact (need list x agree).2 i hi
    have mass : (tapeLaw μ T).real (Set.univ.pi B) = ∏ i, b i := by
      rw [tape_box]
      exact Finset.prod_congr rfl fun i _ =>
        (hf.law (h i) ((req i).length.trans_lt i.isLt) (s i)).trans (eq i)
    calc
      law.real E ≤ law.real (Set.univ.pi B) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae cover)
      _ = (tapeLaw μ T).real (F ∩ Set.univ.pi B) / (tapeLaw μ T).real F :=
        measureReal_cond_eq_div _ (measurableFibres_rollout f hf.fibres [] T s) _
      _ ≤ (∏ i, b i) / (∏ i, K (before [] s i) (s i)) := by
        rw [← mass, ← run_probability hf]
        exact div_le_div_of_nonneg_right (measureReal_mono Set.inter_subset_right) measureReal_nonneg
  · rename_i notfixed
    have zero : law E = 0 := by
      apply measure_mono_null _ (ae_iff.mp necessary)
      exact fun w hw step => notfixed fun x agree => (step hw x agree).1
    simp [measureReal_def, zero]

end WhichStep.Joint
