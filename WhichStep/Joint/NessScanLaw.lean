module

public import WhichStep.Joint.NessBoxes

/-! # Exact law of the NESS scan for an arbitrary compatible sampler -/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Replay

variable {V Ω : Type} {T : ℕ} {s : Fin T → V} {D S : Finset (Fin T)}
    {f : List V → Ω → V} {g : List V → Bool} {B : Fin T → Set Ω} {K : TokenKernel V}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype V] [Inhabited V]

/-- Each box of earlier choices contributes its mass times the value of
the remaining scan. Keeping the formula unnormalized includes choices of
mass zero without conditioning on empty branches. -/
theorem scanEvent_law (hf : IsSampler K T μ f) (hs : Observed K s)
    (todo : List (Fin T)) (order : todo.Nodup)
    (mb : ∀ j, MeasurableSet (B j)) (fact : ∀ j ∈ todo, B j = factualRow s f j) :
    MeasurableSet (scanEvent s f g D todo S B) ∧
    (tapeLaw μ T).real (scanEvent s f g D todo S B) =
      (tapeLaw μ T).real (Set.univ.pi B) * clearChance s g (keepRate μ s D f) todo S := by
  classical
  induction todo generalizing S B with
  | nil =>
    by_cases grade : FixesFailure s g S
    · have eq : scanEvent s f g D [] S B = Set.univ.pi B := by
        ext w
        simp [scanEvent, scan, grade]
      rw [eq, clearChance, ite_eq_left grade, mul_one]
      exact ⟨MeasurableSet.pi Set.countable_univ (fun j _ => mb j), rfl⟩
    · have eq : scanEvent s f g D [] S B = ∅ := by
        ext w
        simp [scanEvent, scan, grade]
      rw [eq, clearChance, ite_eq_right grade, mul_zero]
      exact ⟨MeasurableSet.empty, by simp⟩
  | cons i rest ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp order
    have current := fact i (List.mem_cons_self ..)
    have pos : 0 < μ.real (B i) := by
      rw [current, factual_mass hf]
      exact hs i
    have unchanged (A : Set Ω) (j) (hj : j ∈ rest) :
        Function.update B i A j = factualRow s f j := by
      have ne : j ≠ i := fun eq => absent (eq ▸ hj)
      rw [Function.update_of_ne ne]
      exact fact j (List.mem_cons_of_mem i hj)
    have sub : keepRow s D f i S ⊆ B i := current.symm ▸ keepRow_subset
    have m : MeasurableSet (keepRow s D f i S) := keepRow_measurable hf
    obtain ⟨mt, et⟩ := ih (S := insert i S) tail (measurable_update mb m) (unchanged _)
    obtain ⟨mf, ef⟩ := ih (S := S) tail (measurable_update mb ((mb i).diff m)) (unchanged _)
    rw [scanEvent_split current]
    refine ⟨mt.union mf, ?_⟩
    have miss : μ.real (B i \ keepRow s D f i S) / μ.real (B i) =
        1 - keepRate μ s D f i S := by
      rw [measureReal_sdiff sub m, sub_div, div_self pos.ne', keepRate, current]
    have hit : μ.real (keepRow s D f i S) / μ.real (B i) = keepRate μ s D f i S := by
      rw [current]
      rfl
    rw [measureReal_union (scanEvent_disjoint current) mf, et, ef,
      tape_update _ pos, tape_update (B i \ keepRow s D f i S) pos,
      hit, miss, clearChance, mul_add, mul_assoc, mul_assoc]

/-- After observing the run, a state S branches with probability given
by the mass of the required intersection divided by the factual mass. -/
theorem scan_probability (hf : IsSampler K T μ f) (hs : Observed K s) :
    onRun μ f s (fun u => FixesFailure s g (retained (fun h a => u h = a) s D)) =
    clearChance s g (keepRate μ s D f) (List.finRange T) ∅ := by
  classical
  let F := {w | rollout f [] T w = s}
  have obs : F = Set.univ.pi (factualRow s f) := by
    ext w
    simp only [F, factualRow, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
      rollout_eq_iff]
  have pos : 0 < (tapeLaw μ T).real F := by
    rw [show F = _ from obs, tape_box]
    exact Finset.prod_pos fun i _ => by rw [factual_mass hf]; exact hs i
  have exact_mass := (scanEvent_law (S := ∅) (D := D) (g := g) hf hs (List.finRange T)
    (List.sortedLT_finRange _).nodup (B := factualRow s f)
    (fun i => hf.fibres _ _) (fun _ _ => rfl)).2
  rw [← obs] at exact_mass
  rw [onRun, measureReal_cond_eq_div _ (measurableFibres_rollout f hf.fibres [] T s)]
  apply (div_eq_iff pos.ne').mpr
  rw [mul_comm]
  have eq : F ∩ {w | FixesFailure s g (retained (fun h a => response f w h = a) s D)} =
      scanEvent s f g D (List.finRange T) ∅ (factualRow s f) := by
    rw [obs]
    rfl
  exact (congrArg (tapeLaw μ T).real eq).trans exact_mass

end WhichStep.Joint
