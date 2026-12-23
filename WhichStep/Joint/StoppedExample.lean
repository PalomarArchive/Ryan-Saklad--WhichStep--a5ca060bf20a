module

public import WhichStep.Joint.StoppedConditional

/-! # Certainty with no finite deadline

The record ends on a false first token. Changing it to true starts a sequence of
independent fair tosses. A response table contains a head along the all-tail path
exactly when the edited run eventually stops with a head.
-/

@[expose] public section

namespace WhichStep.Joint.Stopped

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace FirstHead

/-- The history of the next toss after the edit and exactly `k` tails. -/
def row (k : ℕ) := true :: List.replicate k false

/-- An independent fair answer at every history. -/
noncomputable def fair : Measure Bool := bernoulliMeasure false true ⟨1 / 2, by constructor <;>
  norm_num⟩

instance : IsProbabilityMeasure fair := by unfold fair; infer_instance

/-- The independent-row implementation is in particular independent across depths. -/
noncomputable def law : Measure (List Bool → Bool) :=
  Measure.infinitePi (fun _ : List Bool => fair)

instance : IsProbabilityMeasure law := by unfold law; infer_instance

/-- The record consists of a single false answer. -/
def record : Set (List Bool → Bool) := agrees {([], false)}

/-- One of the first `n` queries on the path succeeds. -/
def byToss (n : ℕ) : Set (List Bool → Bool) := ⋃ k < n, agrees {(row k, true)}

private theorem toss : fair.real {false} = 1 / 2 := by
  unfold fair
  rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _)
    (by simp) (by simp)]

private theorem all_false (n : ℕ) :
    law.real (record ∩ (byToss n)ᶜ) = (1 / 2 : ℝ) ^ (n + 1) := by
  let rows := (Finset.range n).image row
  have fresh : [] ∉ rows := by simp [rows, row]
  have count : rows.card = n := by
    have inj : Function.Injective row := fun a b eq => by
      simpa [row] using congrArg List.length eq
    rw [show rows = _ from rfl, Finset.card_image_of_injective _ inj, Finset.card_range]
  have eq : record ∩ (byToss n)ᶜ =
      Set.pi (↑(insert [] rows) : Set (List Bool)) (fun _ => ({false} : Set Bool)) := by
    ext u
    simp [record, byToss, agrees, rows, Set.mem_pi]
  rw [eq, measureReal_def, law, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  rw [Finset.prod_const, Finset.card_insert_of_notMem fresh, count, ENNReal.toReal_pow]
  exact congrArg (· ^ (n + 1)) toss

private theorem record_mass : law.real record = 1 / 2 := by
  simpa [byToss] using all_false 0

private theorem posterior : IsProbabilityMeasure (cond law record) := by
  apply cond_isProbabilityMeasure
  intro h
  have zero : law.real record = 0 := by simp [measureReal_def, h]
  rw [record_mass] at zero
  norm_num at zero

/-- Conditional success tends to certainty, but every fixed finite deadline misses
a positive probability of runs that succeed later. -/
theorem firstHead :
    law.real record = 1 / 2 ∧
    (∀ n, (cond law record).real (byToss n) = 1 - (1 / 2 : ℝ) ^ n ∧
      (cond law record).real (byToss n) < 1) ∧
    (cond law record).real (⋃ n, byToss n) = 1 := by
  have := posterior
  have value (n) : (cond law record).real (byToss n) = 1 - (1 / 2 : ℝ) ^ n := by
    have m : MeasurableSet (byToss n) :=
      MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurable_agrees _
    have eq := probReal_compl_eq_one_sub (μ := cond law record) m
    have product := congrArg ENNReal.toReal
      (cond_mul_eq_inter (show MeasurableSet record from measurable_agrees _) (byToss n)ᶜ law)
    rw [ENNReal.toReal_mul] at product
    change (cond law record).real (byToss n)ᶜ * law.real record =
      law.real (record ∩ (byToss n)ᶜ) at product
    rw [record_mass, all_false, pow_succ] at product
    linarith
  refine ⟨record_mass, fun n => ⟨value n, by rw [value]; exact sub_lt_self _ (by positivity)⟩,
    le_antisymm ?_ ?_⟩
  · exact (measureReal_mono (subset_univ _)).trans (probReal_univ.le)
  · have limit : Tendsto (fun n : ℕ => 1 - (1 / 2 : ℝ) ^ n) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    apply le_of_tendsto limit
    exact Eventually.of_forall fun n => (value n).ge.trans (measureReal_mono (subset_iUnion _ n))

end FirstHead

end WhichStep.Joint.Stopped
