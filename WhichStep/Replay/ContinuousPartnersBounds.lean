module

public import WhichStep.Replay.ContinuousPartners

/-! # The path law of a shared sampler is bicausal

No atomlessness is needed. Each answer is calibrated at the history on its own side. Reading
the same fresh uniform for both sides keeps each row correct after conditioning on both histories.
-/

@[expose] public section

namespace WhichStep.Replay.ContinuousPartners

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

variable {H : Type*} [MeasurableSpace H] {m : ℕ}
  {o : H} {p : ℕ → H → H} {μ ν : Measure H}
  {K L : ℕ → Kernel H H} {A B : ℕ → H × I → H}

/-- Each step preserves total mass. -/
instance pairLaw_probability (o : H) (A B : ℕ → H × I → H) (i : ℕ) :
    IsProbabilityMeasure (pairLaw o A B i) := by
  induction i with
  | zero => rw [pairLaw]; infer_instance
  | succ _ ih => rw [pairLaw]; infer_instance

variable [StandardBorelSpace H] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem next_marginal (hp : ∀ i, Measurable (p i))
    (nest : ∀ i j, i ≤ j → ∀ x, p i (p j x) = p i x)
    (mk : ∀ i < m, IsMarkovKernel (K i))
    (k : PrefixRows m p μ K) (ha : CalibratedRows m K A)
    {i : ℕ} (hi : i < m) {q : Measure (H × H)}
    {f : H × H → H} (hf : Measurable f) (marg : q.map f = μ.map (p i)) :
    (q.prod volume).map (fun z => A i (f z.1, z.2)) = μ.map (p (i + 1)) ∧
    ∀ᵐ z ∂q.prod (volume : Measure I), p i (A i (f z.1, z.2)) = f z.1 := by
  have := mk i hi
  obtain ⟨ma, la⟩ := ha i hi
  have step := (joint_row (μ.map (p i)) ma (K i) la).trans (k i hi).symm
  rw [← marg, push_seed q hf (by fun_prop)] at step
  constructor
  · have h := congrArg (Measure.map Prod.snd) step
    rw [Measure.map_map measurable_snd (by fun_prop),
      Measure.map_map measurable_snd (by fun_prop)] at h
    exact h
  · apply ae_of_ae_map (p := fun z : H × H => p i z.2 = z.1)
      (show Measurable (fun z : (H × H) × I => (f z.1, A i (f z.1, z.2))) by
        fun_prop).aemeasurable
    rw [step, ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) measurable_fst)]
    exact Filter.Eventually.of_forall (nest i (i + 1) (Nat.le_succ _))

/-- The full paired path has the prescribed marginals and both next-prefix laws remain
correct conditional on both pasts. -/
theorem pairLaw_bicausal (hp : ∀ i, Measurable (p i))
    (start : ∀ x, p 0 x = o) (finish : ∀ x, p m x = x)
    (nest : ∀ i j, i ≤ j → ∀ x, p i (p j x) = p i x)
    (mk : ∀ i < m, IsMarkovKernel (K i)) (ml : ∀ i < m, IsMarkovKernel (L i))
    (k : PrefixRows m p μ K) (l : PrefixRows m p ν L)
    (ha : CalibratedRows m K A) (hb : CalibratedRows m L B) :
    (⟨pairLaw o A B m, inferInstance⟩ : ProbabilityMeasure (H × H)) ∈
      bicausalPlans m p μ ν K L := by
  let q := pairLaw o A B
  let P i := Prod.map (p i) (p i)
  have mp (i) : Measurable (P i) := by unfold P; fun_prop
  let F := fun i (z : (H × H) × I) => (A i (z.1.1, z.2), B i (z.1.2, z.2))
  have mf (i) (hi : i < m) : Measurable (F i) := by
    have ma := (ha i hi).1
    have mb := (hb i hi).1
    unfold F
    fun_prop
  have step (i) : q (i + 1) = ((q i).prod volume).map (F i) := by
    unfold q
    rw [pairLaw]
  have marg (i) (hi : i ≤ m) :
      (q i).map Prod.fst = μ.map (p i) ∧ (q i).map Prod.snd = ν.map (p i) := by
    induction i with
    | zero =>
      have e : p 0 = fun _ => o := funext start
      simp [q, pairLaw, e, Measure.map_const]
    | succ i ih =>
      obtain ⟨left, right⟩ := ih (Nat.le_of_succ_le hi)
      rw [step, Measure.map_map measurable_fst (mf i hi), Measure.map_map measurable_snd (mf i hi)]
      exact ⟨(next_marginal hp nest mk k ha hi measurable_fst left).1,
        (next_marginal hp nest ml l hb hi measurable_snd right).1⟩
  have keep (i) (hi : i < m) :
      ∀ᵐ z ∂(q i).prod (volume : Measure I), P i (F i z) = z.1 := by
    obtain ⟨left, right⟩ := marg i hi.le
    filter_upwards [(next_marginal hp nest mk k ha hi measurable_fst left).2,
      (next_marginal hp nest ml l hb hi measurable_snd right).2] with z hz hz'
    exact Prod.ext hz hz'
  have full : p m = id := funext finish
  have proj (i) (hi : i ≤ m) : (q m).map (P i) = q i := by
    induction hi using Nat.decreasingInduction with
    | self =>
      have e : P m = id := by funext z; exact Prod.ext (finish _) (finish _)
      rw [e, Measure.map_id]
    | of_succ j hj ih =>
      have e : P j ∘ P (j + 1) = P j := by
        funext z
        exact Prod.ext (nest j (j + 1) (Nat.le_succ _) z.1)
          (nest j (j + 1) (Nat.le_succ _) z.2)
      rw [← e, ← Measure.map_map (mp j) (mp _), ih, step, Measure.map_map (mp j) (mf j hj)]
      exact (Measure.map_congr (keep j hj)).trans (by simp)
  have ends := marg m le_rfl
  rw [full, Measure.map_id, Measure.map_id] at ends
  refine ⟨ends.1, ends.2, fun i hi => ?_⟩
  have law (f : H × H → H) (hf : Measurable f) :
      (q m).map (fun z => (P i z, f (P (i + 1) z))) =
        ((q i).prod volume).map (fun z => (z.1, f (F i z))) := by
    let J := fun z => (P i z, f z)
    have e : (fun z => (P i z, f (P (i + 1) z))) = J ∘ P (i + 1) := by
      funext z
      exact Prod.ext (Prod.ext (nest i (i + 1) (Nat.le_succ _) z.1).symm
        (nest i (i + 1) (Nat.le_succ _) z.2).symm) rfl
    have mj : Measurable J := (mp i).prodMk hf
    rw [e, ← Measure.map_map mj (mp _), proj _ hi, step, Measure.map_map mj (mf i hi)]
    apply Measure.map_congr
    filter_upwards [keep i hi] with z hz using Prod.ext hz rfl
  change (q m).map (fun z => (P i z, (P (i + 1) z).1)) =
      (q m).map (P i) ⊗ₘ (K i).prodMkRight H ∧
    (q m).map (fun z => (P i z, (P (i + 1) z).2)) =
      (q m).map (P i) ⊗ₘ (L i).prodMkLeft H
  rw [law _ measurable_fst, law _ measurable_snd, proj _ hi.le]
  have := mk i hi
  have := ml i hi
  exact ⟨joint_row (q i) (measurable_fst.comp (mf i hi)) _ (fun z => (ha i hi).2 z.1),
    joint_row (q i) (measurable_snd.comp (mf i hi)) _ (fun z => (hb i hi).2 z.2)⟩

end WhichStep.Replay.ContinuousPartners
