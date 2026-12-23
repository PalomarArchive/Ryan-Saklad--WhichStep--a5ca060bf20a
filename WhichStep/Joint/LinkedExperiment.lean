module

public import WhichStep.Joint.LinkedExperimentStatement
public import WhichStep.Replay.ReplayKernel

/-! # Detecting dependence by cuts

Distinct addresses let us split any set of at least two readings into two smaller sets.
Factoring the joint probability once per split gives a bound on every rectangle, with an
error of at most one tolerance per split. With a repeated address a shared coin can yield
zero covariance on every cut. For distinct addresses and readings of the noises themselves,
exact agreement is equivalent to the full test by mixing stored trials.

The combinatorial count is the separating system bound of A. Rényi, “On random generating
elements of a finite Boolean algebra”, p. 76.
-/

@[expose] public section

namespace WhichStep.Joint.LinkedExperiment

open MeasureTheory ProbabilityTheory
open Replay (pi_real_rollouts)
open Basic.Sequence (before rollout rollout_eq_iff)
open Basic.Sampling (MeasurableFibres)
open Basic.Probability (measureReal_bernoulliMeasure_singleton bernoulliVec_half)

variable {T m : ℕ} {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U]
variable {c : Fin T → Fin m → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
variable {X : Fin T → Ω → U}

private theorem split_error {p a b x y δ e d : ℝ}
    (h : |p - a * b| ≤ δ) (ha : |a - x| ≤ e) (hb : |b - y| ≤ d)
    (b₀ : 0 ≤ b) (b₁ : b ≤ 1) (x₀ : 0 ≤ x) (x₁ : x ≤ 1) :
    |p - x * y| ≤ δ + e + d := by
  have left : |(a - x) * b| ≤ e := by
    rw [abs_mul, abs_of_nonneg b₀]
    exact (mul_le_of_le_one_right (abs_nonneg _) b₁).trans ha
  have right : |x * (b - y)| ≤ d := by
    rw [abs_mul, abs_of_nonneg x₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) x₁).trans hb
  rw [show p - x * y = p - a * b + (a - x) * b + x * (b - y) by ring]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h left)) right)

private theorem split (sep : Function.Injective c) {S : Finset (Fin T)} (h : 1 < S.card) :
    ∃ k, (∃ i ∈ S, c i k = true) ∧ (∃ j ∈ S, c j k ≠ true) := by
  obtain ⟨i, hi, j, hj, ne⟩ := Finset.one_lt_card.mp h
  obtain ⟨k, diff⟩ := Function.ne_iff.mp (sep.ne ne)
  by_cases t : c i k = true
  · exact ⟨k, ⟨i, hi, t⟩, j, hj, fun e => diff (t.trans e.symm)⟩
  · exact ⟨k, ⟨j, hj, by cases a : c i k <;> cases b : c j k <;> simp_all⟩, i, hi, t⟩

/-- For any given choice of step predicates on `S`, at most `S.card - 1` population
comparisons suffice to bound the error of that rectangle. The same list of comparisons
works for every choice of predicates and every law. -/
theorem report_plan (sep : Function.Injective c) (S : Finset (Fin T)) :
    ∃ D : Finset (Fin m × Finset (Fin T)), D.card ≤ S.card - 1 ∧
      (∀ z ∈ D, z.2 ⊆ S) ∧
      ∀ {Ω U : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Fin T → Ω → U) (A : Fin T → Set U) (δ : ℝ),
        (∀ z ∈ D, discrepancy c P X A z.1 z.2 ≤ δ) →
        |P.real (report X S A) - ∏ i ∈ S, P.real (X i ⁻¹' A i)| ≤
          ((S.card - 1 : ℕ) : ℝ) * δ := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : 1 < S.card
    · obtain ⟨k, ⟨i, hi, l⟩, ⟨j, hj, r⟩⟩ := split sep h
      let q := fun a => c a k = true
      let L := S.filter q
      let R := S.filter fun a => ¬q a
      have sl : L ⊂ S := Finset.filter_ssubset.mpr ⟨j, hj, r⟩
      have sr : R ⊂ S := Finset.filter_ssubset.mpr ⟨i, hi, not_not.mpr l⟩
      have eq : L.card + R.card = S.card := Finset.card_filter_add_card_filter_not _
      have size : S.card - 1 = 1 + (L.card - 1) + (R.card - 1) := by
        have := Finset.card_lt_card sl
        have := Finset.card_lt_card sr
        omega
      obtain ⟨D, d, hd, left⟩ := ih L sl
      obtain ⟨E, e, he, right⟩ := ih R sr
      refine ⟨insert (k, S) (D ∪ E), ?_, ?_, ?_⟩
      · have := Finset.card_union_le D E
        apply (Finset.card_insert_le _ _).trans
        omega
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Finset.Subset.refl _
        rcases Finset.mem_union.mp hz with hD | hE
        · exact (hd _ hD).trans sl.1
        · exact (he _ hE).trans sr.1
      intro Ω U _ P _ X A δ passes
      have hl := left P X A δ fun z hz => passes z
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ hz))
      have hr := right P X A δ fun z hz => passes z
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ hz))
      rw [← Finset.prod_filter_mul_prod_filter_not S q, size, Nat.cast_add, Nat.cast_add,
        Nat.cast_one, add_mul, add_mul, one_mul]
      exact split_error (passes (k, S) (Finset.mem_insert_self _ _)) hl hr
        measureReal_nonneg measureReal_le_one
        (Finset.prod_nonneg fun _ _ => measureReal_nonneg)
        (Finset.prod_le_one₀ (fun _ _ => measureReal_nonneg) fun _ _ => measureReal_le_one)
    · refine ⟨∅, by simp, by simp, ?_⟩
      intro Ω U _ P _ X A δ _
      rcases (show S.card = 0 ∨ S.card = 1 by omega) with hz | ho
      · rw [Finset.card_eq_zero.mp hz]
        simp [report]
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp ho
        simp [report]

/-- With distinct addresses and error at most `δ` in every comparison, any joint
rectangle probability differs from its independent value by at most `(size - 1) δ`.
The empty set of steps has zero error. -/
theorem report_error (sep : Function.Injective c) {δ : ℝ} (passes : Checks c P X δ)
    (S : Finset (Fin T)) (A : Fin T → Set U) (meas : ∀ i ∈ S, MeasurableSet (A i)) :
    |P.real (report X S A) - ∏ i ∈ S, P.real (X i ⁻¹' A i)| ≤
      ((S.card - 1 : ℕ) : ℝ) * δ := by
  obtain ⟨D, _, sub, bound⟩ := report_plan sep S
  exact bound P X A δ fun z hz => passes z.1 z.2 A fun i hi => meas i (sub z hz hi)

omit [IsProbabilityMeasure P] in
private theorem factor (ind : iIndepFun X P) (S : Finset (Fin T)) (A : Fin T → Set U)
    (meas : ∀ i ∈ S, MeasurableSet (A i)) :
    P.real (report X S A) = ∏ i ∈ S, P.real (X i ⁻¹' A i) := by
  simp only [report, measureReal_def, ind.measure_inter_preimage_eq_mul S meas,
    ENNReal.toReal_prod]

/-- With distinct addresses, exact checks characterize mutual independence. -/
theorem checks_iff (sep : Function.Injective c) : Checks c P X 0 ↔ iIndepFun X P := by
  constructor
  · intro h
    refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr ?_
    intro S A meas
    have eq := report_error sep h S A meas
    rw [mul_zero, abs_nonpos_iff, sub_eq_zero] at eq
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.prod_ne_top fun _ _ => measure_ne_top _ _)).mp
    rw [ENNReal.toReal_prod]
    exact eq
  · intro ind k S A meas
    rw [discrepancy, factor ind S A meas,
      factor ind _ A (fun a ha => meas a (Finset.mem_filter.mp ha).1),
      factor ind _ A (fun a ha => meas a (Finset.mem_filter.mp ha).1),
      Finset.prod_filter_mul_prod_filter_not, sub_self, abs_zero]

/-- Pick any countable list of proposed transcripts, for instance a recorded path and a
path after an edit, evaluated on the same noise tape. For this one joint event it suffices
to check at most `T - 1` population comparisons. Each step checks its proposed tokens
at the corresponding proposed histories. The reference law draws the steps independently
from their original marginals. -/
theorem rollout_plan (sep : Function.Injective c) {ι V : Type} [Countable ι]
    (f : ι → List V → U → V) (fibres : ∀ i h, MeasurableFibres (f i h))
    (h : ι → List V) (x : ι → Fin T → V) :
    ∃ D : Finset (Fin m × Finset (Fin T)), D.card ≤ T - 1 ∧
      ∀ (Q : Measure (Fin T → U)) [IsProbabilityMeasure Q] (δ : ℝ),
        (∀ z ∈ D, discrepancy c Q (fun r u => u r)
          (fun r => {a | ∀ i, f i (before (h i) (x i) r) a = x i r}) z.1 z.2 ≤ δ) →
        |Q.real {u | ∀ i, rollout (f i) (h i) T u = x i} -
          (Measure.pi fun r => Q.map fun u => u r).real
            {u | ∀ i, rollout (f i) (h i) T u = x i}| ≤ ((T - 1 : ℕ) : ℝ) * δ := by
  obtain ⟨D, size, _, bound⟩ := report_plan sep Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at size
  refine ⟨D, size, ?_⟩
  intro Q _ δ passes
  let A := fun r => {a | ∀ i, f i (before (h i) (x i) r) a = x i r}
  have hm (r) : MeasurableSet (A r) := by
    simp only [A, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => fibres i _ _
  have box : report (fun r u => u r) Finset.univ A =
      {u : Fin T → U | ∀ i, rollout (f i) (h i) T u = x i} := by
    ext u
    simp only [report, Set.mem_iInter, Finset.mem_univ, true_implies, Set.mem_preimage,
      A, Set.mem_ofPred_eq, rollout_eq_iff]
    exact forall_comm
  have eq := bound Q (fun r u => u r) A δ passes
  rw [box, Finset.card_univ, Fintype.card_fin] at eq
  rw [pi_real_rollouts]
  have marg (r : Fin T) :
      (Q.map fun u => u r).real (A r) = Q.real ((fun u => u r) ⁻¹' A r) :=
    map_measureReal_apply (measurable_pi_apply r) (hm r)
  change |Q.real _ - ∏ r, (Q.map fun u => u r).real (A r)| ≤ _
  simp only [marg]
  exact eq

omit [MeasurableSpace Ω] [MeasurableSpace U] in
private theorem report_filter (S : Finset (Fin T)) (A : Fin T → Set U)
    (q : Fin T → Prop) [DecidablePred q] :
    report X S A = report X (S.filter q) A ∩ report X (S.filter fun i => ¬q i) A := by
  ext w
  simp only [report, Set.mem_iInter, Set.mem_inter_iff, Finset.mem_filter]
  grind

/-- When a side sees only constant readings its report has no variation. -/
private theorem fixed_side (Y : Fin T → Bool → Bool) (B : Fin T → Set Bool)
    (S : Finset (Fin T)) (fixed : ∀ i ∈ S, ∀ b, Y i b = false) :
    report Y S B = Set.univ ∨ report Y S B = ∅ := by
  by_cases ok : ∀ i ∈ S, false ∈ B i
  · left
    ext b
    simp only [report, Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]
    exact fun i hi => (fixed i hi b).symm ▸ ok i hi
  · right
    ext b
    simp only [report, Set.mem_iInter, Set.mem_preimage, Set.notMem_empty, iff_false]
    exact fun passed => ok fun i hi => fixed i hi b ▸ passed i hi

/-- All steps with a specified address copy one bit. Each cut puts all these copies
on the same side, so every check passes under any law of the bit. -/
private theorem copies_pass (c : Fin T → Fin m → Bool) (i : Fin T)
    (Q : Measure Bool) [IsProbabilityMeasure Q] :
    Checks c Q (fun j b => if c j = c i then b else false) 0 := by
  let Y := fun j (b : Bool) => if c j = c i then b else false
  intro k S A _
  rw [discrepancy, report_filter S A (fun j => c j k = true)]
  by_cases h : c i k = true
  · have fixed (j) (hj : j ∈ S.filter fun j => c j k ≠ true) (b) : Y j b = false :=
      ite_eq_right fun e => (Finset.mem_filter.mp hj).2 ((congrFun e k).trans h)
    rcases fixed_side Y A _ fixed with eq | eq <;> rw [eq] <;>
      simp only [Set.inter_univ, Set.inter_empty, probReal_univ, measureReal_empty,
        mul_one, mul_zero, sub_self, abs_zero, le_refl]
  · have fixed (j) (hj : j ∈ S.filter fun j => c j k = true) (b) : Y j b = false :=
      ite_eq_right fun e => h ((congrFun e k).symm.trans (Finset.mem_filter.mp hj).2)
    rcases fixed_side Y A _ fixed with eq | eq <;> rw [eq] <;>
      simp only [Set.univ_inter, Set.empty_inter, probReal_univ, measureReal_empty,
        one_mul, zero_mul, sub_self, abs_zero, le_refl]

/-- Two distinct steps with the same address can share one fair bit with zero
covariance between the two reports on every cut. -/
theorem detects_iff (c : Fin T → Fin m → Bool) : Detects c ↔ Function.Injective c := by
  refine ⟨fun all i j same => ?_, fun sep _ _ _ _ _ _ _ _ => checks_iff sep⟩
  by_contra ne
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let Q := bernoulliMeasure true false half
  let Y := fun k (b : Bool) => if c k = c i then b else false
  have atom : Q.real {true} = 1 / 2 := by
    rw [show Q = bernoulliMeasure true false half from rfl,
      measureReal_bernoulliMeasure_singleton, show half.val = 1 / 2 from rfl,
      bernoulliVec_half]
    rfl
  have ind := (all Q Y (fun _ => measurable_of_finite _)).mp (copies_pass c i Q)
  have joint := (ind.indepFun ne).measure_inter_preimage_eq_mul {true} {true}
    (measurableSet_singleton _) (measurableSet_singleton _)
  have a : Y i ⁻¹' {true} = {true} := by ext b; simp [Y]
  have b : Y j ⁻¹' {true} = {true} := by ext b; simp [Y, same]
  rw [a, b, Set.inter_self] at joint
  have eq := congrArg ENNReal.toReal joint
  rw [ENNReal.toReal_mul, ← measureReal_def, atom] at eq
  norm_num at eq

theorem cut_budget : CutBudget := by
  refine ⟨fun c => detects_iff c, fun T m => ?_⟩
  simp only [detects_iff]
  have size : Fintype.card (Fin m → Bool) = 2 ^ m := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  constructor
  · rintro ⟨c, hc⟩
    simpa only [size, Fintype.card_fin] using Fintype.card_le_of_injective c hc
  · intro h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin T) ≤ Fintype.card (Fin m → Bool) by
        rwa [size, Fintype.card_fin])
    exact ⟨e, e.injective⟩

end WhichStep.Joint.LinkedExperiment
