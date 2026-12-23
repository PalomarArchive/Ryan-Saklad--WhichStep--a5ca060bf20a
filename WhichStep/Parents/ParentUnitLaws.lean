module

public import WhichStep.Parents.ParentEveryLawStatement
public import WhichStep.Parents.ParentExploreRun
public import WhichStep.Parents.ParentStageTimeouts

/-! # Any law of the units

`ParentSignal` and `treeError` speak about finite populations. The searches work for every law of
the units, on every probability space. The answers need no structure. It is enough that for each
pair of settings the event of equal answers is measurable (`ParentLaw`).

* `ParentLaw.ae_dependsOn`: outside one null set all answers depend only on the functional parents.
* `ComparesOnly`: a search that uses an answer only by comparing it with other answers of the same
  unit. The basic search, its version with timeouts and the search with exploration are of this
  kind (`compares_attempt`, `compares_timeouts`, `compares_exploreStage`).
* `ParentLaw.exists_finite`: two units look the same to such a search if equal answers occur at the
  same pairs of settings. There are finitely many such patterns. So the error under any law is the
  error in a finite population with the same functional parents.
* `failure_attempt_le`, `failure_timeouts_le`, `failure_exploreStage_le`: the error bounds of the
  three searches for every law. The numbers of reads are bounded on every transcript and do not
  depend on the law.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset MeasureTheory Basic.Probability Basic.Sequence

universe u v w

/-! ### Searches that only compare answers -/

section Compare

variable {I : Type u} {Y : Type v} {f g : (I → Bool) → Y}

/-- Two tables have the same pattern if equal answers occur at the same pairs of settings. The
answers themselves can be different, even of different types. -/
def SamePattern {Z : Type*} (f : (I → Bool) → Y) (g : (I → Bool) → Z) : Prop :=
  ∀ x x', f x = f x' ↔ g x = g x'

theorem SamePattern.dependsOn {Z : Type*} {g : (I → Bool) → Z} (h : SamePattern f g) (A : Set I) :
    DependsOn f A ↔ DependsOn g A :=
  ⟨fun dep _ _ eq => (h _ _).mp (dep eq), fun dep _ _ eq => (h _ _).mpr (dep eq)⟩

theorem SamePattern.pivotal {Z : Type*} {g : (I → Bool) → Z} (h : SamePattern f g) (i : I) :
    Pivotal f i ↔ Pivotal g i :=
  not_congr (h.dependsOn _)

/-- The tree uses an answer only by comparing it with other answers of the same unit. So it returns
the same result if every unit is replaced by one with the same pattern. -/
def ComparesOnly {J O : Type*} (t : QueryTree (UnitQuery J I) Y O) : Prop :=
  ∀ f g : UnitQuery J I → Y, (∀ j, SamePattern (fun x => f (j, x)) fun x => g (j, x)) →
    t.run f = t.run g

/-- All trees of the stage only compare answers. -/
def Stage.Compares (A : Stage I Y) : Prop := ∀ k R, ComparesOnly (A.tree k R)

namespace Stage

theorem compares_skip : (skip : Stage I Y).Compares := fun _ _ _ _ _ => rfl

theorem Compares.comp {A B : Stage I Y} (hA : A.Compares) (hB : B.Compares) :
    (A.comp B).Compares := by
  intro kl R (f : UnitQuery (A.J ⊕ B.J) I → Y) (g : UnitQuery (A.J ⊕ B.J) I → Y) same
  obtain ⟨k, l⟩ : A.K × B.K := kl
  change QueryTree.run f ((A.comp B).tree (k, l) R) = QueryTree.run g ((A.comp B).tree (k, l) R)
  have first := hA k R (fun q => f (Sum.inl q.1, q.2)) (fun q => g (Sum.inl q.1, q.2))
    fun j => same (Sum.inl j)
  rw [run_comp, run_comp, first]
  exact hB l _ (fun q => f (Sum.inr q.1, q.2)) (fun q => g (Sum.inr q.1, q.2))
    fun j => same (Sum.inr j)

theorem Compares.iterate {A : Stage I Y} (hA : A.Compares) (n : ℕ) : (A.iterate n).Compares := by
  induction n with
  | zero => exact compares_skip
  | succ n ih => exact ih.comp hA

theorem Compares.onlyIf {A : Stage I Y} (hA : A.Compares) (go : Finset I → Prop)
    [DecidablePred go] : (A.onlyIf go).Compares := by
  intro k R f g same
  by_cases h : go R
  · rw [onlyIf_tree_of_go A h k]
    exact hA k R f g same
  · rw [onlyIf_tree_of_not_go A h k]
    rfl

theorem Compares.thenIf {A B : Stage I Y} (hA : A.Compares) (hB : B.Compares)
    (go : Finset I → Finset I → Prop) [∀ R, DecidablePred (go R)] : (A.thenIf go B).Compares :=
  fun k R f g same => hA.comp (hB.onlyIf (go R)) k R f g same

theorem compares_single {K : Type u} [Fintype K] {law : K → ℝ} {isProbVec : IsProbVec law}
    {tree : K → Finset I → QueryTree (I → Bool) Y (Finset I)}
    (h : ∀ k R f g, SamePattern f g → (tree k R).run f = (tree k R).run g) :
    (single law isProbVec tree).Compares := by
  intro (k : K) R (f : UnitQuery Unit I → Y) (g : UnitQuery Unit I → Y) same
  change QueryTree.run f ((tree k R).mapQuery fun x => ((), x)) =
    QueryTree.run g ((tree k R).mapQuery fun x => ((), x))
  rw [QueryTree.run_mapQuery, QueryTree.run_mapQuery]
  exact h k R _ _ (same ())

end Stage

variable [DecidableEq I] [DecidableEq Y]

/-- Bisection compares every answer with the answer at the first setting `q`. -/
theorem SamePattern.run_locate (h : SamePattern f g) (R : Finset I) (q : I → Bool) (b : ℕ)
    (M : Finset I) (x y : I → Bool) :
    (locate R (f q) b M x y).run f = (locate R (g q) b M x y).run g := by
  induction b generalizing M x y with
  | zero => rfl
  | succ b ih =>
    rw [locate, locate]
    simp only [QueryTree.run_ask]
    by_cases e : f ((leftBlock M b).piecewise y x) = f q
    · rw [ite_eq_left e, ite_eq_left ((h _ _).mp e)]
      exact ih _ _ _
    · rw [ite_eq_right e, ite_eq_right (mt (h _ _).mpr e)]
      exact ih _ _ _

theorem SamePattern.run_probe (h : SamePattern f g) (b : ℕ) (q z : I → Bool) (D R : Finset I) :
    (probe b (f q) z D R).run f = (probe b (g q) z D R).run g := by
  unfold probe
  split_ifs with none
  · rfl
  · simp only [QueryTree.run_ask]
    by_cases e : f (flipOn (D \ R) z) = f q
    · rw [ite_eq_left e, ite_eq_left ((h _ _).mp e)]
      rfl
    · rw [ite_eq_right e, ite_eq_right (mt (h _ _).mpr e)]
      exact h.run_locate ..

theorem SamePattern.run_probeAll (h : SamePattern f g) (r b : ℕ) (q z : I → Bool)
    (Ds : List (Finset I)) (R : Finset I) :
    (probeAll r b (f q) z Ds R).run f = (probeAll r b (g q) z Ds R).run g := by
  induction Ds generalizing R with
  | nil => rfl
  | cons D Ds ih =>
    unfold probeAll
    split_ifs
    · rfl
    · rw [QueryTree.run_bind, QueryTree.run_bind, h.run_probe, ih]

variable [Fintype I]

theorem SamePattern.run_pairedPolicy (h : SamePattern f g) (b : ℕ) (R : Finset I)
    (x y : I → Bool) : (pairedPolicy b R x y).run f = (pairedPolicy b R x y).run g := by
  simp only [pairedPolicy, QueryTree.run_ask]
  by_cases e : f y = f (R.piecewise y x)
  · rw [ite_eq_left e, ite_eq_left ((h _ _).mp e)]
    rfl
  · rw [ite_eq_right e, ite_eq_right (mt (h _ _).mpr e)]
    exact h.run_locate ..

theorem SamePattern.run_exploreTree (h : SamePattern f g) (r b : ℕ) (x y : I → Bool)
    (Ds : List (Finset I)) (R : Finset I) :
    (exploreTree r b x y Ds R).run f = (exploreTree r b x y Ds R).run g := by
  unfold exploreTree
  split_ifs with full
  · rfl
  · simp only [QueryTree.run_ask]
    by_cases e : f y = f (R.piecewise y x)
    · rw [ite_eq_left e, ite_eq_left ((h _ _).mp e)]
      rfl
    · rw [ite_eq_right e, ite_eq_right (mt (h _ _).mpr e), QueryTree.run_bind, QueryTree.run_bind,
        h.run_locate, h.run_probeAll]

/-- The basic search only compares answers. -/
theorem compares_attempt (r b : ℕ) : (attempt I Y r b).Compares :=
  Stage.compares_single fun k R f g same => by
    split_ifs
    · exact same.run_pairedPolicy ..
    · rfl

/-- The search with exploration only compares answers. -/
theorem compares_exploreStage (r b L : ℕ) : (exploreStage I Y r b L).Compares :=
  Stage.compares_single fun _ _ _ _ same => same.run_exploreTree ..

/-- The search with timeouts only compares answers. -/
theorem compares_timeouts (r b m s : ℕ) : (timeouts I Y r b m s).Compares := by
  have patient (m : ℕ) : (patience I Y r b m).Compares := by
    induction m with
    | zero => exact Stage.compares_skip
    | succ m ih => exact (compares_attempt r b).thenIf ih _
  induction s with
  | zero => exact Stage.compares_skip
  | succ s ih => exact (patient m).thenIf ih _

end Compare

/-! ### Populations on a probability space -/

section Law

variable {I : Type u} [Fintype I] [DecidableEq I] {Y : Type v} {Ω : Type w} [MeasurableSpace Ω]
  {P : Measure Ω} {F : Ω → (I → Bool) → Y} {S : Finset I} {γ : ℝ}

/-- **Outside one null set all answers depend only on the functional parents.** -/
theorem ParentLaw.ae_dependsOn (h : ParentLaw P F S γ) :
    ∀ᵐ ω ∂P, DependsOn (F ω) (S : Set I) := by
  have each : ∀ᵐ ω ∂P, ∀ i, Pivotal (F ω) i → i ∈ S := by
    rw [ae_all_iff]
    intro i
    by_cases hi : i ∈ S
    · exact Filter.Eventually.of_forall fun _ _ => hi
    · have zero : P {ω | Pivotal (F ω) i} = 0 := by
        by_contra ne
        exact hi ((h.mem_iff i).mpr (pos_iff_ne_zero.mpr ne))
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp zero] with ω hω pivot
      exact absurd pivot hω
  filter_upwards [each] with ω hω
  exact (dependsOn_iff_pivotal (F ω) S).mpr hω

open Classical in
/-- The pairs of settings with equal answers. -/
noncomputable def pattern (f : (I → Bool) → Y) : (I → Bool) → (I → Bool) → Bool :=
  fun x x' => decide (f x = f x')

omit [Fintype I] [DecidableEq I] in
theorem pattern_eq_iff {f g : (I → Bool) → Y} : pattern f = pattern g ↔ SamePattern f g := by
  simp only [funext_iff, pattern, decide_eq_decide]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem measurable_pattern (compare : ∀ x x', MeasurableSet {ω | F ω x = F ω x'}) :
    Measurable fun ω => pattern (F ω) := by
  refine measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun x' => measurable_to_bool ?_
  convert compare x x' using 1
  ext ω
  simp [pattern]

variable [IsProbabilityMeasure P]

/-- **Finitely many kinds of units.** Every population with any law has a finite counterpart with
the same functional parents. It has one unit for each pattern, with the probability of the pattern.
If a search only compares answers, its result is a random variable and it has the same error in
both. -/
theorem ParentLaw.exists_finite (h : ParentLaw P F S γ) :
    ∃ (m : ℕ) (G : Fin m → (I → Bool) → Y) (q : Fin m → ℝ), IsProbVec q ∧ ParentSignal G q S γ ∧
      ∀ {J : Type} [Fintype J] [DecidableEq J] (t : QueryTree (UnitQuery J I) Y (Finset I)),
        ComparesOnly t →
        (∀ A, MeasurableSet {z : J → Ω | t.run (unitAnswers F z) = A}) ∧
        (Measure.pi fun _ : J => P).real {z | t.run (unitAnswers F z) ≠ S} =
          treeError t G q S := by
  classical
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  let pat (ω : Ω) : (I → Bool) → (I → Bool) → Bool := pattern (F ω)
  have mpat : Measurable pat := measurable_pattern h.compare
  let Q := P.map pat
  have : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure (P.map pat))
  let pick (u : (I → Bool) → (I → Bool) → Bool) : Ω := if e : ∃ ω, pat ω = u then e.choose else ω₀
  have picked (ω : Ω) : pat (pick (pat ω)) = pat ω := by
    have e : ∃ ω', pat ω' = pat ω := ⟨ω, rfl⟩
    simp only [pick, dite_eq_left e]
    exact e.choose_spec
  let G (u : (I → Bool) → (I → Bool) → Bool) := F (pick u)
  let q (u : (I → Bool) → (I → Bool) → Bool) : ℝ := Q.real {u}
  have same (ω : Ω) : SamePattern (F ω) (G (pat ω)) := pattern_eq_iff.mp (picked ω).symm
  have hq : IsProbVec q := isProbVec_measureReal Q
  have back : toMeasure q hq = Q := toMeasure_measureReal Q
  have signal : ParentSignal G q S γ := by
    refine ⟨fun u hu => ?_, fun i hi => (h.mass i hi).trans (le_of_eq ?_)⟩
    · obtain ⟨ω, rfl, dep⟩ : ∃ ω, pat ω = u ∧ DependsOn (F ω) (S : Set I) := by
        by_contra! none
        have zero : P (pat ⁻¹' {u}) = 0 :=
          measure_mono_null (fun ω hω => none ω hω) (ae_iff.mp h.ae_dependsOn)
        have : q u = 0 := by
          change (P.map pat).real {u} = 0
          rw [map_measureReal_apply mpat (measurableSet_singleton u), measureReal_def, zero,
            ENNReal.toReal_zero]
        exact hu.ne' this
      exact ((same ω).dependsOn _).mp dep
    · have eq : {ω | Pivotal (F ω) i} = pat ⁻¹' {u | Pivotal (G u) i} :=
        Set.ext fun ω => (same ω).pivotal i
      rw [eq, ← map_measureReal_apply mpat (Set.toFinite _).measurableSet]
      change Q.real _ = _
      rw [← back, toMeasure_real_setOf]
  let e := Fintype.equivFin ((I → Bool) → (I → Bool) → Bool)
  refine ⟨_, G ∘ e.symm, q ∘ e.symm, hq.comp_equiv e.symm, signal.comp_equiv e.symm,
    fun {J} _ _ t ht => ?_⟩
  let pats (z : J → Ω) (j : J) := pat (z j)
  have mpats : Measurable pats := .of_eval fun j => mpat.comp (measurable_pi_apply j)
  have run (z : J → Ω) : t.run (unitAnswers F z) = t.run (unitAnswers G (pats z)) :=
    ht _ _ fun j => same (z j)
  constructor
  · intro A
    have eq : {z : J → Ω | t.run (unitAnswers F z) = A} =
        pats ⁻¹' {u | t.run (unitAnswers G u) = A} := Set.ext fun z => by
      change t.run (unitAnswers F z) = A ↔ t.run (unitAnswers G (pats z)) = A
      rw [run]
    rw [eq]
    exact mpats (Set.toFinite _).measurableSet
  · have eq : {z : J → Ω | t.run (unitAnswers F z) ≠ S} =
        pats ⁻¹' {u | t.run (unitAnswers G u) ≠ S} := Set.ext fun z => by
      change t.run (unitAnswers F z) ≠ S ↔ t.run (unitAnswers G (pats z)) ≠ S
      rw [run]
    have law : (Measure.pi fun _ : J => P).map pats =
        toMeasure (tensor fun _ : J => q) (isProbVec_tensor fun _ => hq) := by
      rw [toMeasure_tensor fun _ => hq, back]
      exact Measure.pi_map_pi fun _ => mpat.aemeasurable
    rw [treeError_comp_equiv, eq, ← map_measureReal_apply mpats (Set.toFinite _).measurableSet,
      law, toMeasure_real]
    rfl

/-! ### The three searches under any law -/

/-- The probability that a search does not return `S` if it starts from the empty set and its units
are independent draws from `P`. -/
noncomputable def Stage.failure (A : Stage I Y) (P : Measure Ω) (F : Ω → (I → Bool) → Y)
    (S : Finset I) : ℝ :=
  ∑ k, A.law k *
    (Measure.pi fun _ : A.J => P).real {z | (A.tree k ∅).run (unitAnswers F z) ≠ S}

/-- An error bound for all finite populations holds for every law, if the search only compares
answers. -/
theorem Stage.failure_le (A : Stage I Y) (cmp : A.Compares) (h : ParentLaw P F S γ) {δ : ℝ}
    (finite : ∀ {U : Type} [Fintype U] {G : U → (I → Bool) → Y} {w : U → ℝ}, IsProbVec w →
      ParentSignal G w S γ → A.mean G w (fun R => if R = S then 0 else 1) ∅ ≤ δ) :
    A.failure P F S ≤ δ := by
  obtain ⟨m, G, q, hq, signal, err⟩ := h.exists_finite
  refine (le_of_eq ?_).trans (finite hq signal)
  refine sum_congr rfl fun k _ => ?_
  rw [(err (A.tree k ∅) (cmp k ∅)).2, treeError_eq_sum]

variable [DecidableEq Y] {r b : ℕ}

/-- **The basic search under any law.** After `n` attempts a parent is missing with probability at
most the tail of the waiting times. -/
theorem failure_attempt_le (bits : Fintype.card I ≤ 2 ^ b) (h : ParentLaw P F S γ) (pos : 0 < γ)
    (le : γ ≤ 1) (size : #S ≤ r) (n : ℕ) :
    ((attempt I Y r b).iterate n).failure P F S ≤ shortfall (stageChance r γ) n r := by
  refine Stage.failure_le _ ((compares_attempt r b).iterate n) h fun law signal => ?_
  rw [mean_iterate_attempt bits law signal size n (empty_subset S)]
  refine (miss_le_shortfall bits law signal pos le size n (empty_subset S)).trans ?_
  rw [card_empty, Nat.sub_zero]
  exact shortfall_mono (fun j _ _ => stageChance_nonneg pos.le r j)
    (fun j _ h => stageChance_le_one pos.le le h) size le_rfl n

/-- **Stage timeouts under any law.** The search gives up after `m` attempts in a row without a
disagreement. -/
theorem failure_timeouts_le (bits : Fintype.card I ≤ 2 ^ b) (h : ParentLaw P F S γ) (pos : 0 < γ)
    (le : γ ≤ 1) (size : #S ≤ r) (m : ℕ) :
    (timeouts I Y r b m r).failure P F S ≤ r * (1 - γ / 2 ^ r) ^ m := by
  refine Stage.failure_le _ (compares_timeouts r b m r) h fun law signal => ?_
  refine (mean_timeouts_le bits law signal pos le size m (empty_subset S)
    (by simpa using size)).trans ?_
  have p1 : γ / 2 ^ r ≤ 1 := (div_le_one (by positivity)).mpr
    (le.trans (one_le_pow₀ (by norm_num)))
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (sub_nonneg.mpr p1) m)
  exact_mod_cast (Nat.sub_le _ _).trans size

/-- **The search with exploration under any law.** -/
theorem failure_exploreStage_le {L : ℕ} {η : ℝ} (bits : Fintype.card I ≤ 2 ^ b)
    (h : ParentLaw P F S γ) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (size : #S ≤ r) (h0 : 0 < η) (h1 : η ≤ 1)
    (enough : EnoughProbes r L η) (n : ℕ) :
    ((exploreStage I Y r b L).iterate n).failure P F S ≤
      2 * (1 - γ * (2 - η) / 2 ^ (r + 2)) ^ n :=
  Stage.failure_le _ ((compares_exploreStage r b L).iterate n) h fun law signal =>
    explore_failure_le bits law signal hγ hγ1 size h0 h1 enough n

end Law

end WhichStep.Parents
