module

public import WhichStep.Basic.Probability2
public import WhichStep.Parents.ParentExperiments
public import WhichStep.Parents.ParentStages

/-! # Functional parents, whole graphs and fixed functions

An input of a target is a functional parent if it is pivotal with positive probability.

* `parentSignal_iff`: for `γ > 0` a population is admissible with the set `S` exactly when `S` is
  the set of functional parents and each of them is pivotal with probability at least `γ`. Every
  finite population is admissible for some `γ > 0` (`exists_parentSignal`).
* `wholeGraph`, `wholeGraph_program`: to recover a graph, search the parents of each target on its
  own fresh units. The errors and the costs add up.
* `recovers_table`: for `γ = 1` the whole table of one unit shows the parents with certainty.
* `parentSignal_const`, `learnFunction`: a fixed function is the case where all units have the same
  table, and then `γ = 1`. Once its inputs are known, `2 ^ r` more reads give the function.
* `arrayMiss_single`: for `γ = 1` a single array is judged by the mean share of patterns it misses.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset Basic.Probability Basic.Sequence

universe u v w

/-! ### The definition -/

section Definition

variable {I : Type u} {Y : Type v} {U : Type w} [Fintype I]

open Classical in
/-- The functional parents of a target: the inputs that are pivotal with positive probability. The
answer on the unit `z` to the setting `x` is `F z x`, and `w` is the law of the units. -/
noncomputable def functionalParents (F : U → (I → Bool) → Y) (w : U → ℝ) : Finset I :=
  {i | ∃ z, 0 < w z ∧ Pivotal (F z) i}

variable {F : U → (I → Bool) → Y} {w : U → ℝ} {S : Finset I} {γ : ℝ}

theorem mem_functionalParents {i : I} :
    i ∈ functionalParents F w ↔ ∃ z, 0 < w z ∧ Pivotal (F z) i := by
  simp [functionalParents]

variable [DecidableEq I] [Fintype U]

open Classical in
/-- **Admissible populations.** For `γ > 0` the condition `ParentSignal` says that `S` is the set of
functional parents and that each of them is pivotal with probability at least `γ`. -/
theorem parentSignal_iff (law : IsProbVec w) (pos : 0 < γ) :
    ParentSignal F w S γ ↔ S = functionalParents F w ∧
      ∀ i ∈ S, γ ≤ ∑ z, if Pivotal (F z) i then w z else 0 := by
  constructor
  · intro signal
    refine ⟨ext fun i => ?_, fun i hi => (signal.2 i hi).trans (le_of_eq ?_)⟩
    · rw [mem_iff_pivotal law signal pos, mem_functionalParents]
    · exact sum_congr rfl fun z _ => if_congr Iff.rfl rfl rfl
  · rintro ⟨rfl, mass⟩
    refine ⟨fun z hz => ?_, fun i hi => (mass i hi).trans (le_of_eq ?_)⟩
    · rw [dependsOn_iff_pivotal]
      exact fun i pivot => mem_functionalParents.mpr ⟨z, hz, pivot⟩
    · exact sum_congr rfl fun z _ => if_congr Iff.rfl rfl rfl

/-- Every finite population is admissible for some `γ > 0`. -/
theorem exists_parentSignal (law : IsProbVec w) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ParentSignal F w (functionalParents F w) γ := by
  classical
  let mass (i : I) : ℝ := ∑ z, if Pivotal (F z) i then w z else 0
  have pos (i : I) (hi : i ∈ functionalParents F w) : 0 < mass i := by
    obtain ⟨z, hz, pivot⟩ := mem_functionalParents.mp hi
    refine sum_pos' (fun z _ => ?_) ⟨z, mem_univ z, by rwa [ite_eq_left pivot]⟩
    split_ifs
    · exact law.nonneg z
    · exact le_rfl
  let γ := min 1 ((insert 1 ((functionalParents F w).image mass)).min' (insert_nonempty _ _))
  have hγ : 0 < γ := by
    refine lt_min one_pos ((lt_min'_iff _ _).mpr fun a ha => ?_)
    rcases mem_insert.mp ha with rfl | ha
    · exact one_pos
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      exact pos i hi
  refine ⟨γ, hγ, min_le_left _ _, (parentSignal_iff law hγ).mpr ⟨rfl, fun i hi => ?_⟩⟩
  exact (min_le_right _ _).trans
    (min'_le _ _ (mem_insert_of_mem (mem_image_of_mem mass hi)))

end Definition

/-! ### Whole graphs -/

/-- **A whole graph.** Suppose that the parents of each target `j` can be found with at most `T j`
reads and error at most `δ j`. Run these searches on separate fresh units. Then all sets are right
with probability at least `1 - ∑ δ j`, and the total number of reads is at most `∑ T j`. The targets
belong to one system: the unit `z` determines the answers `F j z` of all targets. -/
theorem wholeGraph {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type u} [∀ j, Fintype (I j)]
    [∀ j, DecidableEq (I j)] {Y : J → Type v} {r T : J → ℕ} {γ δ : J → ℝ}
    (each : ∀ j, Recovers (I j) (Y j) (r j) (γ j) (δ j) (T j)) :
    ∃ (n m : J → ℕ) (μ : ∀ j, Fin (m j) → ℝ)
      (tree : ∀ j, Fin (m j) → QueryTree (UnitQuery (Fin (n j)) (I j)) (Y j) (Finset (I j))),
      (∀ j, IsProbVec (μ j)) ∧
      (∀ (k : ∀ j, Fin (m j)) (answers : ∀ j, UnitQuery (Fin (n j)) (I j) → Y j),
        ∑ j, (tree j (k j)).depth (answers j) ≤ ∑ j, T j) ∧
      ∀ {U : Type} [Fintype U] {F : ∀ j, U → (I j → Bool) → Y j} {w : U → ℝ}
        {S : ∀ j, Finset (I j)}, IsProbVec w → (∀ j, ParentSignal (F j) w (S j) (γ j)) →
        (∀ j, #(S j) ≤ r j) →
        eventMass (tensor fun j (p : Fin (m j) × (Fin (n j) → U)) =>
          μ j p.1 * tensor (fun _ => w) p.2)
          {p | ∃ j, (tree j (p j).1).run (unitAnswers (F j) (p j).2) ≠ S j} ≤ ∑ j, δ j := by
  classical
  choose n m μ tree hμ cost err using each
  refine ⟨n, m, μ, tree, hμ, fun k answers => sum_le_sum fun j _ => cost j _ _, ?_⟩
  intro U _ F w S law signal size
  have row (j : J) : IsProbVec fun p : Fin (m j) × (Fin (n j) → U) =>
      μ j p.1 * tensor (fun _ => w) p.2 :=
    isProbVec_mul_prod (hμ j) (isProbVec_tensor fun _ => law)
  let bad (j : J) : Set (Fin (m j) × (Fin (n j) → U)) :=
    {p | (tree j p.1).run (unitAnswers (F j) p.2) ≠ S j}
  have union : {p : ∀ j, Fin (m j) × (Fin (n j) → U) |
      ∃ j, (tree j (p j).1).run (unitAnswers (F j) (p j).2) ≠ S j} = ⋃ j, {p | p j ∈ bad j} := by
    ext p
    simp [bad]
  rw [union]
  refine (eventMass_iUnion_le (isProbVec_tensor row).nonneg _).trans (sum_le_sum fun j _ => ?_)
  have one : {p : ∀ j, Fin (m j) × (Fin (n j) → U) | p j ∈ bad j} =
      {p | ∀ i, p i ∈ if h : i = j then h ▸ bad j else Set.univ} := by
    ext p
    constructor
    · intro h i
      by_cases hi : i = j
      · subst hi
        simpa using h
      · simp [hi]
    · intro h
      simpa using h j
  rw [one, eventMass_tensor_pi, ← mul_prod_erase _ _ (mem_univ j), prod_eq_one, mul_one]
  · rw [dite_eq_left rfl, eventMass_def, Fintype.sum_prod_type]
    refine le_trans (le_of_eq ?_) (err j law (signal j) (size j))
    refine sum_congr rfl fun k _ => ?_
    rw [treeError, eventMass_def, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    by_cases h : (tree j k).run (unitAnswers (F j) z) = S j <;> simp [bad, h]
  · intro i hi
    rw [dite_eq_right (ne_of_mem_erase hi), eventMass_univ, (row i).sum_eq_one]

/-- **The graph of a program.** Take a finite acyclic system of `n` Boolean variables whose
exogenous unit has any finite law `w`. The coordinates of the unit may be dependent. To read a
target, fix all other variables and keep the unit. The searches of `wholeGraph` return the
functional parents of every target, up to an error of at most `∑ δ j`. The target itself counts as
one of the `n` candidates. It is never a functional parent. -/
theorem wholeGraph_program {n : ℕ} {r T : Fin n → ℕ} {γ δ : Fin n → ℝ} (pos : ∀ j, 0 < γ j)
    (each : ∀ j, Recovers (Fin n) Bool (r j) (γ j) (δ j) (T j)) :
    ∃ (N m : Fin n → ℕ) (μ : ∀ j, Fin (m j) → ℝ)
      (tree : ∀ j, Fin (m j) → QueryTree (UnitQuery (Fin (N j)) (Fin n)) Bool (Finset (Fin n))),
      (∀ j, IsProbVec (μ j)) ∧
      (∀ (k : ∀ j, Fin (m j)) (answers : ∀ j, UnitQuery (Fin (N j)) (Fin n) → Bool),
        ∑ j, (tree j (k j)).depth (answers j) ≤ ∑ j, T j) ∧
      ∀ {P : ParentSets n} {W : Fin n → Type} [∀ i, Fintype (W i)]
        (p : LocalProgram P (fun _ => Bool) W) {w : (∀ i, W i) → ℝ}, IsProbVec w →
        (∀ j, #(functionalParents (answer p j) w) ≤ r j) →
        (∀ j, ∀ i ∈ functionalParents (answer p j) w,
          γ j ≤ ∑ u, open Classical in if Pivotal (answer p j u) i then w u else 0) →
        eventMass (tensor fun j (q : Fin (m j) × (Fin (N j) → ∀ i, W i)) =>
          μ j q.1 * tensor (fun _ => w) q.2)
          {q | ∃ j, (tree j (q j).1).run (unitAnswers (answer p j) (q j).2) ≠
            functionalParents (answer p j) w} ≤ ∑ j, δ j := by
  obtain ⟨N, m, μ, tree, hμ, cost, err⟩ := wholeGraph each
  refine ⟨N, m, μ, tree, hμ, cost, ?_⟩
  intro P W _ p w law size mass
  exact err law (fun j => (parentSignal_iff law (pos j)).mpr ⟨rfl, mass j⟩) size

/-! ### Tables -/

section Tables

variable {I : Type u} {Y : Type v} {U : Type w} [Fintype I] [DecidableEq I] [Fintype U]
  {F : U → (I → Bool) → Y} {w : U → ℝ} {S : Finset I}

omit [Fintype I] [DecidableEq I] in
/-- For `γ = 1` every parent is pivotal on every unit of positive mass. -/
theorem pivotal_of_signal_one (law : IsProbVec w) (signal : ParentSignal F w S 1) {i : I}
    (hi : i ∈ S) {z : U} (hz : 0 < w z) : Pivotal (F z) i := by
  classical
  by_contra none
  have less : (∑ z, if Pivotal (F z) i then w z else 0) < ∑ z, w z := by
    refine sum_lt_sum (fun z _ => ?_) ⟨z, mem_univ z, by rwa [ite_eq_right none]⟩
    split_ifs
    · exact le_rfl
    · exact law.nonneg z
  rw [law.sum_eq_one] at less
  exact (less.trans_le (signal.2 i hi)).false

/-- **The whole table of one unit.** If every parent is pivotal on every unit, then one unit read at
all `2 ^ d` settings shows the parents with certainty. -/
theorem recovers_table (I : Type u) [Fintype I] [DecidableEq I] (Y : Type v) (r : ℕ) :
    Recovers I Y r 1 0 (2 ^ Fintype.card I) := by
  classical
  have seed : IsProbVec fun _ : Unit => (1 : ℝ) := ⟨fun _ => zero_le_one, by simp⟩
  rcases isEmpty_or_nonempty Y with empty | ⟨⟨y⟩⟩
  · refine Recovers.of_fintype (J := Unit) seed (fun _ => .done ∅) (fun _ _ => Nat.zero_le _) ?_
    intro U _ F w S law
    have : IsEmpty U := ⟨fun z => isEmptyElim (F z fun _ => false)⟩
    simpa using law.sum_eq_one
  refine Recovers.of_fintype (J := Unit) seed (fun _ =>
    QueryTree.readThen (univ.toList.map fun x => ((), x)) (fun _ => y)
      fun g => univ.filter fun i => Pivotal (fun x => g ((), x)) i) (fun _ _ => ?_) ?_
  · rw [QueryTree.depth_readThen, List.length_map, length_toList, card_univ, Fintype.card_fun,
      Fintype.card_bool]
  intro U _ F w S law signal _
  rw [Fintype.sum_unique, one_mul, treeError_eq_sum]
  refine sum_nonpos fun z _ => ?_
  rcases (law.nonneg (z ())).eq_or_lt with zero | hz
  · simp [tensor, ← zero]
  · rw [QueryTree.run_readThen, ite_eq_left, mul_zero]
    · ext i
      rw [mem_filter, and_iff_right (mem_univ i)]
      exact ⟨(dependsOn_iff_pivotal (F (z ())) S).mp (signal.1 _ hz) i,
        fun hi => pivotal_of_signal_one law signal hi hz⟩
    · intro g g' same
      have : (fun x => g ((), x)) = fun x => g' ((), x) :=
        funext fun x => same _ (List.mem_map.mpr ⟨x, mem_toList.mpr (mem_univ x), rfl⟩)
      rw [this]

/-- **A fixed function.** If all units have the same table `f`, the functional parents are the
relevant inputs of `f`, and each of them is pivotal on every unit. So the population is admissible
with `γ = 1`. -/
theorem parentSignal_const (law : IsProbVec w) {f : (I → Bool) → Y}
    (relevant : ∀ i, i ∈ S ↔ Pivotal f i) : ParentSignal (fun _ : U => f) w S 1 := by
  classical
  refine ⟨fun _ _ => (dependsOn_iff_pivotal f S).mpr fun i => (relevant i).mpr, fun i hi => ?_⟩
  simp [(relevant i).mp hi, law.sum_eq_one]

/-- **Reading a function whose inputs are known.** There are `2 ^ |S|` settings whose answers
determine every function that depends only on the inputs in `S`. -/
theorem exists_table_tree [Nonempty Y] (S : Finset I) :
    ∃ tree : QueryTree (I → Bool) Y ((I → Bool) → Y), (∀ answers, tree.depth answers ≤ 2 ^ #S) ∧
      ∀ f : (I → Bool) → Y, DependsOn f S → tree.run f = f := by
  classical
  let rows : Finset (I → Bool) := S.powerset.image fun A i => decide (i ∈ A)
  let cut (x : I → Bool) : I → Bool := fun i => decide (i ∈ S.filter fun i => x i = true)
  have mem (x : I → Bool) : cut x ∈ rows :=
    mem_image.mpr ⟨S.filter fun i => x i = true, mem_powerset.mpr (filter_subset _ _), rfl⟩
  refine ⟨QueryTree.readThen rows.toList (fun _ => Classical.arbitrary Y) fun g x => g (cut x),
    fun answers => ?_, fun f dep => ?_⟩
  · rw [QueryTree.depth_readThen, length_toList, ← card_powerset]
    exact card_image_le
  · rw [QueryTree.run_readThen]
    · funext x
      refine dep fun i hi => ?_
      simp [cut, mem_coe.mp hi]
    · intro g g' same
      exact funext fun x => same _ (mem_toList.mpr (mem x))

open Classical in
/-- **Learning a fixed function.** Suppose that `T` reads find the parents for `γ = 1`. Then
`T + 2 ^ r` reads find every function with at most `r` relevant inputs, with the same error. -/
theorem learnFunction {r T : ℕ} {δ : ℝ} (h : Recovers I Y r 1 δ T) :
    ∃ (m : ℕ) (μ : Fin m → ℝ) (tree : Fin m → QueryTree (I → Bool) Y ((I → Bool) → Y)),
      IsProbVec μ ∧ (∀ k answers, (tree k).depth answers ≤ T + 2 ^ r) ∧
      ∀ (f : (I → Bool) → Y) (S : Finset I), DependsOn f S → #S ≤ r →
        ∑ k, μ k * (if (tree k).run f = f then 0 else 1) ≤ δ := by
  obtain ⟨n, m, μ, tree, hμ, cost, err⟩ := h
  rcases isEmpty_or_nonempty Y with empty | full
  · exact ⟨m, μ, fun _ => .ask (fun _ => false) fun y => isEmptyElim y, hμ,
      fun _ answers => isEmptyElim (answers fun _ => false),
      fun f => isEmptyElim (f fun _ => false)⟩
  choose table depth read using fun R : Finset I => exists_table_tree (Y := Y) R
  refine ⟨m, μ, fun k => ((tree k).mapQuery Prod.snd).bind fun R =>
    if #R ≤ r then table R else .done fun _ => Classical.arbitrary Y, hμ, fun k answers => ?_,
    fun f S dep size => ?_⟩
  · rw [QueryTree.depth_bind, QueryTree.depth_mapQuery]
    refine Nat.add_le_add (cost _ _) ?_
    split_ifs with small
    · exact (depth _ _).trans (Nat.pow_le_pow_right two_pos small)
    · exact Nat.zero_le _
  · let V : Finset I := univ.filter (Pivotal f)
    have relevant (i : I) : i ∈ V ↔ Pivotal f i := by simp [V]
    have inside : V ⊆ S := fun i hi =>
      (dependsOn_iff_pivotal f S).mp dep i ((relevant i).mp hi)
    have one : IsProbVec fun _ : Unit => (1 : ℝ) := ⟨fun _ => zero_le_one, by simp⟩
    refine le_trans (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hμ.nonneg k))
      (err one (parentSignal_const one relevant) ((card_le_card inside).trans size))
    rw [treeError_eq_sum, Fintype.sum_unique]
    have mass : tensor (fun _ : Fin n => fun _ : Unit => (1 : ℝ)) default = 1 := by simp [tensor]
    rw [mass, one_mul, QueryTree.run_bind, QueryTree.run_mapQuery]
    by_cases right : (tree k).run (fun q => f q.2) = V
    · have good : (table V).run f = f :=
        read V f ((dependsOn_iff_pivotal f V).mpr fun i => (relevant i).mpr)
      rw [right, ite_eq_left ((card_le_card inside).trans size), ite_eq_left good]
      split_ifs <;> norm_num
    · have wrong : (tree k).run (unitAnswers (fun _ : Unit => f) default) ≠ V := right
      rw [ite_eq_right wrong]
      split_ifs <;> norm_num

end Tables

/-- **One array.** For `γ = 1` a single array is judged by the mean share of patterns that it
misses, over all sets of `r` columns. -/
theorem arrayMiss_single {I : Type u} [Fintype I] [DecidableEq I] (r : ℕ)
    (M : Finset (I → Bool)) : arrayMiss r 1 (fun _ : Unit => M) =
      (∑ A ∈ univ.powersetCard r, (1 - seen M A)) / (Fintype.card I).choose r := by
  simp [arrayMiss]

end WhichStep.Parents
