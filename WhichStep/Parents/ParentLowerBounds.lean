module

public import WhichStep.Parents.ParentSignals
public import WhichStep.Parents.ParentStages

/-! # A procedure needs as many reads as grouped arrays have rows

Run a procedure on the table that is always 0. It has to return the empty set with probability at
least `1 - δ`. Up to the first answer 1 every other binary population gives the same transcript. So
some fixed schedule of at most `T` reads must hit a random alternative with probability at least
`1 - δ / (1 - δ)` (`exists_schedule`).

* If each unit hides a fresh pattern on a common random set of `r` columns, this schedule is a list
  of arrays with a small `arrayMiss`. Hence `arrayCost` is a lower bound (`arrayCost_le`).
* `arrayCost` itself is at least `(1 - ρ) 2^r / γ` and `2^r log(1/ρ) / (-log(1 - γ))` with
  `ρ = δ / (1 - δ)` (`le_arrayCost`).
-/

@[expose] public section

namespace WhichStep.Parents

open Finset Basic.Probability Basic.Sequence

universe u w

/-! ### The transcript of zeros -/

section Schedule

variable {I J U : Type*} [Fintype J] [DecidableEq J] [Fintype U]

/-- Up to the first answer 1 a tree behaves as on the table that is always 0. If it returns the
wrong set there, it errs whenever its schedule for the zero table sees only zeros. -/
theorem quiet_le_treeError (tree : QueryTree (UnitQuery J I) Bool (Finset I))
    (F : U → (I → Bool) → Bool) {w : U → ℝ} (law : IsProbVec w) {S : Finset I}
    (ne : tree.run (fun _ => false) ≠ S) :
    eventMass (tensor fun _ : J => w)
      {z | ∀ q ∈ tree.queries fun _ => false, unitAnswers F z q = false} ≤
        treeError tree F w S := by
  refine eventMass_mono (isProbVec_tensor fun _ => law).nonneg fun z hz => ?_
  have := tree.run_congr (fun _ => false) (unitAnswers F z) fun q hq => (hz q hq).symm
  change tree.run (unitAnswers F z) ≠ S
  rw [← this]
  exact ne

/-- On the table that is always 0 a fixed tree is either always right or always wrong. -/
theorem treeError_zero [DecidableEq I] (tree : QueryTree (UnitQuery J I) Bool (Finset I))
    {w : U → ℝ} (law : IsProbVec w) :
    treeError tree (fun _ _ => false) w ∅ = if tree.run (fun _ => false) = ∅ then 0 else 1 := by
  have same (z : J → U) : tree.run (unitAnswers (fun _ _ => false) z) =
      tree.run fun _ => false := rfl
  simp only [treeError_eq_sum, same, ← sum_mul, (isProbVec_tensor fun _ : J => law).sum_eq_one,
    one_mul]

end Schedule

variable {I : Type u} [Fintype I] [DecidableEq I]

/-- **The transcript of zeros.** Suppose a procedure with error at most `δ` makes at most `T` reads
on binary answers. Draw one of finitely many alternatives, each with at least one parent. Then
there is a fixed schedule of at most `T` reads, all of whose answers are 0 with probability at most
`δ / (1 - δ)`. In other words, if every such schedule has this probability at least `u`, then
`(1 - δ) u ≤ δ`. -/
theorem exists_schedule {U : Type*} [Fintype U] {r : ℕ} {γ δ : ℝ} {T : ℕ} (hδ : δ < 1)
    (h : Recovers I Bool r γ δ T) {Λ : Type*} (s : Finset Λ) {p : Λ → ℝ}
    (nonneg : ∀ a ∈ s, 0 ≤ p a) (total : ∑ a ∈ s, p a = 1)
    {F : Λ → U → (I → Bool) → Bool} {w : Λ → U → ℝ} {S : Λ → Finset I}
    (law : ∀ a ∈ s, IsProbVec (w a)) (signal : ∀ a ∈ s, ParentSignal (F a) (w a) (S a) γ)
    (size : ∀ a ∈ s, #(S a) ≤ r) (ne : ∀ a ∈ s, (S a).Nonempty) :
    ∃ (n : ℕ) (path : List (UnitQuery (Fin n) I)), path.length ≤ T ∧
      ∑ a ∈ s, p a * eventMass (tensor fun _ : Fin n => w a)
        {z | ∀ q ∈ path, unitAnswers (F a) z q = false} ≤ δ / (1 - δ) := by
  classical
  obtain ⟨n, m, μ, tree, hμ, cost, err⟩ := h.exists_trees
  let right (k : Fin m) : Prop := (tree k).run (fun _ => false) = ∅
  let path (k : Fin m) := (tree k).queries fun _ => false
  let quiet (k : Fin m) : ℝ := ∑ a ∈ s, p a * eventMass (tensor fun _ : Fin n => w a)
    {z | ∀ q ∈ path k, unitAnswers (F a) z q = false}
  have pos : 0 < 1 - δ := by linarith
  -- the table that is always 0
  have mass : 1 - δ ≤ ∑ k, if right k then μ k else 0 := by
    have one : IsProbVec fun _ : PUnit => (1 : ℝ) := ⟨fun _ => zero_le_one, by simp⟩
    have := err (F := fun _ _ => false) (S := ∅) one
      ⟨fun _ _ _ _ _ => rfl, by simp⟩ (by simp)
    simp_rw [treeError_zero _ one] at this
    have split : ∑ k, μ k * (if right k then (0 : ℝ) else 1) =
        ∑ k, μ k - ∑ k, if right k then μ k else 0 := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by split_ifs <;> simp
    rw [hμ.sum_eq_one] at split
    have := split ▸ this
    linarith
  by_contra! all
  have big (k : Fin m) : δ / (1 - δ) < quiet k := all n (path k) (cost k _)
  -- the alternatives
  have upper : ∑ k, μ k * ∑ a ∈ s, p a * treeError (tree k) (F a) (w a) (S a) ≤ δ := by
    calc _ = ∑ a ∈ s, p a * ∑ k, μ k * treeError (tree k) (F a) (w a) (S a) := by
          simp_rw [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun a _ => sum_congr rfl fun k _ => by ring
      _ ≤ ∑ a ∈ s, p a * δ := sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
          (err (law a ha) (signal a ha) (size a ha)) (nonneg a ha)
      _ = δ := by rw [← sum_mul, total, one_mul]
  have errNonneg (k : Fin m) : 0 ≤ ∑ a ∈ s, p a * treeError (tree k) (F a) (w a) (S a) :=
    sum_nonneg fun a ha => mul_nonneg (nonneg a ha) (treeError_nonneg _ (law a ha))
  have lower (k : Fin m) (hk : right k) :
      quiet k ≤ ∑ a ∈ s, p a * treeError (tree k) (F a) (w a) (S a) :=
    sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
      (quiet_le_treeError (tree k) (F a) (law a ha) (hk.trans_ne (ne a ha).ne_empty.symm))
      (nonneg a ha)
  have strict : δ / (1 - δ) * ∑ k, (if right k then μ k else 0) < δ := by
    refine lt_of_lt_of_le ?_ upper
    rw [mul_sum]
    obtain ⟨k, -, hk⟩ : ∃ k ∈ univ, 0 < if right k then μ k else 0 := by
      by_contra! none
      linarith [sum_nonpos none]
    refine sum_lt_sum (fun k _ => ?_) ⟨k, mem_univ k, ?_⟩
    · split_ifs with hr
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_left ((big k).le.trans (lower k hr)) (hμ.nonneg k)
      · rw [mul_zero]
        exact mul_nonneg (hμ.nonneg k) (errNonneg k)
    · split_ifs at hk ⊢ with hr
      · rw [mul_comm]
        exact mul_lt_mul_of_pos_left ((big k).trans_le (lower k hr)) hk
      · exact absurd hk (lt_irrefl 0)
  have eq : δ / (1 - δ) * (1 - δ) = δ := div_mul_cancel₀ δ pos.ne'
  rcases le_or_gt 0 (δ / (1 - δ)) with h0 | h0
  · linarith [mul_le_mul_of_nonneg_left mass h0]
  · -- a negative `δ` is impossible
    have δ0 : δ < 0 := by
      by_contra! hn
      exact absurd (div_nonneg hn pos.le) (not_le.mpr h0)
    have : 0 ≤ ∑ k, μ k * ∑ a ∈ s, p a * treeError (tree k) (F a) (w a) (S a) :=
      sum_nonneg fun k _ => mul_nonneg (hμ.nonneg k) (errNonneg k)
    linarith

/-! ### A fresh hidden pattern on every unit -/

/-- The answer is 1 if the unit is active and the setting shows its pattern on the columns `A`. -/
def patternTable (A : Finset I) (z : (I → Bool) × Bool) (x : I → Bool) : Bool :=
  z.2 && decide (view A x = view A z.1)

/-- A uniform pattern and an independent activation with probability `γ`. -/
noncomputable def patternLaw (γ : ℝ) (z : (I → Bool) × Bool) : ℝ :=
  uniformVec (I → Bool) z.1 * bernoulliVec γ z.2

theorem isProbVec_patternLaw {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    IsProbVec (patternLaw (I := I) γ) :=
  isProbVec_mul_prod isProbVec_uniformVec (isProbVec_bernoulliVec h0 h1)

/-- Every column in `A` matters on every active unit, for each value of the pattern. -/
theorem parentSignal_patternTable (A : Finset I) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    ParentSignal (patternTable A) (patternLaw γ) A γ := by
  classical
  refine ⟨fun z _ x y eq => ?_, fun i hi => ?_⟩
  · have : view A x = view A y := funext fun j => eq j.1 j.2
    simp [patternTable, this]
  · have active (c : I → Bool) : Pivotal (patternTable A (c, true)) i := by
      rw [pivotal_iff_essential]
      refine ⟨c, !c i, ?_⟩
      have ne : view A (Function.update c i (!c i)) ≠ view A c := fun h => by
        have := congrFun h ⟨i, hi⟩
        simp at this
      simp [patternTable, ne]
    have hu := isProbVec_uniformVec (α := I → Bool)
    have law := isProbVec_patternLaw (I := I) h0 h1
    calc γ = ∑ c : I → Bool, uniformVec (I → Bool) c * γ := by
          rw [← sum_mul, hu.sum_eq_one, one_mul]
      _ ≤ ∑ c : I → Bool, ∑ a : Bool,
          if Pivotal (patternTable A (c, a)) i then patternLaw γ (c, a) else 0 := by
        refine sum_le_sum fun c _ => ?_
        rw [Fintype.sum_bool]
        simp only [active c, ite_true]
        have : (0 : ℝ) ≤ if Pivotal (patternTable A (c, false)) i then patternLaw γ (c, false)
            else 0 := by
          split_ifs
          · exact law.nonneg _
          · exact le_rfl
        have e : patternLaw γ (c, true) = uniformVec (I → Bool) c * γ := by
          simp [patternLaw, bernoulliVec]
        linarith
      _ = _ := (Fintype.sum_prod_type fun z : (I → Bool) × Bool =>
          if Pivotal (patternTable A z) i then patternLaw γ z else 0).symm

omit [Fintype I] in
/-- Every pattern on `A` is the pattern of some setting. -/
theorem view_surjective (A : Finset I) : Function.Surjective (view A) := fun p =>
  ⟨fun i => if hi : i ∈ A then p ⟨i, hi⟩ else false, funext fun j => dite_eq_left j.2⟩

/-- A uniform setting shows a given pattern on `A` with probability `2 ^ (-|A|)`. -/
theorem uniform_view (A : Finset I) (p : A → Bool) :
    ∑ c : I → Bool, (if view A c = p then uniformVec (I → Bool) c else 0) = 1 / 2 ^ #A := by
  obtain ⟨y, rfl⟩ := view_surjective A p
  rw [← uniform_pattern_mass A y, lawOn, sum_filter]
  refine sum_congr rfl fun c _ => ?_
  have : (view A c = view A y) ↔ ∀ j ∈ A, c j = y j := by simp [view, funext_iff]
  simp only [this]

/-- A uniform pattern on `A` occurs in some row of `M` with probability `seen M A`. -/
theorem uniform_seen (M : Finset (I → Bool)) (A : Finset I) :
    ∑ c : I → Bool, (if view A c ∈ M.image (view A) then uniformVec (I → Bool) c else 0) =
      seen M A := by
  classical
  have split : ∀ c : I → Bool,
      (if view A c ∈ M.image (view A) then uniformVec (I → Bool) c else 0) =
      ∑ p ∈ M.image (view A), if view A c = p then uniformVec (I → Bool) c else 0 := by
    intro c
    rw [sum_ite_eq]
  simp_rw [split]
  rw [sum_comm, sum_congr rfl fun p _ => uniform_view A p, sum_const, nsmul_eq_mul, seen,
    mul_one_div]

/-- The rows of `M` all give 0 with probability `1 - γ * seen M A`. -/
theorem pattern_quiet {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (M : Finset (I → Bool)) (A : Finset I) :
    eventMass (patternLaw γ) {z | ∀ x ∈ M, patternTable A z x = false} = 1 - γ * seen M A := by
  classical
  have comp : {z : (I → Bool) × Bool | ∀ x ∈ M, patternTable A z x = false} =
      {z | z.2 = true ∧ view A z.1 ∈ M.image (view A)}ᶜ := by
    ext ⟨c, a⟩
    cases a <;> simp [patternTable]
  rw [comp, eventMass_compl_eq (isProbVec_patternLaw h0 h1), ← uniform_seen, eventMass_def,
    Fintype.sum_prod_type, mul_sum]
  congr 1
  refine sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_bool]
  by_cases hc : view A c ∈ M.image (view A)
  · simp only [Set.mem_ofPred_eq, true_and, Bool.false_eq_true, false_and, ite_false, add_zero, hc,
      ite_true, patternLaw, bernoulliVec]
    ring
  · simp only [Set.mem_ofPred_eq, true_and, Bool.false_eq_true, false_and, ite_false, add_zero, hc,
      mul_zero]

section Rows

variable {J : Type*} [DecidableEq J]

/-- The rows that a schedule reads on unit `j`. -/
def rowsOn (path : List (UnitQuery J I)) (j : J) : Finset (I → Bool) :=
  ((path.filter fun q => q.1 = j).map Prod.snd).toFinset

omit [DecidableEq I] in
theorem mem_rowsOn {path : List (UnitQuery J I)} {j : J} {x : I → Bool} :
    x ∈ rowsOn path j ↔ (j, x) ∈ path := by
  simp [rowsOn]

variable [Fintype J]

omit [DecidableEq I] in
/-- Reading a row twice on one unit gives no new row. -/
theorem sum_card_rowsOn_le (path : List (UnitQuery J I)) :
    ∑ j, #(rowsOn path j) ≤ path.length := by
  refine (sum_le_sum fun j _ => List.toFinset_card_le _).trans ?_
  simp only [List.length_map]
  induction path with
  | nil => simp
  | cons q path ih =>
    have (j : J) : ((q :: path).filter fun p => p.1 = j).length =
        (path.filter fun p => p.1 = j).length + if q.1 = j then 1 else 0 := by
      by_cases h : q.1 = j <;> simp [h]
    simp only [this, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, List.length_cons]
    omega

/-- A schedule grouped by units. All its answers are 0 with probability `∏ (1 - γ μ_j(A))`. -/
theorem schedule_quiet {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (path : List (UnitQuery J I))
    (A : Finset I) :
    eventMass (tensor fun _ : J => patternLaw γ)
      {z | ∀ q ∈ path, unitAnswers (patternTable A) z q = false} =
      ∏ j, (1 - γ * seen (rowsOn path j) A) := by
  have eq : {z : J → (I → Bool) × Bool | ∀ q ∈ path, unitAnswers (patternTable A) z q = false} =
      {z | ∀ j, z j ∈ {c | ∀ x ∈ rowsOn path j, patternTable A c x = false}} := by
    ext z
    simp only [Set.mem_ofPred_eq, mem_rowsOn, unitAnswers, Prod.forall]
  rw [eq, eventMass_tensor_pi]
  exact prod_congr rfl fun j _ => pattern_quiet h0 h1 _ _

end Rows

omit [DecidableEq I] in
/-- Every list of arrays that meets the target gives an upper bound for `arrayCost`. -/
theorem arrayCost_le_sum {r : ℕ} {γ δ : ℝ} {n : ℕ} (M : Fin n → Finset (I → Bool))
    (h : arrayMiss r γ M ≤ δ / (1 - δ)) : arrayCost I r γ δ ≤ ∑ j, #(M j) :=
  Nat.sInf_le ⟨n, M, rfl, h⟩

/-- **Grouped arrays are necessary.** Every procedure with error at most `δ` makes at least
`arrayCost I r γ δ` reads. -/
theorem arrayCost_le {r : ℕ} {γ δ : ℝ} {T : ℕ} (hr : 1 ≤ r) (hd : r ≤ Fintype.card I)
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hδ : δ < 1) (h : Recovers I Bool r γ δ T) :
    arrayCost I r γ δ ≤ T := by
  classical
  let N : ℝ := (Fintype.card I).choose r
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.choose_pos hd)
  obtain ⟨n, path, short, quiet⟩ := exists_schedule hδ h (univ.powersetCard r)
    (p := fun _ : Finset I => 1 / N) (F := patternTable) (w := fun _ => patternLaw γ) (S := id)
    (fun _ _ => by positivity)
    (by rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul, mul_one_div_cancel hN.ne'])
    (fun _ _ => isProbVec_patternLaw h0 h1) (fun A _ => parentSignal_patternTable A h0 h1)
    (fun A hA => (mem_powersetCard.mp hA).2.le)
    (fun A hA => card_pos.mp (by rw [id, (mem_powersetCard.mp hA).2]; omega))
  refine (arrayCost_le_sum (rowsOn path) ?_).trans ((sum_card_rowsOn_le path).trans short)
  refine (le_of_eq ?_).trans quiet
  rw [arrayMiss, sum_div]
  refine sum_congr rfl fun A _ => ?_
  rw [schedule_quiet h0 h1, one_div, mul_comm, div_eq_mul_inv]

/-! ### What the arrays cost -/

omit [Fintype I] [DecidableEq I] in
theorem seen_nonneg (M : Finset (I → Bool)) (A : Finset I) : 0 ≤ seen M A := by
  unfold seen
  positivity

omit [Fintype I] in
theorem seen_le_one (M : Finset (I → Bool)) (A : Finset I) : seen M A ≤ 1 := by
  rw [seen, div_le_one (by positivity)]
  have := card_le_univ (M.image (view A))
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at this
  exact_mod_cast this

omit [Fintype I] [DecidableEq I] in
/-- An array shows at most as many patterns as it has rows. -/
theorem seen_le (M : Finset (I → Bool)) (A : Finset I) : seen M A ≤ #M / 2 ^ #A :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr card_image_le) (by positivity)

/-- The full cube shows every pattern. -/
theorem seen_univ (A : Finset I) : seen (univ : Finset (I → Bool)) A = 1 := by
  rw [seen, image_univ_of_surjective (view_surjective A), card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_coe]
  push_cast
  exact div_self (by positivity)

/-- A union bound for a product of factors in `[0, 1]`. -/
theorem one_sub_sum_le_prod {J : Type*} [Fintype J] (x : J → ℝ) (h0 : ∀ j, 0 ≤ x j)
    (h1 : ∀ j, x j ≤ 1) : 1 - ∑ j, x j ≤ ∏ j, (1 - x j) := by
  classical
  suffices h : ∀ s : Finset J, 1 - ∑ j ∈ s, x j ≤ ∏ j ∈ s, (1 - x j) ∧
      ∏ j ∈ s, (1 - x j) ≤ 1 from (h univ).1
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [sum_insert hj, prod_insert hj]
    have p0 : 0 ≤ ∏ j ∈ s, (1 - x j) := prod_nonneg fun j _ => by linarith [h1 j]
    constructor <;> nlinarith [h0 j, h1 j, ih.1, ih.2, mul_nonneg (h0 j) p0]

section Bounds

variable {r : ℕ} {γ δ : ℝ} {J : Type*} [Fintype J]

omit [DecidableEq I] in
/-- A bound on every product bounds the average over the sets of `r` columns. -/
theorem le_arrayMiss (hd : r ≤ Fintype.card I) {u : ℝ} (M : J → Finset (I → Bool))
    (h : ∀ A : Finset I, #A = r → u ≤ ∏ j, (1 - γ * seen (M j) A)) : u ≤ arrayMiss r γ M := by
  have hN : (0 : ℝ) < (Fintype.card I).choose r := Nat.cast_pos.mpr (Nat.choose_pos hd)
  rw [arrayMiss, le_div_iff₀ hN]
  have := card_nsmul_le_sum (univ.powersetCard r) (fun A => ∏ j, (1 - γ * seen (M j) A)) u
    fun A hA => h A (mem_powersetCard.mp hA).2
  rw [card_powersetCard, card_univ, nsmul_eq_mul] at this
  linarith

omit [Fintype I] [DecidableEq I] in
theorem sum_seen_le (M : J → Finset (I → Bool)) {A : Finset I} (hA : #A = r) :
    ∑ j, seen (M j) A ≤ ((∑ j, #(M j) : ℕ) : ℝ) / 2 ^ r := by
  subst hA
  rw [Nat.cast_sum, sum_div]
  exact sum_le_sum fun j _ => seen_le _ _

/-- A union bound over the rows. -/
theorem arrays_union (hd : r ≤ Fintype.card I) {ρ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1)
    (M : J → Finset (I → Bool)) (h : arrayMiss r γ M ≤ ρ) :
    (1 - ρ) * 2 ^ r / γ ≤ (∑ j, #(M j) : ℕ) := by
  have : 1 - γ * (((∑ j, #(M j) : ℕ) : ℝ) / 2 ^ r) ≤ arrayMiss r γ M := by
    refine le_arrayMiss hd M fun A hA => ?_
    refine le_trans ?_ (one_sub_sum_le_prod (fun j => γ * seen (M j) A)
      (fun j => mul_nonneg h0.le (seen_nonneg _ _))
      (fun j => (mul_le_of_le_one_left (seen_nonneg _ _) h1).trans (seen_le_one _ _)))
    rw [← mul_sum]
    linarith [mul_le_mul_of_nonneg_left (sum_seen_le M hA) h0.le]
  have p : (0 : ℝ) < 2 ^ r := by positivity
  rw [div_le_iff₀ h0]
  have := this.trans h
  have e : γ * (((∑ j, #(M j) : ℕ) : ℝ) / 2 ^ r) * 2 ^ r = ((∑ j, #(M j) : ℕ) : ℝ) * γ := by
    field_simp
  nlinarith

/-- Concavity of `log (1 - γ t)` in `t`: spreading the rows over many units is best. -/
theorem arrays_rate (hd : r ≤ Fintype.card I) {ρ : ℝ} (h0 : 0 < γ) (h1 : γ < 1)
    (M : J → Finset (I → Bool)) (h : arrayMiss r γ M ≤ ρ) :
    2 ^ r * Real.log (1 / ρ) / -Real.log (1 - γ) ≤ (∑ j, #(M j) : ℕ) := by
  have g : 0 < 1 - γ := by linarith
  have : (1 - γ) ^ (((∑ j, #(M j) : ℕ) : ℝ) / 2 ^ r) ≤ arrayMiss r γ M := by
    refine le_arrayMiss hd M fun A hA => ?_
    calc (1 - γ) ^ (((∑ j, #(M j) : ℕ) : ℝ) / 2 ^ r)
        ≤ (1 - γ) ^ ∑ j, seen (M j) A :=
          Real.rpow_le_rpow_of_exponent_ge g (by linarith) (sum_seen_le M hA)
      _ = ∏ j, (1 - γ) ^ seen (M j) A := Real.rpow_sum_of_pos g _ _
      _ ≤ _ := prod_le_prod₀ (fun j _ => Real.rpow_nonneg g.le _) fun j _ => by
          have := rpow_one_add_le_one_add_mul_self (s := -γ) (by linarith)
            (seen_nonneg (M j) A) (seen_le_one (M j) A)
          rw [← sub_eq_add_neg] at this
          linarith
  have neg : 0 < -Real.log (1 - γ) := by linarith [Real.log_neg g (by linarith)]
  have p : (0 : ℝ) < 2 ^ r := by positivity
  have lg := Real.log_le_log (Real.rpow_pos_of_pos g _) (this.trans h)
  rw [Real.log_rpow g] at lg
  rw [div_le_iff₀ neg, one_div, Real.log_inv]
  have e : ((∑ j, #(M j) : ℕ) : ℝ) / 2 ^ r * Real.log (1 - γ) * 2 ^ r =
      ((∑ j, #(M j) : ℕ) : ℝ) * Real.log (1 - γ) := by field_simp
  nlinarith

/-- **The least number of rows is attained.** Repeating the full cube meets any target. -/
theorem exists_arrays (hd : r ≤ Fintype.card I) (h0 : 0 < γ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ (n : ℕ) (M : Fin n → Finset (I → Bool)), ∑ j, #(M j) = arrayCost I r γ δ ∧
      arrayMiss r γ M ≤ δ / (1 - δ) := by
  refine Nat.sInf_mem (s := {c | ∃ (n : ℕ) (M : Fin n → Finset (I → Bool)), ∑ j, #(M j) = c ∧
    arrayMiss r γ M ≤ δ / (1 - δ)}) ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ (sub_pos.mpr hδ1))
    (show 1 - γ < 1 by linarith)
  refine ⟨_, n, fun _ => univ, rfl, ?_⟩
  have hN : (0 : ℝ) < (Fintype.card I).choose r := Nat.cast_pos.mpr (Nat.choose_pos hd)
  simp only [arrayMiss, seen_univ, mul_one, prod_const, card_univ, Fintype.card_fin, sum_const,
    card_powersetCard, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ hN.ne']
  exact hn.le

/-- **The price of a hidden pattern.** With `ρ = δ / (1 - δ)` the least number of rows is at least
`(1 - ρ) 2^r / γ`, and at least `2^r log(1/ρ) / (-log(1 - γ))` if `γ < 1`. -/
theorem le_arrayCost (hd : r ≤ Fintype.card I) (h0 : 0 < γ) (h1 : γ ≤ 1) (hδ : 0 < δ)
    (hδ1 : δ < 1) :
    (1 - δ / (1 - δ)) * 2 ^ r / γ ≤ arrayCost I r γ δ ∧
      (γ < 1 → 2 ^ r * Real.log (1 / (δ / (1 - δ))) / -Real.log (1 - γ) ≤ arrayCost I r γ δ) := by
  obtain ⟨n, M, cost, miss⟩ := exists_arrays hd h0 hδ hδ1
  rw [← cost]
  exact ⟨arrays_union hd h0 h1 M miss,
    fun g => arrays_rate hd h0 g M miss⟩

end Bounds

end WhichStep.Parents
