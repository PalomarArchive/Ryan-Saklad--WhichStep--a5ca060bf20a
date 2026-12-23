module

public import WhichStep.Parents.ParentUnitLaws

/-! # The least number of reads for every law of the units

`Recovers` asks for a small error on every finite population. `RecoversEveryLaw` asks for it on
every probability space on which equal answers can be recognised. Both hold for the same numbers of
reads (`recoversEveryLaw_iff`). So the least number of reads is the same in both settings
(`leastReads_everyLaw`), and so are all its bounds. To recover a whole graph, search the parents of
each target on its own fresh units (`wholeGraph_everyLaw`).

A procedure for finite populations may use the answers in any way. To make it work for every law,
replace it by a procedure that only compares answers. This one numbers the distinct answers of a
unit in the order in which they appear. It passes the `i`-th one on to the old procedure under the
name `σ j i`, where `σ j` is a random permutation of the names for unit `j` (`relabel`). What the
old procedure then sees has the same law as a population with randomly permuted names
(`sum_relabel`). This is again a finite population, and it has the same functional parents.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset MeasureTheory Basic.Probability Basic.Sequence

universe u v w

/-! ### Passing the answers on under random names -/

section Relabel

variable {J X Y O : Type*} [DecidableEq J] [DecidableEq Y] {K : ℕ}

/-- The distinct answers of each unit in the order of their first appearance, after one more answer
`c` of unit `j`. -/
def record (L : J → List Y) (j : J) (c : Y) : J → List Y :=
  if c ∈ L j then L else Function.update L j (L j ++ [c])

theorem record_of_mem {L : J → List Y} {j : J} {c : Y} (h : c ∈ L j) : record L j c = L :=
  ite_eq_left h

theorem record_self {L : J → List Y} {j : J} {c : Y} (h : c ∉ L j) :
    record L j c j = L j ++ [c] := by
  rw [record, ite_eq_right h, Function.update_self]

theorem record_of_ne {L : J → List Y} {i j : J} (h : i ≠ j) (c : Y) : record L j c i = L i := by
  unfold record
  split_ifs
  · rfl
  · exact Function.update_of_ne h _ _

/-- Run a tree for answers in `Fin K` on units with answers in `Y`. The `i`-th distinct answer of
unit `j` is passed on under the name `σ j i`. The list `L j` contains the distinct answers so
far. -/
def relabel [NeZero K] (σ : J → Equiv.Perm (Fin K)) :
    QueryTree (J × X) (Fin K) O → (J → List Y) → QueryTree (J × X) Y O
  | .done o, _ => .done o
  | .ask q next, L => .ask q fun c =>
      relabel σ (next (σ q.1 (Fin.ofNat K ((record L q.1 c q.1).idxOf c)))) (record L q.1 c)

/-- The table `g` gives names to the answers in the table `f`. Two answers of a unit are equal if
and only if their names are. The name of an answer in the list `L j` is its position there. All
other answers have later names. -/
structure Names (f : J × X → Y) (L : J → List Y) (g : J × X → Fin K) : Prop where
  same : ∀ j x x', f (j, x) = f (j, x') ↔ g (j, x) = g (j, x')
  index : ∀ j x, (L j).idxOf (f (j, x)) = min (g (j, x) : ℕ) (L j).length

variable {f : J × X → Y} {L : J → List Y} {g : J × X → Fin K}

omit [DecidableEq J] in
theorem Names.mem_iff (h : Names f L g) (j : J) (x : X) :
    f (j, x) ∈ L j ↔ (g (j, x) : ℕ) < (L j).length := by
  rw [← List.idxOf_lt_length_iff, h.index]
  omega

/-- The position of an answer after it has been recorded. -/
theorem Names.position (h : Names f L g) (j : J) (x : X) :
    (record L j (f (j, x)) j).idxOf (f (j, x)) = min (g (j, x) : ℕ) (L j).length := by
  by_cases mem : f (j, x) ∈ L j
  · rw [record_of_mem mem, h.index]
  · have := (h.mem_iff j x).not.mp mem
    rw [record_self mem, List.idxOf_append_of_notMem mem, List.idxOf_cons_self]
    omega

/-- The number of recorded answers after one more read. -/
theorem Names.length_record (h : Names f L g) (j : J) (x : X) (i : J) :
    (record L j (f (j, x)) i).length =
      if i = j ∧ (L j).length ≤ g (j, x) then (L i).length + 1 else (L i).length := by
  by_cases mem : f (j, x) ∈ L j
  · have := (h.mem_iff j x).mp mem
    rw [record_of_mem mem, ite_eq_right (by omega)]
  · have := (h.mem_iff j x).not.mp mem
    by_cases e : i = j
    · subst e
      rw [record_self mem, ite_eq_left ⟨rfl, by omega⟩, List.length_append, List.length_singleton]
    · rw [record_of_ne e, ite_eq_right fun h => e h.1]

/-- After a read of unit `j` at `x` the names of this unit are changed by a transposition. Then the
name of the new answer is its position in the list. The names of the earlier answers stay. -/
theorem Names.step (h : Names f L g) (j : J) (x : X) {i : Fin K}
    (hi : (i : ℕ) = min (g (j, x) : ℕ) (L j).length) :
    (∀ m : Fin K, (m : ℕ) < (L j).length → Equiv.swap i (g (j, x)) m = m) ∧
    Names f (record L j (f (j, x))) fun q =>
      if q.1 = j then Equiv.swap i (g (j, x)) (g q) else g q := by
  by_cases mem : f (j, x) ∈ L j
  · have lt := (h.mem_iff j x).mp mem
    have eq : i = g (j, x) := Fin.ext (by omega)
    subst eq
    refine ⟨fun m _ => by simp, ?_⟩
    rw [record_of_mem mem]
    simpa using h
  · have ge := (h.mem_iff j x).not.mp mem
    have eq : (i : ℕ) = (L j).length := by omega
    have fixed (m : Fin K) (hm : (m : ℕ) < (L j).length) : Equiv.swap i (g (j, x)) m = m :=
      Equiv.swap_apply_of_ne_of_ne (by rintro rfl; omega) (by rintro rfl; omega)
    refine ⟨fixed, ⟨fun k y y' => ?_, fun k y => ?_⟩⟩
    · by_cases e : k = j
      · simpa [e] using h.same j y y'
      · simpa [e] using h.same k y y'
    · by_cases e : k = j
      · subst e
        simp only [↓reduceIte, record_self mem, List.length_append, List.length_singleton]
        by_cases old : f (k, y) ∈ L k
        · have lt := (h.mem_iff k y).mp old
          rw [List.idxOf_append_of_mem old, h.index, fixed _ lt]
          omega
        · have ge' := (h.mem_iff k y).not.mp old
          rw [List.idxOf_append_of_notMem old]
          by_cases new : f (k, x) = f (k, y)
          · rw [← (h.same k x y).mp new, Equiv.swap_apply_right, new, List.idxOf_cons_self]
            omega
          · have ne : g (k, x) ≠ g (k, y) := (h.same k x y).not.mp new
            have ne' : (g (k, x) : ℕ) ≠ g (k, y) := fun h => ne (Fin.ext h)
            rw [List.idxOf_cons_ne _ new, List.idxOf_nil]
            by_cases first : g (k, y) = i
            · rw [first, Equiv.swap_apply_left]
              have : (g (k, y) : ℕ) = i := congrArg _ first
              omega
            · rw [Equiv.swap_apply_of_ne_of_ne first ne.symm]
              have : (g (k, y) : ℕ) ≠ i := fun h => first (Fin.ext h)
              omega
      · simp only [ite_eq_right e, record_of_ne e]
        exact h.index k y

variable [NeZero K]

/-- The run of the new tree depends only on the names of the answers. -/
theorem run_relabel_congr (σ : J → Equiv.Perm (Fin K)) (t : QueryTree (J × X) (Fin K) O)
    {f' : J × X → Y} {L' : J → List Y} (h : Names f L g) (h' : Names f' L' g)
    (len : ∀ j, (L j).length = (L' j).length) :
    (relabel σ t L).run f = (relabel σ t L').run f' := by
  induction t generalizing L L' g with
  | done => rfl
  | ask q next ih =>
    obtain ⟨j, x⟩ := q
    simp only [relabel, QueryTree.run_ask]
    rw [h.position, h'.position, len j]
    have lt : min (g (j, x) : ℕ) (L' j).length < K := (min_le_left _ _).trans_lt (g (j, x)).2
    have val : ((Fin.ofNat K (min (g (j, x) : ℕ) (L' j).length) : Fin K) : ℕ) =
        min (g (j, x) : ℕ) (L' j).length := Nat.mod_eq_of_lt lt
    refine ih _ (h.step j x (val.trans (by rw [len j]))).2 (h'.step j x val).2 fun i => ?_
    rw [h.length_record, h'.length_record, len i, len j]

variable [Fintype J]

/-- **Lazy names have the same law as names that are fixed in advance.** Average over all families
of permutations. The new tree gives the names one by one in the order of the reads. This gives the
same average as the old tree on the table with permuted names. The weight `W` may depend on the
names that were already given. -/
theorem sum_relabel (t : QueryTree (J × X) (Fin K) O) (h : Names f L g)
    {W : (J → Equiv.Perm (Fin K)) → ℝ}
    (det : ∀ σ σ', (∀ j (m : Fin K), (m : ℕ) < (L j).length → σ j m = σ' j m) → W σ = W σ')
    (φ : List (J × X) → O → ℝ) :
    ∑ σ, W σ * φ ((relabel σ t L).queries f) ((relabel σ t L).run f) =
      ∑ σ, W σ * φ (t.queries fun q => σ q.1 (g q)) (t.run fun q => σ q.1 (g q)) := by
  induction t generalizing L g W φ with
  | done => rfl
  | ask q next ih =>
    obtain ⟨j, x⟩ := q
    let i : Fin K := Fin.ofNat K ((record L j (f (j, x)) j).idxOf (f (j, x)))
    have hi : (i : ℕ) = min (g (j, x) : ℕ) (L j).length := by
      have lt : min (g (j, x) : ℕ) (L j).length < K := (min_le_left _ _).trans_lt (g (j, x)).2
      change _ % K = _
      rw [h.position, Nat.mod_eq_of_lt lt]
    obtain ⟨fixed, names⟩ := h.step j x hi
    let τ : J → Equiv.Perm (Fin K) := Function.update 1 j (Equiv.swap i (g (j, x)))
    have undo (σ : J → Equiv.Perm (Fin K)) (q : J × X) :
        (σ * τ) q.1 (if q.1 = j then Equiv.swap i (g (j, x)) (g q) else g q) = σ q.1 (g q) := by
      by_cases e : q.1 = j
      · simp [τ, e]
      · simp [τ, e]
    have split (ψ : Fin K → (J → Equiv.Perm (Fin K)) → ℝ) (a : (J → Equiv.Perm (Fin K)) → Fin K) :
        ∑ σ, W σ * ψ (a σ) σ = ∑ l, ∑ σ, (if a σ = l then W σ else 0) * ψ l σ := by
      rw [sum_comm]
      exact sum_congr rfl fun σ _ => by simp
    have lhs := split (fun l σ =>
      φ ((j, x) :: (relabel σ (next l) (record L j (f (j, x)))).queries f)
        ((relabel σ (next l) (record L j (f (j, x)))).run f)) fun σ => σ j i
    have rhs := split (fun l σ => φ ((j, x) :: (next l).queries fun q => σ q.1 (g q))
      ((next l).run fun q => σ q.1 (g q))) fun σ => σ j (g (j, x))
    refine lhs.trans (Eq.trans (sum_congr rfl fun l _ => ?_) rhs.symm)
    refine (ih l names (W := fun σ => if σ j i = l then W σ else 0) (fun σ σ' same => ?_)
      fun qs o => φ ((j, x) :: qs) o).trans ?_
    · have more (k : J) : (L k).length ≤ (record L j (f (j, x)) k).length := by
        rw [h.length_record]
        split_ifs <;> omega
      have now : (i : ℕ) < (record L j (f (j, x)) j).length := by
        rw [h.length_record, hi]
        simp only [true_and]
        split_ifs <;> omega
      rw [same j i now, det σ σ' fun k m hm => same k m (hm.trans_le (more k))]
    · rw [← Equiv.sum_comp (Equiv.mulRight τ)]
      refine sum_congr rfl fun σ _ => ?_
      have label : (σ * τ) j i = σ j (g (j, x)) := by simp [τ]
      have weight : W (σ * τ) = W σ := det _ _ fun k m hm => by
        by_cases e : k = j
        · subst e
          simp [τ, fixed m hm]
        · simp [τ, e]
      simp only [Equiv.coe_mulRight, undo, label, weight]

/-- The new tree makes at most as many reads as the old one. -/
theorem depth_relabel_le {T : ℕ} (t : QueryTree (J × X) (Fin K) O) (h : Names f L g)
    (cost : ∀ answers, t.depth answers ≤ T) (σ : J → Equiv.Perm (Fin K)) :
    (relabel σ t L).depth f ≤ T := by
  have sum := sum_relabel t h (W := fun _ => 1) (fun _ _ _ => rfl)
    fun qs _ => if qs.length ≤ T then 0 else 1
  have zero : ∀ σ : J → Equiv.Perm (Fin K),
      (t.queries fun q => σ q.1 (g q)).length ≤ T := fun σ => cost _
  simp only [zero, ↓reduceIte, mul_zero, sum_const_zero, one_mul] at sum
  have each := (sum_eq_zero_iff_of_nonneg fun σ _ => by split_ifs <;> norm_num).mp sum σ
    (mem_univ σ)
  by_contra more
  have : ¬ ((relabel σ t L).queries f).length ≤ T := more
  simp [this] at each

end Relabel

/-! ### Procedures for every law -/

section Procedures

variable {I : Type u} [Fintype I] [DecidableEq I] {Y : Type v} {r : ℕ} {γ δ : ℝ} {T : ℕ}

/-- A finite population is a population with a law. So a procedure for every law also works for all
finite populations, and every lower bound for finite populations holds for it. -/
theorem RecoversEveryLaw.recovers (h : RecoversEveryLaw.{u, v, w} I Y r γ δ T) (pos : 0 < γ) :
    Recovers I Y r γ δ T := by
  classical
  obtain ⟨n, m, μ, tree, hμ, cost, err⟩ := h
  refine ⟨n, m, μ, tree, hμ, cost, fun {U} _ F w S law signal size => ?_⟩
  let e : ULift.{w} U ≃ U := Equiv.ulift
  let _ : MeasurableSpace (ULift.{w} U) := ⊤
  have law' : IsProbVec (w ∘ e) := law.comp_equiv e
  have signal' := signal.comp_equiv e
  have mass (i : I) : (toMeasure (w ∘ e) law').real {ω | Pivotal ((F ∘ e) ω) i} =
      ∑ ω, if Pivotal ((F ∘ e) ω) i then (w ∘ e) ω else 0 := toMeasure_real_setOf law' _
  have pop : ParentLaw (toMeasure (w ∘ e) law') (F ∘ e) S γ := by
    refine ⟨fun _ _ => trivial, fun i => ⟨fun hi => ?_, fun hi => ?_⟩, fun i hi => ?_⟩
    · have : 0 < (toMeasure (w ∘ e) law').real {ω | Pivotal ((F ∘ e) ω) i} :=
        pos.trans_le ((signal'.2 i hi).trans (mass i).ge)
      exact (ENNReal.toReal_pos_iff.mp this).1
    · have : 0 < (toMeasure (w ∘ e) law').real {ω | Pivotal ((F ∘ e) ω) i} :=
        ENNReal.toReal_pos hi.ne' (measure_ne_top _ _)
      rw [mass] at this
      obtain ⟨ω, -, hω⟩ := exists_ne_zero_of_sum_ne_zero this.ne'
      by_cases piv : Pivotal ((F ∘ e) ω) i
      · rw [ite_eq_left piv] at hω
        exact (mem_iff_pivotal law' signal' pos i).mpr
          ⟨ω, lt_of_le_of_ne (law'.nonneg ω) hω.symm, piv⟩
      · exact absurd (ite_eq_right piv) hω
    · rw [mass]
      exact signal'.2 i hi
  refine (le_of_eq ?_).trans (err (toMeasure (w ∘ e) law') pop size).2
  refine sum_congr rfl fun k _ => ?_
  rw [← treeError_comp_equiv (tree k) e, treeError, ← toMeasure_tensor fun _ => law',
    toMeasure_real]

/-- The step from finite populations to every law, for answers that can be named by `K` names. -/
theorem recoversEveryLaw_of_fin {K : ℕ} [NeZero K] (h : Recovers I (Fin K) r γ δ T)
    (few : ∀ f : (I → Bool) → Y, ∃ g : (I → Bool) → Fin K, SamePattern f g) :
    RecoversEveryLaw.{u, v, w} I Y r γ δ T := by
  classical
  obtain ⟨n, m, μ, tree, hμ, cost, err⟩ := h
  let Perms := Fin n → Equiv.Perm (Fin K)
  let N : Perms → ℝ := tensor fun _ => uniformVec (Equiv.Perm (Fin K))
  have hN : IsProbVec N := isProbVec_tensor fun _ => isProbVec_uniformVec
  let new (s : Fin m × Perms) : QueryTree (UnitQuery (Fin n) I) Y (Finset I) :=
    relabel s.2 (tree s.1) fun _ => []
  let law (s : Fin m × Perms) : ℝ := μ s.1 * N s.2
  have hlaw : IsProbVec law := isProbVec_mul_prod hμ hN
  have start {f : UnitQuery (Fin n) I → Y} {g : UnitQuery (Fin n) I → Fin K}
      (same : ∀ j, SamePattern (fun x => f (j, x)) fun x => g (j, x)) :
      Names f (fun _ => []) g := ⟨fun j => same j, fun _ _ => by simp⟩
  have named (f : UnitQuery (Fin n) I → Y) : ∃ g : UnitQuery (Fin n) I → Fin K,
      ∀ j, SamePattern (fun x => f (j, x)) fun x => g (j, x) := by
    choose g hg using fun j => few fun x => f (j, x)
    exact ⟨fun q => g q.1 q.2, hg⟩
  have cmp (s : Fin m × Perms) : ComparesOnly (new s) := fun f f' same => by
    obtain ⟨g, hg⟩ := named f
    exact run_relabel_congr s.2 (tree s.1) (start hg)
      (start fun j x x' => (same j x x').symm.trans (hg j x x')) fun _ => rfl
  let e := Fintype.equivFin (Fin m × Perms)
  refine ⟨n, _, law ∘ e.symm, new ∘ e.symm, hlaw.comp_equiv e.symm, fun k answers => ?_,
    fun {Ω} _ P _ F S pop size => ?_⟩
  · obtain ⟨g, hg⟩ := named answers
    exact depth_relabel_le _ (start hg) (cost _) _
  obtain ⟨M, G, q, hq, signal, eq⟩ := pop.exists_finite
  refine ⟨fun k A => (eq _ (cmp _)).1 A, ?_⟩
  -- the finite population with randomly permuted names
  choose g hg using fun u => few (G u)
  let F' (u : Fin M × Equiv.Perm (Fin K)) (x : I → Bool) : Fin K := u.2 (g u.1 x)
  let w' (u : Fin M × Equiv.Perm (Fin K)) : ℝ := q u.1 * uniformVec (Equiv.Perm (Fin K)) u.2
  have hw' : IsProbVec w' := isProbVec_mul_prod hq isProbVec_uniformVec
  have same (u : Fin M × Equiv.Perm (Fin K)) : SamePattern (G u.1) (F' u) := fun x x' =>
    (hg u.1 x x').trans u.2.injective.eq_iff.symm
  have signal' : ParentSignal F' w' S γ := by
    refine ⟨fun u hu => ((same u).dependsOn _).mp (signal.1 u.1 ?_), fun i hi =>
      (signal.2 i hi).trans (le_of_eq ?_)⟩
    · exact pos_of_mul_pos_left hu (isProbVec_uniformVec.nonneg u.2)
    · rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun u _ => ?_
      have : ∀ π : Equiv.Perm (Fin K), Pivotal (F' (u, π)) i ↔ Pivotal (G u) i :=
        fun π => ((same (u, π)).pivotal i).symm
      simp only [this, w']
      split_ifs
      · rw [← mul_sum, isProbVec_uniformVec.sum_eq_one, mul_one]
      · simp
  have key (k : Fin m) : ∑ σ, N σ * treeError (new (k, σ)) G q S = treeError (tree k) F' w' S := by
    simp_rw [treeError_eq_sum, mul_sum]
    rw [sum_comm, ← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin M)
      fun _ => Equiv.Perm (Fin K)).symm.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun z _ => ?_
    have names : Names (unitAnswers G z) (fun _ => []) fun q => g (z q.1) q.2 :=
      start fun j => hg (z j)
    have lazy := sum_relabel (tree k) names (W := N) (fun _ _ _ => rfl)
      fun _ o => if o = S then 0 else 1
    calc ∑ σ, N σ * (tensor (fun _ => q) z *
          if (new (k, σ)).run (unitAnswers G z) = S then 0 else 1)
        = tensor (fun _ => q) z *
            ∑ σ, N σ * if (new (k, σ)).run (unitAnswers G z) = S then 0 else 1 := by
          rw [mul_sum]
          exact sum_congr rfl fun σ _ => mul_left_comm _ _ _
      _ = tensor (fun _ => q) z * ∑ σ, N σ *
            if (tree k).run (fun q => σ q.1 (g (z q.1) q.2)) = S then 0 else 1 :=
          congrArg _ lazy
      _ = _ := by
          rw [mul_sum]
          refine sum_congr rfl fun σ _ => ?_
          rw [← mul_assoc]
          refine congrArg₂ (· * ·) ?_ rfl
          exact prod_mul_distrib.symm
  have total : ∑ i, (law ∘ e.symm) i * (Measure.pi fun _ : Fin n => P).real
      {z | ((new ∘ e.symm) i).run (unitAnswers F z) ≠ S} =
        ∑ k, μ k * treeError (tree k) F' w' S := by
    calc _ = ∑ i, (fun s => law s * treeError (new s) G q S) (e.symm i) :=
          sum_congr rfl fun i _ => congrArg _ (eq _ (cmp (e.symm i))).2
      _ = ∑ s, law s * treeError (new s) G q S :=
          Equiv.sum_comp e.symm fun s => law s * treeError (new s) G q S
      _ = ∑ k, μ k * ∑ σ, N σ * treeError (new (k, σ)) G q S := by
          rw [Fintype.sum_prod_type]
          simp_rw [mul_sum, law, mul_assoc]
      _ = _ := sum_congr rfl fun k _ => by rw [key]
  rw [total]
  exact err hw' signal' size

/-- **Every procedure for finite populations can be made to work for every law**, with the same
number of reads and the same error. -/
theorem Recovers.everyLaw (h : Recovers I Y r γ δ T) : RecoversEveryLaw.{u, v, w} I Y r γ δ T := by
  classical
  rcases isEmpty_or_nonempty Y with none | some
  · -- without answers there are no populations
    obtain ⟨n, m, μ, tree, hμ, cost, -⟩ := h
    refine ⟨n, m, μ, tree, hμ, cost, fun {Ω} _ P _ F S _ _ => ?_⟩
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure P
    exact none.elim (F ω fun _ => false)
  rcases finite_or_infinite Y with fin | inf
  · have := Fintype.ofFinite Y
    have : NeZero (Fintype.card Y) := ⟨Fintype.card_ne_zero⟩
    let e := Fintype.equivFin Y
    exact recoversEveryLaw_of_fin (h.comapAnswer e.symm.injective)
      fun f => ⟨fun x => e (f x), fun x x' => e.injective.eq_iff.symm⟩
  · -- a unit has at most as many answers as there are settings
    have : NeZero (Fintype.card (I → Bool)) := ⟨Fintype.card_ne_zero⟩
    let e := Fintype.equivFin (I → Bool)
    refine recoversEveryLaw_of_fin
      (h.comapAnswer ((Infinite.natEmbedding Y).injective.comp Fin.val_injective))
      fun f => ⟨fun x => e (Function.invFun f (f x)), fun x x' => ?_⟩
    rw [e.injective.eq_iff]
    refine ⟨fun eq => by rw [eq], fun eq => ?_⟩
    have back (x : I → Bool) : f (Function.invFun f (f x)) = f x := Function.invFun_eq ⟨x, rfl⟩
    rw [← back x, eq, back]

/-- **Finite populations lose nothing.** The same numbers of reads suffice for all finite
populations and for all laws of the units. -/
theorem recoversEveryLaw_iff (pos : 0 < γ) :
    RecoversEveryLaw.{u, v, w} I Y r γ δ T ↔ Recovers I Y r γ δ T :=
  ⟨fun h => h.recovers pos, fun h => h.everyLaw⟩

/-- **Finite populations suffice.** -/
theorem finitePopulationsSuffice : FinitePopulationsSuffice.{u, v, w} :=
  fun _ _ _ _ _ _ _ _ pos => recoversEveryLaw_iff pos

/-- **The least number of reads for all laws of the units is `leastReads`.** So every bound for
`leastReads` holds for populations on arbitrary probability spaces. -/
theorem leastReads_everyLaw (pos : 0 < γ) :
    sInf {T | RecoversEveryLaw.{u, v, w} I Y r γ δ T} = leastReads I Y r γ δ :=
  congrArg sInf (Set.ext fun _ => recoversEveryLaw_iff pos)

/-- **A whole graph under any law.** Suppose that the parents of each target `j` can be found with
at most `T j` reads and error at most `δ j` for every law of the units. Run these searches with
separate seeds and on separate fresh units. Then all sets are right with probability at least
`1 - ∑ δ j`, and the total number of reads is at most `∑ T j`. The targets belong to one system: the
unit `ω` determines the answers `F j ω` of all targets. -/
theorem wholeGraph_everyLaw {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type u}
    [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {Y : J → Type v} {r T : J → ℕ} {γ δ : J → ℝ}
    (each : ∀ j, RecoversEveryLaw.{u, v, w} (I j) (Y j) (r j) (γ j) (δ j) (T j)) :
    ∃ (n m : J → ℕ) (μ : ∀ j, Fin (m j) → ℝ)
      (tree : ∀ j, Fin (m j) → QueryTree (UnitQuery (Fin (n j)) (I j)) (Y j) (Finset (I j))),
      (∀ j, IsProbVec (μ j)) ∧
      (∀ (k : ∀ j, Fin (m j)) (answers : ∀ j, UnitQuery (Fin (n j)) (I j) → Y j),
        ∑ j, (tree j (k j)).depth (answers j) ≤ ∑ j, T j) ∧
      ∀ {Ω : Type w} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {F : ∀ j, Ω → (I j → Bool) → Y j} {S : ∀ j, Finset (I j)},
        (∀ j, ParentLaw P (F j) (S j) (γ j)) → (∀ j, #(S j) ≤ r j) →
        ∑ k, tensor μ k * (Measure.pi fun j => Measure.pi fun _ : Fin (n j) => P).real
          {z | ∃ j, (tree j (k j)).run (unitAnswers (F j) (z j)) ≠ S j} ≤ ∑ j, δ j := by
  choose n m μ tree hμ cost err using each
  refine ⟨n, m, μ, tree, hμ, fun k answers => sum_le_sum fun j _ => cost j _ _, ?_⟩
  intro Ω _ P _ F S pop size
  let bad (j : J) (a : Fin (m j)) : Set (Fin (n j) → Ω) :=
    {z | (tree j a).run (unitAnswers (F j) z) ≠ S j}
  have meas (j : J) (a : Fin (m j)) : MeasurableSet (bad j a) :=
    ((err j P (pop j) (size j)).1 a (S j)).compl
  let e (j : J) (a : Fin (m j)) : ℝ := (Measure.pi fun _ : Fin (n j) => P).real (bad j a)
  have union (k : ∀ j, Fin (m j)) :
      (Measure.pi fun j => Measure.pi fun _ : Fin (n j) => P).real
        {z | ∃ j, (tree j (k j)).run (unitAnswers (F j) (z j)) ≠ S j} ≤ ∑ j, e j (k j) := by
    have eq : {z : ∀ j, Fin (n j) → Ω | ∃ j, (tree j (k j)).run (unitAnswers (F j) (z j)) ≠ S j} =
        ⋃ j, Function.eval j ⁻¹' bad j (k j) := by
      ext z
      simp [bad]
    rw [eq]
    refine (measureReal_iUnion_fintype_le _).trans (sum_le_sum fun j _ => le_of_eq ?_)
    have eval := measurePreserving_eval (fun j => Measure.pi fun _ : Fin (n j) => P) j
    exact eval.measureReal_preimage (meas j (k j)).nullMeasurableSet
  have marginal (j : J) : ∑ k, tensor μ k * e j (k j) = ∑ a, μ j a * e j a := by
    have h := pushMass_integral (fun k : ∀ j, Fin (m j) => k j) (tensor μ) (e j)
    rw [← h, pushMass_eval_tensor_of_normalized μ j fun i _ => (hμ i).sum_eq_one]
  calc _ ≤ ∑ k, tensor μ k * ∑ j, e j (k j) :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (union k) ((isProbVec_tensor hμ).nonneg k)
    _ = ∑ j, ∑ a, μ j a * e j a := by
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => marginal j
    _ ≤ ∑ j, δ j := sum_le_sum fun j _ => (err j P (pop j) (size j)).2

end Procedures

end WhichStep.Parents
