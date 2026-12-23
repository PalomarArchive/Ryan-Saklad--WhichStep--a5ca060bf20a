module

public import WhichStep.Parents.ParentArrayLists
public import WhichStep.Parents.ParentArrayPass
public import WhichStep.Parents.ParentExceptions
public import WhichStep.Parents.ParentProbes

/-! # One list of arrays as a stage of the search

The stage draws a uniform permutation of the columns, uniform flips for each array and `L` random
sets of inputs. It reads each array on its own fresh unit. Then it explains every open pair of rows
(`explain`): bisection finds an input that is responsible, and `L` probes from each of the two
settings look for more parents on the same unit. The stage costs the rows of the list and at most
`b + 2L` reads for each new parent (`costs_arrayStage`).

Let one list miss a given parent with probability at most `q`. Two bounds describe the progress.

* `mean_missing_le`: the expected number of missing parents shrinks by the factor `q`. Here no
  probes are needed.
* `mean_crowded_le`: after one list few parents are missing, unless the list shows none of them, one
  of its units has many exceptions, or the probes fail to isolate some parent. This does not lose a
  factor for the number of missing parents.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset Basic.Decision Basic.Probability Basic.Sequence

universe u v w

/-! ### Explaining one open pair -/

section Explain

variable {I : Type u} [Fintype I] [DecidableEq I] {Y : Type v} [DecidableEq Y]

/-- Two settings `x` and `y` with the labels `a` and `a'` agree on the known inputs. Find an input
that is responsible by bisection. Then probe from both settings. -/
noncomputable def explain (r b : ℕ) (Ds : List (Finset I)) (a a' : Y) (x y : I → Bool)
    (R : Finset I) : QueryTree (I → Bool) Y (Finset I) :=
  (locate R a b (univ.filter fun i => x i ≠ y i) x y).bind fun R₁ =>
    (probeAll r b a x Ds R₁).bind (probeAll r b a' y Ds)

variable {f : (I → Bool) → Y} {r b : ℕ} {Ds : List (Finset I)} {x y : I → Bool} {R S : Finset I}

/-- The search finds an input on which the two settings differ. It pays at most `b` reads for each
new input and one read for each probe. -/
theorem grows_explain (bits : Fintype.card I ≤ 2 ^ b) (agree : ∀ i ∈ R, x i = y i)
    (ne : f x ≠ f y) (room : #R < r) :
    Grows f r b (2 * Ds.length) R (explain r b Ds (f x) (f y) x y R) ∧
      ∃ i ∈ (explain r b Ds (f x) (f y) x y R).run f, x i ≠ y i := by
  obtain ⟨h, i, hi, -, out⟩ := grows_locate (f := f) (R := R) (a := f x)
    (M := univ.filter fun i => x i ≠ y i) (x := x) (y := y) ((card_le_univ _).trans bits)
    (fun i hi => by simpa using hi) rfl ne.symm
    (disjoint_left.mpr fun i hi hR => (mem_filter.mp hi).2 (agree i hR)) room
  have h₁ := grows_probeAll (a := f x) bits rfl Ds h.card_le
  have h₂ := grows_probeAll (a := f y) bits rfl Ds h₁.card_le
  have all := h.bind (g := fun R₁ => (probeAll r b (f x) x Ds R₁).bind (probeAll r b (f y) y Ds))
    (h₁.bind h₂)
  refine ⟨all.mono le_rfl (by omega), i, ?_, (mem_filter.mp hi).2⟩
  rw [explain, QueryTree.run_bind]
  exact (h₁.bind h₂).subset (by rw [out]; exact mem_insert_self _ _)

/-- If each parent is isolated by some probe, all parents that are sensitive at one of the two
settings are found. -/
theorem explain_finds (bits : Fintype.card I ≤ 2 ^ b) (dep : DependsOn f (S : Set I))
    (size : #S ≤ r) (known : R ⊆ S) (agree : ∀ i ∈ R, x i = y i) (ne : f x ≠ f y)
    (room : #R < r) (alone : ∀ i ∈ S, ∃ D ∈ Ds, D ∩ S = {i}) {i : I} (parent : i ∈ S)
    (sens : i ∈ sensitive f x ∨ i ∈ sensitive f y) :
    i ∈ (explain r b Ds (f x) (f y) x y R).run f := by
  obtain ⟨h, -⟩ := grows_locate (f := f) (R := R) (a := f x)
    (M := univ.filter fun i => x i ≠ y i) (x := x) (y := y) ((card_le_univ _).trans bits)
    (fun i hi => by simpa using hi) rfl ne.symm
    (disjoint_left.mpr fun i hi hR => (mem_filter.mp hi).2 (agree i hR)) room
  have h₁ := grows_probeAll (a := f x) bits rfl Ds h.card_le
  have h₂ := grows_probeAll (a := f y) bits rfl Ds h₁.card_le
  have s := h.sound dep known
  have s₁ := h₁.sound dep s
  have iso : ∃ D ∈ Ds, D ∩ (S \ ∅) = {i} := by simpa using alone i parent
  rw [explain, QueryTree.run_bind, QueryTree.run_bind]
  rcases sens with sens | sens
  · exact h₂.subset (probeAll_finds bits rfl dep size parent (mem_filter.mp sens).2 iso
      (empty_subset _) s)
  · exact probeAll_finds bits rfl dep size parent (mem_filter.mp sens).2 iso (empty_subset _) s₁

end Explain

/-! ### The stage for one list -/

section Stage

variable {I : Type u} [Fintype I] [DecidableEq I] {Y : Type v} [DecidableEq Y] [Nonempty Y]

/-- The step of the pass: explain the open pair `p` on its unit. -/
noncomputable def explainStep {J : Type*} (r b : ℕ) (Ds : List (Finset I))
    (known : UnitQuery J I → Y) (p : RowPair J I) (R : Finset I) :
    QueryTree (UnitQuery J I) Y (Finset I) :=
  (explain r b Ds (known (p.1, p.2.1)) (known (p.1, p.2.2)) p.2.1 p.2.2 R).mapQuery
    fun x => (p.1, x)

/-- The rows that are read: arrays with enough rows, placed by a permutation and flipped. -/
def placed (r : ℕ) {n : ℕ} (M : Fin n → Finset (I → Bool)) (π : Equiv.Perm I)
    (v : Fin n → I → Bool) (j : Fin n) : Finset (I → Bool) :=
  (keepLarge r M j).image (place π (v j))

/-- The random seed of one list: a permutation of the columns, one vector of flips for each array
and `L` random sets for the probes. -/
abbrev ArraySeed (I : Type u) (n L : ℕ) : Type u :=
  Equiv.Perm I × (Fin n → I → Bool) × (Fin L → I → Bool)

/-- The search on one list for a fixed seed. Read all rows. Then explain every pair of rows on the
same unit that agree on the known inputs and have different answers. -/
noncomputable def arrayTree (Y : Type v) [DecidableEq Y] [Nonempty Y] (r b : ℕ) {L n : ℕ}
    (M : Fin n → Finset (I → Bool)) (k : ArraySeed I n L) (R : Finset I) :
    QueryTree (UnitQuery (Fin n) I) Y (Finset I) :=
  readArrays r (explainStep r b (List.ofFn fun l => chosen (k.2.2 l))) (placed r M k.1 k.2.1) R

/-- The permutation and the flips are uniform, the random sets for the probes are independent. -/
noncomputable def seedLaw (r n L : ℕ) (k : ArraySeed I n L) : ℝ :=
  uniformVec (Equiv.Perm I) k.1 *
    (uniformVec (Fin n → I → Bool) k.2.1 * tensor (fun _ : Fin L => probeLaw I r) k.2.2)

theorem isProbVec_seedLaw (r n L : ℕ) : IsProbVec (seedLaw (I := I) r n L) :=
  isProbVec_mul_prod isProbVec_uniformVec (isProbVec_mul_prod isProbVec_uniformVec
    (isProbVec_tensor fun _ => isProbVec_probeLaw r))

/-- **One list of arrays as a stage** with the seed drawn from `seedLaw`. -/
noncomputable def arrayStage (Y : Type v) [DecidableEq Y] [Nonempty Y] (r b L : ℕ) {n : ℕ}
    (M : Fin n → Finset (I → Bool)) : Stage I Y where
  J := Fin n
  K := ArraySeed I n L
  law := seedLaw r n L
  isProbVec := isProbVec_seedLaw r n L
  tree := arrayTree Y r b M

variable {r b L n : ℕ} {M : Fin n → Finset (I → Bool)}

omit [Nonempty Y] in
/-- The step is sound on every table of answers. -/
theorem stepSound_explain (bits : Fintype.card I ≤ 2 ^ b) (Ds : List (Finset I))
    {J : Type*} {answers known : UnitQuery J I → Y} {p : RowPair J I}
    (same : known (p.1, p.2.1) = answers (p.1, p.2.1) ∧
      known (p.1, p.2.2) = answers (p.1, p.2.2)) :
    StepSound answers r (b + 2 * Ds.length) (explainStep r b Ds known) p := by
  intro R room hopen
  obtain ⟨h, i, hi, differ⟩ := grows_explain (f := fun x => answers (p.1, x)) (Ds := Ds) bits
    hopen.1 hopen.2 room
  rw [explainStep, same.1, same.2, QueryTree.run_mapQuery, QueryTree.depth_mapQuery]
  refine ⟨h.subset, ⟨i, hi, differ⟩, h.card_le, h.depth_le.trans ?_⟩
  set R' := QueryTree.run (fun x => answers (p.1, x))
    (explain r b Ds (answers (p.1, p.2.1)) (answers (p.1, p.2.2)) p.2.1 p.2.2 R)
  have more : #R < #R' := card_lt_card
    ((ssubset_iff_of_subset h.subset).mpr ⟨i, hi, fun hR => differ (hopen.1 i hR)⟩)
  have one : 1 ≤ #R' - #R := by omega
  rw [Nat.add_mul, Nat.add_comm]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ one) _

omit [DecidableEq I] in
theorem card_placed_le (π : Equiv.Perm I) (v : Fin n → I → Bool) :
    ∑ j, #(placed r M π v j) ≤ ∑ j, #(M j) := by
  refine sum_le_sum fun j _ => card_image_le.trans ?_
  unfold keepLarge
  split_ifs
  · exact le_rfl
  · simp

/-- One list costs its rows, `b` reads for each bisection and `2L` probes for each new parent. -/
theorem costs_arrayStage (bits : Fintype.card I ≤ 2 ^ b) :
    (arrayStage Y r b L M).Costs r (b + 2 * L) (∑ j, #(M j)) := by
  intro (k : ArraySeed I n L) R (answers : UnitQuery (Fin n) I → Y) hR
  change R ⊆ (arrayTree Y r b M k R).run answers ∧ #((arrayTree Y r b M k R).run answers) ≤ r ∧
    (arrayTree Y r b M k R).depth answers ≤
      ∑ j, #(M j) + (b + 2 * L) * (#((arrayTree Y r b M k R).run answers) - #R)
  rw [arrayTree, run_readArrays, depth_readArrays]
  obtain ⟨sub, card, cost, -⟩ := closePairs_spec (r := r) (c := b + 2 * L)
    (fun p hp => stored_of_pair answers hp)
    (fun p hp => by
      simpa using stepSound_explain (r := r) bits (List.ofFn fun l => chosen (k.2.2 l))
        (stored_of_pair answers hp)) hR
  exact ⟨sub, card, Nat.add_le_add (card_placed_le _ _) cost⟩

variable {U : Type w} [Fintype U] {F : U → (I → Bool) → Y} {w : U → ℝ} {S R : Finset I} {γ β : ℝ}

omit [Fintype U] in
/-- **What one list achieves on given units.** All units have tables that depend only on `S`. The
stage returns only true parents. It returns every parent that some array shows. If each parent is
isolated by some probe, if no unit that is read is unsettled at `R` and if some array shows a
missing parent, then fewer than `β 2^|S|` parents are missing at the end. -/
theorem arrayStage_spec (bits : Fintype.card I ≤ 2 ^ b) (size : #S ≤ r) (known : R ⊆ S)
    (k : ArraySeed I n L) (z : Fin n → U) (dep : ∀ j, DependsOn (F (z j)) (S : Set I)) :
    (arrayTree Y r b M k R).run (unitAnswers F z) ⊆ S ∧
    (∀ i ∈ S, (∃ j, Shows (F (z j)) S i (placed r M k.1 k.2.1 j)) →
      i ∈ (arrayTree Y r b M k R).run (unitAnswers F z)) ∧
    ((∀ i ∈ S, ∃ l, chosen (k.2.2 l) ∩ S = {i}) →
      (∀ j, (keepLarge r M j).Nonempty → ¬ Unsettled (F (z j)) R β) →
      (∃ i ∈ S \ R, ∃ j, Shows (F (z j)) S i (placed r M k.1 k.2.1 j)) →
      (#(S \ (arrayTree Y r b M k R).run (unitAnswers F z)) : ℝ) < β * 2 ^ #S) := by
  set Ds := List.ofFn fun l => chosen (k.2.2 l) with hDs
  have eq : (arrayTree Y r b M k R).run (unitAnswers F z) =
      (closePairs r (explainStep r b Ds (stored (unitAnswers F z) (placed r M k.1 k.2.1)))
        (stored (unitAnswers F z) (placed r M k.1 k.2.1)) (allPairs (placed r M k.1 k.2.1))
        R).run (unitAnswers F z) := run_readArrays _ _ _ _ _
  obtain ⟨sub, card, -, closed, first⟩ := closePairs_spec (r := r) (c := b + 2 * Ds.length)
    (known := stored (unitAnswers F z) (placed r M k.1 k.2.1))
    (step := explainStep r b Ds (stored (unitAnswers F z) (placed r M k.1 k.2.1)))
    (fun p hp => stored_of_pair (unitAnswers F z) hp)
    (fun p hp => stepSound_explain (r := r) bits Ds (stored_of_pair (unitAnswers F z) hp))
    ((card_le_card known).trans size)
  have inside := closePairs_keeps (r := r) (Good := (· ⊆ S))
    (known := stored (unitAnswers F z) (placed r M k.1 k.2.1))
    (step := explainStep r b Ds (stored (unitAnswers F z) (placed r M k.1 k.2.1)))
    (fun p hp => stored_of_pair (unitAnswers F z) hp) (fun p hp R hR hopen => by
      have same := stored_of_pair (unitAnswers F z) hp
      rw [explainStep, same.1, same.2, QueryTree.run_mapQuery]
      by_cases room : #R < r
      · exact (grows_explain (f := F (z p.1)) (Ds := Ds) bits hopen.1 hopen.2 room).1.sound
          (dep p.1) hR
      · have : R = S := eq_of_subset_of_card_le hR (size.trans (not_lt.mp room))
        exact absurd (dep p.1 fun i hi => hopen.1 i (this ▸ hi)) hopen.2) known
  rw [eq]
  set R' := (closePairs r (explainStep r b Ds (stored (unitAnswers F z) (placed r M k.1 k.2.1)))
        (stored (unitAnswers F z) (placed r M k.1 k.2.1)) (allPairs (placed r M k.1 k.2.1))
        R).run (unitAnswers F z)
  have finds : ∀ i ∈ S, (∃ j, Shows (F (z j)) S i (placed r M k.1 k.2.1 j)) → i ∈ R' := by
    rintro i hi ⟨j, x, hx, y, hy, agree, ne⟩
    by_contra hR
    have small : #R' < r :=
      (card_lt_card (inside.ssubset_of_ne fun e => hR (e ▸ hi))).trans_le size
    exact closed small (j, x, y) (mem_allPairs.mpr ⟨hx, hy⟩)
      ⟨fun l hl => agree l (inside hl) (ne_of_mem_of_not_mem hl hR), ne⟩
  refine ⟨inside, finds, ?_⟩
  rintro alone settled ⟨i, hi, j, x, hx, y, hy, agree, ne⟩
  obtain ⟨hiS, hiR⟩ := mem_sdiff.mp hi
  have room : #R < r :=
    (card_lt_card (known.ssubset_of_ne fun e => hiR (e ▸ hiS))).trans_le size
  obtain ⟨p, hp, hopen, found⟩ := first room ⟨(j, x, y), mem_allPairs.mpr ⟨hx, hy⟩,
    fun l hl => agree l (known hl) (ne_of_mem_of_not_mem hl hiR), ne⟩
  have same := stored_of_pair (unitAnswers F z) hp
  have used : (keepLarge r M p.1).Nonempty :=
    image_nonempty.mp ⟨_, (mem_allPairs.mp hp).1⟩
  have all (i : I) (hi : i ∈ S)
      (sens : i ∈ sensitive (F (z p.1)) p.2.1 ∨ i ∈ sensitive (F (z p.1)) p.2.2) : i ∈ R' := by
    refine found ?_
    rw [explainStep, same.1, same.2, QueryTree.run_mapQuery]
    refine explain_finds (f := F (z p.1)) bits (dep p.1) size known hopen.1 hopen.2 room
      (fun i hi => ?_) hi sens
    obtain ⟨l, hl⟩ := alone i hi
    exact ⟨_, List.mem_ofFn.mpr ⟨l, rfl⟩, hl⟩
  have few (c : I → Bool) (hc : ∀ i ∈ S, i ∈ sensitive (F (z p.1)) c → i ∈ R') :
      (#(S \ R') : ℝ) ≤ #((S \ R) \ sensitive (F (z p.1)) c) := by
    refine Nat.cast_le.mpr (card_le_card fun i hi => ?_)
    obtain ⟨h, h'⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h, fun h => h' (sub h)⟩, fun s => h' (hc i h s)⟩
  rcases few_insensitive (dep p.1) known (settled p.1 used) hopen.1 hopen.2 with h | h
  · exact (few _ fun i hi s => all i hi (Or.inl s)).trans_lt h
  · exact (few _ fun i hi s => all i hi (Or.inr s)).trans_lt h

theorem keeps_arrayStage (bits : Fintype.card I ≤ 2 ^ b) (signal : ParentSignal F w S γ)
    (size : #S ≤ r) : (arrayStage Y r b L M).Keeps F w (· ⊆ S) := by
  intro (k : ArraySeed I n L) R (z : Fin n → U) hR pos
  exact (arrayStage_spec (β := 0) (M := M) bits size hR k z fun j => signal.1 _ (pos j)).1

/-! ### Expected values over one list -/

/-- The joint law of the seed and the units. -/
noncomputable def runLaw (r : ℕ) {n L : ℕ} (w : U → ℝ) (p : ArraySeed I n L × (Fin n → U)) : ℝ :=
  seedLaw r n L p.1 * tensor (fun _ => w) p.2

/-- To bound an expected value it suffices to bound it for each seed and all units of positive
mass. The bound may depend on the seed and the units. -/
theorem mean_arrayStage_le (law : IsProbVec w) {φ : Finset I → ℝ}
    (G : ArraySeed I n L × (Fin n → U) → ℝ)
    (le : ∀ k (z : Fin n → U), (∀ j, 0 < w (z j)) →
      φ ((arrayTree Y r b M k R).run (unitAnswers F z)) ≤ G (k, z)) :
    (arrayStage Y r b L M).mean F w φ R ≤ expectation (runLaw r w) G := by
  change ∑ k : ArraySeed I n L, seedLaw r n L k * ∑ z : Fin n → U, tensor (fun _ => w) z *
    φ ((arrayTree Y r b M k R).run (unitAnswers F z)) ≤ _
  refine le_trans ?_ (Fintype.sum_prod_type _).ge
  simp only [runLaw, mul_assoc, ← mul_sum]
  refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_)
    ((isProbVec_seedLaw (I := I) r n L).nonneg k)
  by_cases hz : ∀ j, 0 < w (z j)
  · exact mul_le_mul_of_nonneg_left (le _ z hz) (prod_nonneg fun j _ => law.nonneg _)
  · obtain ⟨j, hj⟩ := not_forall.mp hz
    have zero : tensor (fun _ : Fin n => w) z = 0 :=
      prod_eq_zero (mem_univ j) (le_antisymm (not_lt.mp hj) (law.nonneg _))
    rw [zero, zero_mul, zero_mul]

/-- The unit of one array has the law `w`. -/
theorem expectation_unit (law : IsProbVec w) (j : Fin n) (g : U → ℝ) :
    expectation (runLaw (I := I) (L := L) r w) (fun p => g (p.2 j)) = ∑ u, w u * g u := by
  rw [expectation, Fintype.sum_prod_type]
  simp only [runLaw, mul_assoc, ← mul_sum]
  rw [← sum_mul, (isProbVec_seedLaw r n L).sum_eq_one, one_mul]
  exact expectation_eval_tensor (π := fun _ : Fin n => w) (fun _ => law.sum_eq_one) j g

/-- The random sets for the probes have their own law. -/
theorem expectation_probes (law : IsProbVec w) (g : (Fin L → I → Bool) → ℝ) :
    expectation (runLaw (n := n) r w) (fun p => g p.1.2.2) =
      ∑ V, tensor (fun _ : Fin L => probeLaw I r) V * g V := by
  have hz : IsProbVec (tensor fun _ : Fin n => w) := isProbVec_tensor fun _ => law
  have one : ∑ π, uniformVec (Equiv.Perm I) π = 1 := isProbVec_uniformVec.sum_eq_one
  have two : ∑ v, uniformVec (Fin n → I → Bool) v = 1 := isProbVec_uniformVec.sum_eq_one
  rw [expectation, Fintype.sum_prod_type]
  simp only [runLaw, mul_right_comm _ _ (g _), ← mul_sum, hz.sum_eq_one, mul_one]
  simp only [Fintype.sum_prod_type, seedLaw, mul_assoc, ← mul_sum]
  rw [← sum_mul, one, one_mul, ← sum_mul, two, one_mul]

open Classical in
/-- The indicator that no array of the list shows the parent `i`. -/
noncomputable def noneShows (F : U → (I → Bool) → Y) (S : Finset I) (i : I) (r : ℕ)
    (M : Fin n → Finset (I → Bool)) (p : ArraySeed I n L × (Fin n → U)) : ℝ :=
  ∏ j, if Shows (F (p.2 j)) S i (placed r M p.1.1 p.1.2.1 j) then 0 else 1

omit [DecidableEq I] [DecidableEq Y] [Nonempty Y] [Fintype U] in
theorem noneShows_nonneg (i : I) (p : ArraySeed I n L × (Fin n → U)) :
    0 ≤ noneShows F S i r M p :=
  prod_nonneg fun j _ => by split_ifs <;> norm_num

omit [DecidableEq I] [DecidableEq Y] [Nonempty Y] [Fintype U] in
theorem noneShows_eq_one {i : I} {p : ArraySeed I n L × (Fin n → U)}
    (h : ¬ ∃ j, Shows (F (p.2 j)) S i (placed r M p.1.1 p.1.2.1 j)) : noneShows F S i r M p = 1 :=
  prod_eq_one fun j _ => ite_eq_right fun s => h ⟨j, s⟩

omit [DecidableEq Y] [Nonempty Y] in
/-- `list_miss` with a bound `q` on the root. -/
theorem expectation_noneShows_le (law : IsProbVec w) (signal : ParentSignal F w S γ) (h0 : 0 ≤ γ)
    (h1 : γ ≤ 1) {i : I} (hi : i ∈ S) (size : #S ≤ r) (hd : r ≤ Fintype.card I) {q : ℝ}
    (hq : 0 ≤ q)
    (bound : arrayMiss r γ M * Real.exp (4 * γ * (∑ j, #(M j) : ℕ) / 2 ^ r) ≤ q ^ 2) :
    expectation (runLaw r w) (noneShows (L := L) F S i r M) ≤ q := by
  classical
  have hV : IsProbVec (tensor fun _ : Fin L => probeLaw I r) :=
    isProbVec_tensor fun _ => isProbVec_probeLaw r
  refine le_trans (le_of_eq ?_)
    (le_of_sq_le_sq ((list_miss law signal h0 h1 hi size hd M).trans bound) hq)
  rw [expectation, Fintype.sum_prod_type]
  simp only [runLaw, seedLaw, mul_assoc, ← mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun π _ => congrArg _ (sum_congr rfl fun v _ => congrArg _ ?_)
  change ∑ V, tensor (fun _ : Fin L => probeLaw I r) V * (∑ z : Fin n → U, tensor (fun _ => w) z *
    ∏ j, if Shows (F (z j)) S i ((keepLarge r M j).image (place π (v j))) then (0 : ℝ) else 1) = _
  rw [← sum_mul, hV.sum_eq_one, one_mul]

/-- **One list misses each parent with probability at most `q`.** So the expected number of missing
parents shrinks by the factor `q`. -/
theorem mean_missing_le (bits : Fintype.card I ≤ 2 ^ b) (law : IsProbVec w)
    (signal : ParentSignal F w S γ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (size : #S ≤ r)
    (hd : r ≤ Fintype.card I) {q : ℝ} (hq : 0 ≤ q)
    (bound : arrayMiss r γ M * Real.exp (4 * γ * (∑ j, #(M j) : ℕ) / 2 ^ r) ≤ q ^ 2)
    (known : R ⊆ S) :
    (arrayStage Y r b L M).mean F w (fun R' => (#(S \ R') : ℝ)) R ≤ q * #(S \ R) := by
  refine (mean_arrayStage_le law (fun p => ∑ i ∈ S \ R, noneShows F S i r M p)
    fun k z pos => ?_).trans ?_
  · obtain ⟨-, finds, -⟩ := arrayStage_spec (β := 0) (M := M) bits size known k z
      fun j => signal.1 _ (pos j)
    have grow : R ⊆ (arrayTree Y r b M k R).run (unitAnswers F z) :=
      (costs_arrayStage (M := M) (L := L) bits k R (unitAnswers F z)
        ((card_le_card known).trans size)).1
    set R' := (arrayTree Y r b M k R).run (unitAnswers F z)
    have sub : S \ R' ⊆ S \ R := sdiff_subset_sdiff Subset.rfl grow
    calc (#(S \ R') : ℝ) = ∑ i ∈ S \ R', (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ S \ R', noneShows F S i r M (k, z) := by
          refine sum_le_sum fun i hi => (noneShows_eq_one fun h => ?_).ge
          exact (mem_sdiff.mp hi).2 (finds i (mem_sdiff.mp hi).1 h)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun i _ _ => noneShows_nonneg ..
  · rw [expectation_sum]
    calc _ ≤ ∑ i ∈ S \ R, q := sum_le_sum fun i hi =>
          expectation_noneShows_le law signal h0 h1 (mem_sdiff.mp hi).1 size hd hq bound
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

open Classical in
/-- The indicator that at least `c` parents of `S` are missing in `R`. -/
noncomputable def crowded (c : ℝ) (S R : Finset I) : ℝ := if c ≤ #(S \ R) then 1 else 0

omit [Fintype I] in
theorem crowded_anti (c : ℝ) (S : Finset I) {R R' : Finset I} (sub : R ⊆ R') :
    crowded c S R' ≤ crowded c S R := by
  unfold crowded
  have le : (#(S \ R') : ℝ) ≤ #(S \ R) :=
    Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff Subset.rfl sub))
  split_ifs with h h'
  · exact le_rfl
  · exact absurd (h.trans le) h'
  · norm_num
  · exact le_rfl

open Classical in
/-- **All parents are isolated by the probes** with probability at least `1 - η`. -/
theorem expectation_not_isolated_le (law : IsProbVec w) (size : #S ≤ r) {η : ℝ} (hη : 0 < η)
    (enough : Real.exp 1 * r * Real.log (r / η) ≤ L) :
    expectation (runLaw (n := n) r w) (fun p =>
      if ∀ i ∈ S, ∃ l : Fin L, chosen (p.1.2.2 l) ∩ S = {i} then 0 else 1) ≤ η := by
  have hV : IsProbVec (tensor fun _ : Fin L => probeLaw I r) :=
    isProbVec_tensor fun _ => isProbVec_probeLaw r
  rw [expectation_probes law fun V => if ∀ i ∈ S, ∃ l : Fin L, chosen (V l) ∩ S = {i} then 0 else 1]
  rcases S.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simpa using hη.le
  have hr : 1 ≤ r := (card_pos.mpr ⟨i₀, hi₀⟩).trans_le size
  have pos : (0 : ℝ) < r := by exact_mod_cast hr
  calc _ ≤ ∑ V, ∑ i ∈ S, (if V ∈ {V : Fin L → I → Bool | ∀ l, chosen (V l) ∩ S ≠ {i}}
        then tensor (fun _ : Fin L => probeLaw I r) V else 0) := by
        refine sum_le_sum fun V _ => ?_
        have each (i : I) : 0 ≤ (if V ∈ {V : Fin L → I → Bool | ∀ l, chosen (V l) ∩ S ≠ {i}}
            then tensor (fun _ : Fin L => probeLaw I r) V else 0) := by
          split_ifs
          · exact hV.nonneg V
          · exact le_rfl
        split_ifs with h
        · rw [mul_zero]
          exact sum_nonneg fun i _ => each i
        · push Not at h
          obtain ⟨i, hi, none⟩ := h
          rw [mul_one]
          refine le_trans (le_of_eq ?_) (single_le_sum (fun i _ => each i) hi)
          exact (ite_eq_left (show V ∈ {V : Fin L → I → Bool | ∀ l, chosen (V l) ∩ S ≠ {i}}
            from none)).symm
    _ = ∑ i ∈ S, eventMass (tensor fun _ : Fin L => probeLaw I r)
          {V | ∀ l, chosen (V l) ∩ S ≠ {i}} := by
        rw [sum_comm]
        simp only [eventMass_def]
    _ ≤ ∑ i ∈ S, η / r := sum_le_sum fun i hi =>
        (isolate_fail_le hi size L).trans (isolate_fail_small hr hη enough)
    _ = #S * (η / r) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ r * (η / r) := mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)
    _ = η := mul_div_cancel₀ _ pos.ne'

omit [Fintype I] [DecidableEq I] in
/-- An array that is read has at least `3/4 · 2^r` rows. -/
theorem read_le (r : ℕ) {n : ℕ} (M : Fin n → Finset (I → Bool)) (j : Fin n) :
    (if (keepLarge r M j).Nonempty then (1 : ℝ) else 0) ≤ 4 / 3 * #(M j) / 2 ^ r := by
  split_ifs with h
  · have big : 3 * 2 ^ r ≤ 4 * #(M j) := by
      by_contra small
      rw [keepLarge, ite_eq_right small] at h
      exact not_nonempty_empty h
    have big' : (3 : ℝ) * 2 ^ r ≤ 4 * #(M j) := by exact_mod_cast big
    rw [le_div_iff₀ (by positivity)]
    linarith
  · positivity

/-- **One list leaves few missing parents if few units are unsettled.** Suppose at least
`β 2^|S|` parents are missing. One list shows a given one of them except with probability `q`. Then
the search explains the first open pair. This leaves fewer than `β 2^|S|` missing parents unless
one of the at most `(4/3) c / 2^r` units is unsettled or the probes do not isolate every parent. -/
theorem mean_crowded_le (bits : Fintype.card I ≤ 2 ^ b) (law : IsProbVec w)
    (signal : ParentSignal F w S γ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (size : #S ≤ r)
    (hd : r ≤ Fintype.card I) {q η : ℝ} (hq : 0 ≤ q)
    (bound : arrayMiss r γ M * Real.exp (4 * γ * (∑ j, #(M j) : ℕ) / 2 ^ r) ≤ q ^ 2)
    (hη : 0 < η) (enough : Real.exp 1 * r * Real.log (r / η) ≤ L) (hβ : 0 < β) (known : R ⊆ S) :
    (arrayStage Y r b L M).mean F w (crowded (β * 2 ^ #S) S) R ≤
      q * crowded (β * 2 ^ #S) S R +
        (4 / 3 * (∑ j, #(M j) : ℕ) / 2 ^ r * unsettledMass F w β R + η) := by
  classical
  have grow (k : ArraySeed I n L) (z : Fin n → U) :
      R ⊆ (arrayTree Y r b M k R).run (unitAnswers F z) :=
    (costs_arrayStage (M := M) (L := L) bits k R (unitAnswers F z)
      ((card_le_card known).trans size)).1
  have mass := unsettledMass_nonneg (F := F) (β := β) (R := R) law
  have rest : 0 ≤ 4 / 3 * (∑ j, #(M j) : ℕ) / 2 ^ r * unsettledMass F w β R + η := by positivity
  by_cases many : β * 2 ^ #S ≤ #(S \ R)
  · obtain ⟨i, hi⟩ : (S \ R).Nonempty := by
      refine card_pos.mp ?_
      have : (0 : ℝ) < #(S \ R) := lt_of_lt_of_le (by positivity) many
      exact_mod_cast this
    have one : crowded (β * 2 ^ #S) S R = 1 := ite_eq_left many
    rw [one, mul_one]
    let used (j : Fin n) : ℝ := if (keepLarge r M j).Nonempty then 1 else 0
    let far (u : U) : ℝ := if Unsettled (F u) R β then 1 else 0
    have used0 (j : Fin n) : 0 ≤ used j := by simp only [used]; split_ifs <;> norm_num
    have far0 (u : U) : 0 ≤ far u := by simp only [far]; split_ifs <;> norm_num
    refine (mean_arrayStage_le law (fun p => noneShows F S i r M p +
      (∑ j, used j * far (p.2 j) +
        if ∀ i ∈ S, ∃ l : Fin L, chosen (p.1.2.2 l) ∩ S = {i} then 0 else 1))
      fun k z pos => ?_).trans ?_
    · obtain ⟨-, -, few⟩ := arrayStage_spec (β := β) (M := M) bits size known k z
        fun j => signal.1 _ (pos j)
      set R' := (arrayTree Y r b M k R).run (unitAnswers F z)
      have a := noneShows_nonneg (F := F) (S := S) (r := r) (M := M) i (k, z)
      have c : 0 ≤ ∑ j, used j * far (z j) :=
        sum_nonneg fun j _ => mul_nonneg (used0 j) (far0 _)
      have d : (0 : ℝ) ≤ if ∀ i ∈ S, ∃ l : Fin L, chosen (k.2.2 l) ∩ S = {i} then 0 else 1 := by
        split_ifs <;> norm_num
      have top : crowded (β * 2 ^ #S) S R' ≤ 1 := by
        unfold crowded
        split_ifs <;> norm_num
      by_cases h₁ : ∃ j, Shows (F (z j)) S i (placed r M k.1 k.2.1 j)
      · by_cases h₂ : ∀ j, (keepLarge r M j).Nonempty → ¬ Unsettled (F (z j)) R β
        · by_cases h₃ : ∀ i ∈ S, ∃ l : Fin L, chosen (k.2.2 l) ∩ S = {i}
          · have : crowded (β * 2 ^ #S) S R' = 0 := ite_eq_right (few h₃ h₂ ⟨i, hi, h₁⟩).not_ge
            rw [this]
            exact add_nonneg a (add_nonneg c d)
          · have : (if ∀ i ∈ S, ∃ l : Fin L, chosen (k.2.2 l) ∩ S = {i} then (0 : ℝ) else 1) = 1 :=
              ite_eq_right h₃
            linarith
        · push Not at h₂
          obtain ⟨j, hj, hu⟩ := h₂
          have : 1 ≤ ∑ j, used j * far (z j) := by
            refine le_trans (le_of_eq ?_) (single_le_sum
              (fun j _ => mul_nonneg (used0 j) (far0 (z j))) (mem_univ j))
            simp only [used, far, ite_eq_left hj, ite_eq_left hu, mul_one]
          linarith
      · have : noneShows F S i r M (k, z) = 1 := noneShows_eq_one h₁
        linarith
    · rw [expectation_add, expectation_add, expectation_sum]
      refine add_le_add (expectation_noneShows_le law signal h0 h1 (mem_sdiff.mp hi).1 size hd hq
        bound) (add_le_add ?_ (expectation_not_isolated_le law size hη enough))
      have unit (j : Fin n) : expectation (runLaw (I := I) (L := L) r w)
          (fun p => used j * far (p.2 j)) = used j * unsettledMass F w β R := by
        rw [expectation_const_mul, expectation_unit law j far, unsettledMass, eventMass_def]
        congr 1
        exact sum_congr rfl fun u _ => by
          simp only [far, Set.mem_ofPred_eq]
          split_ifs <;> simp
      simp only [unit]
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ mass
      calc ∑ j, used j ≤ ∑ j, 4 / 3 * (#(M j) : ℝ) / 2 ^ r := sum_le_sum fun j _ => read_le r M j
        _ = _ := by
          push_cast
          rw [mul_sum, sum_div]
  · have zero : crowded (β * 2 ^ #S) S R = 0 := ite_eq_right many
    rw [zero, mul_zero, zero_add]
    refine le_trans (Stage.mean_mono (ψ := fun _ => 0) _ law fun k z _ => ?_)
      ((Stage.mean_const _ law 0 R).trans_le rest)
    exact (crowded_anti _ S (grow k z)).trans_eq zero

end Stage

end WhichStep.Parents
