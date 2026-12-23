module

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import WhichStep.Basic.Coupling
public import WhichStep.Basic.Feasibility

/-! # When the laws of some parts come from one joint law -/

@[expose] public section

section

/-! Optimization over independent step tables. -/

namespace WhichStep.Basic.Compatibility

open Set
variable {T : Type*} [Fintype T] [DecidableEq T]
variable {R : T → Type*} [∀ t, Fintype (R t)]

/-- The expectation of a cost pulled back along any deterministic run map. -/
noncomputable def tapeCost (c : (∀ t, R t) → ℝ) (m : ∀ t, R t → ℝ) : ℝ :=
  ∑ u, (∏ t, m t (u t)) * c u

private theorem optimal_vertex {A : Type*} [Fintype A] {K : Set (A → ℝ)}
    (compact : IsCompact K) (ne : K.Nonempty) (l : (A → ℝ) →L[ℝ] ℝ) :
    ∃ q ∈ K.extremePoints ℝ, ∀ p ∈ K, l p ≤ l q := by
  have exposed : IsExposed ℝ K ({y ∈ K | ∀ z ∈ K, l z ≤ l y}) := fun _ => ⟨l,rfl⟩
  obtain ⟨a,ha,hm⟩ := compact.exists_isMaxOn ne l.continuous.continuousOn
  obtain ⟨q,hq⟩ := (exposed.isCompact compact).extremePoints_nonempty ⟨a,ha,hm⟩
  exact ⟨q,exposed.isExtreme.extremePoints_subset_extremePoints hq,hq.1.2⟩

private theorem linear_slice (c : (∀ t, R t) → ℝ) (m : ∀ t, R t → ℝ) (i : T) :
    ∃ l : (R i → ℝ) →L[ℝ] ℝ, ∀ p, tapeCost c (Function.update m i p) = l p := by
  classical
  let a (u : ∀ t, R t) := (∏ j ∈ Finset.univ.erase i, m j (u j)) * c u
  refine ⟨∑ u : (∀ t, R t), a u • (ContinuousLinearMap.proj (R := ℝ) (u i)),?_⟩
  intro p
  simp only [tapeCost,sum_apply,smul_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.mul_prod_erase Finset.univ (fun j => Function.update m i p j (u j)) (Finset.mem_univ i),
    Function.update_self]
  have rest : (∏ j ∈ Finset.univ.erase i, Function.update m i p j (u j)) =
      ∏ j ∈ Finset.univ.erase i, m j (u j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [rest]
  dsimp [a]
  ring

/-- Maximum of a multilinear query on independent compact table polytopes,
attained with a vertex in every step. -/
theorem tape_max_vertices (K : ∀ t, Set (R t → ℝ)) (compact : ∀ t, IsCompact (K t))
    (ne : ∀ t, (K t).Nonempty) (c : (∀ t, R t) → ℝ) :
    ∃ m, (∀ t, m t ∈ (K t).extremePoints ℝ) ∧
      ∀ p, (∀ t, p t ∈ K t) → tapeCost c p ≤ tapeCost c m := by
  classical
  let F : Set (∀ t, R t → ℝ) := {p | ∀ t, p t ∈ K t}
  have fc : IsCompact F := isCompact_pi_infinite compact
  have fn : F.Nonempty := ⟨fun i => (ne i).choose, fun i => (ne i).choose_spec⟩
  have cont : Continuous (tapeCost c) := by unfold tapeCost; fun_prop
  have stage (s : Finset T) : ∃ m ∈ F, (∀ i ∈ s, m i ∈ (K i).extremePoints ℝ) ∧
      IsMaxOn (tapeCost c) F m := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨m,hm,ho⟩ := fc.exists_isMaxOn fn cont.continuousOn
      exact ⟨m,hm,by simp,ho⟩
    | @insert i s fresh ih =>
      obtain ⟨m,hm,verts,opt⟩ := ih
      obtain ⟨l,eq⟩ := linear_slice c m i
      obtain ⟨q,hq,optimal⟩ := optimal_vertex (compact i) (ne i) l
      let m' := Function.update m i q
      have grows : tapeCost c m ≤ tapeCost c m' := by
        have h := optimal (m i) (hm i)
        rw [← eq,← eq,Function.update_eq_self] at h
        exact h
      refine ⟨m',?_,?_,fun p hp => (opt hp).trans grows⟩
      · intro j
        by_cases h : j=i
        · subst j; simpa [m'] using hq.1
        · simpa [m',Function.update_of_ne h] using hm j
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa [m'] using hq
        · have h : j≠i := fun e => fresh (e ▸ hj)
          simpa [m',Function.update_of_ne h] using verts j hj
  obtain ⟨m,_,v,h⟩ := stage Finset.univ
  exact ⟨m,fun t => v _ (Finset.mem_univ t),fun p hp => h hp⟩

theorem tape_min_vertices (K : ∀ t, Set (R t → ℝ)) (compact : ∀ t, IsCompact (K t))
    (ne : ∀ t, (K t).Nonempty) (c : (∀ t, R t) → ℝ) :
    ∃ m, (∀ t, m t ∈ (K t).extremePoints ℝ) ∧
      ∀ p, (∀ t, p t ∈ K t) → tapeCost c m ≤ tapeCost c p := by
  obtain ⟨m,h,o⟩ := tape_max_vertices K compact ne (fun u => -c u)
  exact ⟨m,h,fun p hp => by simpa [tapeCost] using o p hp⟩

end WhichStep.Basic.Compatibility

end

section

/-! ## Empirical mass on a finite list of observations

The empirical mass at an outcome is the fraction of observations equal to it.
-/

namespace WhichStep.Basic.Compatibility.Inflation

variable {n : ℕ}

def hit {B : Type*} [DecidableEq B] (a b : B) : ℝ := if a = b then 1 else 0

noncomputable def empirical {B : Type*} [DecidableEq B] (r : Fin (n + 1) → B) (a : B) : ℝ :=
  (∑ j, hit (r j) a) / ((n : ℝ) + 1)

end WhichStep.Basic.Compatibility.Inflation

end

section

/-! ## Bag laws in running-intersection order -/

namespace WhichStep.Basic.Compatibility

open Probability

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

/-- A simultaneous assignment to the vertices of a bag. -/
abbrev BagRow (V : Type*) (B : Finset I) := ↥B → V

/-- Read just the variables of a bag from a full assignment. -/
def bagRead (B : Finset I) (x : I → V) : BagRow V B := fun i ↦ x i

/-- Restrict a bag assignment along an inclusion. -/
def bagRestrict {S B : Finset I} (h : S ⊆ B) (x : BagRow V B) : BagRow V S :=
  fun i ↦ x ⟨i, h i.property⟩

/-- The union of the bags introduced strictly before index `k`. -/
def precedingBags (bags : ℕ → Finset I) (k : ℕ) : Finset I :=
  (Finset.range k).biUnion bags

/-- The complete overlap of the new bag with the preceding union. -/
def bagSeparator (bags : ℕ → Finset I) (k : ℕ) : Finset I :=
  precedingBags bags k ∩ bags k

/-- Each new bag after the first shares its old variables within one
designated earlier bag. Empty overlaps are allowed. -/
def BagRunningIntersection (bags : ℕ → Finset I) (parent : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ k < n, 0 < k → parent k < k ∧ bagSeparator bags k ⊆ bags (parent k)

/-- Normalized bag laws have the same full separator marginal on every
child-parent link of the running-intersection order. -/
def BagSeparatorCompatible (bags : ℕ → Finset I) (parent : ℕ → ℕ) (n : ℕ)
    (law : (k : ℕ) → BagRow V (bags k) → ℝ) : Prop :=
  (∀ k < n, IsProbVec (law k)) ∧
    ∀ k < n, 0 < k → ∀ h : bagSeparator bags k ⊆ bags (parent k),
      pushMass (bagRestrict h) (law (parent k)) =
        pushMass (bagRestrict Finset.inter_subset_right) (law k)

/-- An ordered family of bags admits a joint extension exactly when its full
separator marginals agree between each bag and its designated parent. -/
def JunctionTreeExtension (I V : Type*) [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V] : Prop :=
  ∀ (bags : ℕ → Finset I) (parent : ℕ → ℕ) (n : ℕ)
    (law : (k : ℕ) → BagRow V (bags k) → ℝ),
    BagRunningIntersection bags parent n →
    (BagSeparatorCompatible bags parent n law ↔
      ∃ μ : (I → V) → ℝ, IsProbVec μ ∧
        ∀ k < n, pushMass (bagRead (bags k)) μ = law k)

/-- Expected total payoff computed from local bag tables. All tests assigned
to one bag can be added into its single payoff function. -/
def junctionLocalValue (bags : ℕ → Finset I) (n : ℕ)
    (payoff law : (k : ℕ) → BagRow V (bags k) → ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, ∑ x, law k x * payoff k x

/-- The same menu evaluated directly on a joint response law. -/
def junctionJointValue (bags : ℕ → Finset I) (n : ℕ)
    (payoff : (k : ℕ) → BagRow V (bags k) → ℝ) (μ : (I → V) → ℝ) : ℝ :=
  ∑ x, μ x * ∑ k ∈ Finset.range n, payoff k (bagRead (bags k) x)

/-- Joint laws that satisfy the menu's individual bag constraints. -/
def JunctionJointFeasible (bags : ℕ → Finset I) (n : ℕ)
    (allowed : (k : ℕ) → (BagRow V (bags k) → ℝ) → Prop) (μ : (I → V) → ℝ) : Prop :=
  IsProbVec μ ∧ ∀ k < n, allowed k (pushMass (bagRead (bags k)) μ)

/-- The cost set used by the globally feasible problem. -/
def junctionJointCosts (bags : ℕ → Finset I) (n : ℕ)
    (allowed : (k : ℕ) → (BagRow V (bags k) → ℝ) → Prop)
    (payoff : (k : ℕ) → BagRow V (bags k) → ℝ) : Set ℝ :=
  junctionJointValue bags n payoff '' {μ | JunctionJointFeasible bags n allowed μ}

/-- The cost set computed from normalized, separator-consistent local tables. -/
def junctionLocalCosts (bags : ℕ → Finset I) (parent : ℕ → ℕ) (n : ℕ)
    (allowed : (k : ℕ) → (BagRow V (bags k) → ℝ) → Prop)
    (payoff : (k : ℕ) → BagRow V (bags k) → ℝ) : Set ℝ :=
  {z | ∃ law, BagSeparatorCompatible bags parent n law ∧
    (∀ k < n, allowed k (law k)) ∧ junctionLocalValue bags n payoff law = z}

/-- Separator-constrained local costs and global joint costs agree exactly. -/
def JunctionMenuExact (I V : Type*) [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V] : Prop :=
  ∀ (bags : ℕ → Finset I) (parent : ℕ → ℕ) (n : ℕ)
    (allowed : (k : ℕ) → (BagRow V (bags k) → ℝ) → Prop)
    (payoff : (k : ℕ) → BagRow V (bags k) → ℝ),
    BagRunningIntersection bags parent n →
    junctionJointCosts bags n allowed payoff =
      junctionLocalCosts bags parent n allowed payoff

end WhichStep.Basic.Compatibility

end

section

/-! ## Groups that are arranged like a tree

`BagRunningIntersection` lists groups of variables such that each new group meets all earlier ones
inside one of them. This section builds such lists piece by piece.

* `GroupTree`: a list of groups with this property, the newest first.
  `GroupTree.exists_running` turns it into a sequence of groups with parents.
* `GroupChain`: a chain of groups that leads from one set of variables to another one.
  `GroupTree.attach` attaches a chain to a tree at its first set if its last set is new.
* `exists_groupTree_of_forests`: the variables are pairs of a row and a colour and pairs of a
  column and a colour. Some cells `(x, y)` without cycles are used, and for each of them some pairs
  of colours without cycles. If at most `r` colours occur at each row and each column, then groups
  of at most `r + 1` variables that are arranged like a tree contain every pair of variables that is
  used. For `s` used cells there are `s * r` groups.
-/

namespace WhichStep.Basic.Compatibility

open Finset
open Combinatorics (CellForest)

section Trees

variable {I : Type*} [DecidableEq I]

/-- **Groups that are arranged like a tree**, the newest first. Each new group meets all older ones
inside one of them. -/
def GroupTree : List (Finset I) → Prop
  | [] => True
  | B :: l => (l = [] ∨ ∃ P ∈ l, ∀ Q ∈ l, B ∩ Q ⊆ P) ∧ GroupTree l

/-- Groups that are arranged like a tree form a sequence of groups with parents. -/
theorem GroupTree.exists_running {l : List (Finset I)} (tree : GroupTree l) :
    ∃ (bags : ℕ → Finset I) (parent : ℕ → ℕ), BagRunningIntersection bags parent l.length ∧
      (∀ k < l.length, bags k ∈ l) ∧ ∀ B ∈ l, ∃ k < l.length, bags k = B := by
  induction l with
  | nil =>
    exact ⟨fun _ => ∅, fun _ => 0, fun k hk => absurd hk (Nat.not_lt_zero k),
      fun k hk => absurd hk (Nat.not_lt_zero k), by simp⟩
  | cons B l ih =>
    obtain ⟨place, rest⟩ := tree
    obtain ⟨bags, parent, running, mem, index⟩ := ih rest
    obtain ⟨p, hp⟩ : ∃ p, 0 < l.length → p < l.length ∧ ∀ Q ∈ l, B ∩ Q ⊆ bags p := by
      rcases place with rfl | ⟨P, hP, sub⟩
      · exact ⟨0, fun h => absurd h (lt_irrefl 0)⟩
      · obtain ⟨p, hp, eq⟩ := index P hP
        exact ⟨p, fun _ => ⟨hp, fun Q hQ => eq ▸ sub Q hQ⟩⟩
    let bags' := Function.update bags l.length B
    have old {k : ℕ} (hk : k < l.length) : bags' k = bags k := Function.update_of_ne hk.ne _ _
    have new : bags' l.length = B := Function.update_self _ _ _
    have before {k : ℕ} (hk : k ≤ l.length) : precedingBags bags' k = precedingBags bags k :=
      Finset.biUnion_congr rfl fun j hj => old ((Finset.mem_range.mp hj).trans_le hk)
    refine ⟨bags', Function.update parent l.length p, fun k hk pos => ?_, fun k hk => ?_,
      fun C hC => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with lt | rfl
      · obtain ⟨below, sub⟩ := running k lt pos
        rw [Function.update_of_ne lt.ne, bagSeparator, before lt.le, old lt, old (below.trans lt)]
        exact ⟨below, sub⟩
      · obtain ⟨below, sub⟩ := hp pos
        rw [Function.update_self, bagSeparator, before le_rfl, new, old below]
        refine ⟨below, fun i hi => ?_⟩
        obtain ⟨early, here⟩ := Finset.mem_inter.mp hi
        obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp early
        exact sub _ (mem j (Finset.mem_range.mp hj)) (Finset.mem_inter.mpr ⟨here, hij⟩)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with lt | rfl
      · rw [old lt]
        exact List.mem_cons_of_mem _ (mem k lt)
      · rw [new]
        exact List.mem_cons_self
    · rcases List.mem_cons.mp hC with rfl | hC
      · exact ⟨l.length, Nat.lt_succ_self _, new⟩
      · obtain ⟨k, hk, eq⟩ := index C hC
        exact ⟨k, hk.trans (Nat.lt_succ_self _), (old hk).trans eq⟩

/-- **A chain of groups from `A` to `B`.** The groups are `G 0`, …, `G (r - 1)`, and their members
are in `A` or in `B`. The first group contains all of `A` and the last one all of `B`. Along the
chain the members of `A` only leave and the members of `B` only enter. -/
structure GroupChain (G : ℕ → Finset I) (r : ℕ) (A B : Finset I) : Prop where
  sub : ∀ k, G k ⊆ A ∪ B
  first : A ⊆ G 0
  last : B ⊆ G (r - 1)
  leave : ∀ k l, k ≤ l → l < r → ∀ i ∈ A, i ∈ G l → i ∈ G k
  enter : ∀ k l, k ≤ l → l < r → ∀ i ∈ B, i ∈ G k → i ∈ G l

variable {G : ℕ → Finset I} {r : ℕ} {A B : Finset I}

/-- A chain can be read backward. -/
theorem GroupChain.reverse (chain : GroupChain G r A B) :
    GroupChain (fun k => G (r - 1 - k)) r B A where
  sub k := (chain.sub _).trans (Finset.union_comm _ _).subset
  first := by simpa using chain.last
  last := by simpa using chain.first
  leave k l hkl hl := chain.enter (r - 1 - l) (r - 1 - k) (by omega) (by omega)
  enter k l hkl hl := chain.leave (r - 1 - l) (r - 1 - k) (by omega) (by omega)

/-- **Attaching a chain.** Let the variables of `B` be new, and let the old variables of `A` lie in
one group of the tree. Then the chain from `A` to `B` can be attached to the tree. -/
theorem GroupTree.attach {l : List (Finset I)} (tree : GroupTree l) (chain : GroupChain G r A B)
    (new : ∀ Q ∈ l, Disjoint B Q) (place : (∃ P ∈ l, A ⊆ P) ∨ ∀ Q ∈ l, Disjoint A Q) :
    GroupTree (((List.range r).map G).reverse ++ l) := by
  suffices h : ∀ s ≤ r, GroupTree (((List.range s).map G).reverse ++ l) from h r le_rfl
  intro s
  induction s with
  | zero => exact fun _ => tree
  | succ s ih =>
    intro hs
    have split : ((List.range (s + 1)).map G).reverse ++ l =
        G s :: (((List.range s).map G).reverse ++ l) := by
      simp [List.range_succ]
    rw [split]
    refine ⟨?_, ih (by omega)⟩
    -- an old member of a group of the chain is in `A`
    have old {k : ℕ} {i : I} {Q : Finset I} (hQ : Q ∈ l) (hi : i ∈ G k) (hi' : i ∈ Q) : i ∈ A :=
      (Finset.mem_union.mp (chain.sub k hi)).resolve_right fun hB =>
        Finset.disjoint_left.mp (new Q hQ) hB hi'
    cases s with
    | zero =>
      rcases place with ⟨P, hP, sub⟩ | off
      · refine .inr ⟨P, by simpa using hP, fun Q hQ i hi => ?_⟩
        obtain ⟨h, h'⟩ := Finset.mem_inter.mp hi
        exact sub (old (by simpa using hQ) h h')
      · cases l with
        | nil => exact .inl rfl
        | cons P l =>
          refine .inr ⟨P, by simp, fun Q hQ i hi => ?_⟩
          obtain ⟨h, h'⟩ := Finset.mem_inter.mp hi
          have hQ' : Q ∈ P :: l := by simpa using hQ
          exact (Finset.disjoint_left.mp (off Q hQ') (old hQ' h h') h').elim
    | succ s =>
      refine .inr ⟨G s, List.mem_append_left _ (List.mem_reverse.mpr
        (List.mem_map_of_mem (List.mem_range.mpr (Nat.lt_succ_self s)))), fun Q hQ i hi => ?_⟩
      obtain ⟨h, h'⟩ := Finset.mem_inter.mp hi
      rcases List.mem_append.mp hQ with hQ | hQ
      · obtain ⟨k, hk, rfl⟩ : ∃ k < s + 1, G k = Q := by simpa using hQ
        rcases Finset.mem_union.mp (chain.sub _ h) with hA | hB
        · exact chain.leave s (s + 1) (by omega) (by omega) i hA h
        · exact chain.enter k s (by omega) (by omega) i hB h'
      · exact chain.leave s (s + 1) (by omega) (by omega) i (old hQ h h') h

end Trees

/-! ### Groups for a forest of forests -/

section Forests

/-- For pairs of colours without cycles a chain of groups leads from the variables of the first
colours to those of the second ones, and each pair of colours that is used lies in one of the
groups. -/
private theorem exists_chain {I C D : Type*} [DecidableEq I] [DecidableEq C] [DecidableEq D]
    {T : Finset (C × D)} (forest : CellForest T) {r : ℕ} {A : Finset C} {B : Finset D}
    (hA : #A ≤ r) (hB : #B ≤ r) {f : C ⊕ D → I} (hf : Function.Injective f) :
    ∃ G : ℕ → Finset I, GroupChain G r (A.image fun c => f (.inl c)) (B.image fun d => f (.inr d)) ∧
      (∀ k < r, #(G k) ≤ r + 1) ∧
      ∀ c ∈ A, ∀ d ∈ B, (c, d) ∈ T → ∃ k < r, f (.inl c) ∈ G k ∧ f (.inr d) ∈ G k := by
  obtain ⟨H, card, sub, first, last, leave, enter, both⟩ := forest.exists_groups hA hB
  have mem (k : ℕ) (z : C ⊕ D) : f z ∈ (H k).image f ↔ z ∈ H k := hf.mem_finset_image
  refine ⟨fun k => (H k).image f, ⟨fun k => ?_, ?_, ?_, ?_, ?_⟩,
    fun k hk => card_image_le.trans (card k hk), fun c hc d hd used => ?_⟩
  · refine Finset.image_subset_iff.mpr fun z hz => ?_
    rcases z with c | d
    · exact Finset.mem_union_left _ (mem_image_of_mem _ (inl_mem_disjSum.mp (sub k hz)))
    · exact Finset.mem_union_right _ (mem_image_of_mem _ (inr_mem_disjSum.mp (sub k hz)))
  · exact Finset.image_subset_iff.mpr fun c hc => (mem 0 _).mpr (first c hc)
  · exact Finset.image_subset_iff.mpr fun d hd => (mem (r - 1) _).mpr (last d hd)
  · intro k l hkl _ i hi
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hi
    exact fun h => (mem k _).mpr (leave k l hkl c ((mem l _).mp h))
  · intro k l hkl _ i hi
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp hi
    exact fun h => (mem l _).mpr (enter k l hkl d ((mem k _).mp h))
  · obtain ⟨k, hk, hc, hd⟩ := both c hc d hd used
    exact ⟨k, hk, (mem k _).mpr hc, (mem k _).mpr hd⟩

variable {X Y C D : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq C] [DecidableEq D]

/-- **Small groups for a forest of forests.** The variables are pairs of a row and a colour and
pairs of a column and a colour. The cells in `S` have no cycles, and at each cell `e` in `S` the
pairs of colours in `L e` have none. The colours in `A x` belong to the row `x` and those in `B y`
to the column `y`, at most `r` each. Then there are `r` groups for every cell in `S`, with at most
`r + 1` variables each, that are arranged like a tree and contain every pair of variables that is
used: at a cell `(x, y)` in `S` the variables `(x, c)` and `(y, d)` for each `(c, d)` in
`L (x, y)`. -/
theorem exists_groupTree_of_forests {S : Finset (X × Y)} (forest : CellForest S)
    {L : X × Y → Finset (C × D)} (forests : ∀ e ∈ S, CellForest (L e)) {r : ℕ} (pos : 0 < r)
    {A : X → Finset C} {B : Y → Finset D} (hA : ∀ e ∈ S, #(A e.1) ≤ r)
    (hB : ∀ e ∈ S, #(B e.2) ≤ r) :
    ∃ l : List (Finset ((X × C) ⊕ (Y × D))), GroupTree l ∧ l.length = #S * r ∧
      (∀ G ∈ l, #G ≤ r + 1) ∧ ∀ e ∈ S, ∀ c ∈ A e.1, ∀ d ∈ B e.2, (c, d) ∈ L e →
        ∃ G ∈ l, .inl (e.1, c) ∈ G ∧ .inr (e.2, d) ∈ G := by
  -- all variables of a row and all variables of a column
  let row (x : X) : Finset ((X × C) ⊕ (Y × D)) := (A x).image fun c => .inl (x, c)
  let column (y : Y) : Finset ((X × C) ⊕ (Y × D)) := (B y).image fun d => .inr (y, d)
  suffices h : ∃ l : List (Finset ((X × C) ⊕ (Y × D))), GroupTree l ∧ l.length = #S * r ∧
      (∀ G ∈ l, #G ≤ r + 1) ∧ (∀ e ∈ S, ∀ c ∈ A e.1, ∀ d ∈ B e.2, (c, d) ∈ L e →
        ∃ G ∈ l, .inl (e.1, c) ∈ G ∧ .inr (e.2, d) ∈ G) ∧
      (∀ G ∈ l, (∀ x c, .inl (x, c) ∈ G → ∃ e ∈ S, e.1 = x) ∧
        ∀ y d, .inr (y, d) ∈ G → ∃ e ∈ S, e.2 = y) ∧
      ∀ e ∈ S, (∃ G ∈ l, row e.1 ⊆ G) ∧ ∃ G ∈ l, column e.2 ⊆ G by
    obtain ⟨l, tree, len, card, used, -⟩ := h
    exact ⟨l, tree, len, card, used⟩
  induction n : #S generalizing S with
  | zero =>
    obtain rfl := card_eq_zero.mp n
    exact ⟨[], trivial, by simp, by simp, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨e, he, alone⟩ := forest.exists_alone (card_pos.mp (by omega))
    have sub := erase_subset e S
    obtain ⟨l, tree, len, card, used, members, whole⟩ := ih (forest.mono sub)
      (fun d hd => forests d (sub hd)) (fun d hd => hA d (sub hd)) (fun d hd => hB d (sub hd))
      (by rw [card_erase_of_mem he]; omega)
    have injective : Function.Injective
        (Sum.map (Prod.mk e.1) (Prod.mk e.2) : C ⊕ D → (X × C) ⊕ (Y × D)) :=
      Sum.map_injective.mpr ⟨Prod.mk_right_injective _, Prod.mk_right_injective _⟩
    obtain ⟨G, chain, small, both⟩ := exists_chain (forests e he) (hA e he) (hB e he) injective
    replace chain : GroupChain G r (row e.1) (column e.2) := chain
    -- a row or a column is in one group of the tree, or it is new
    have rowPlace : (∃ P ∈ l, row e.1 ⊆ P) ∨ ∀ Q ∈ l, Disjoint (row e.1) Q := by
      by_cases old : ∃ d ∈ S.erase e, d.1 = e.1
      · obtain ⟨d, hd, eq⟩ := old
        exact .inl (eq ▸ (whole d hd).1)
      · refine .inr fun Q hQ => Finset.disjoint_left.mpr fun i hi hi' => old ?_
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hi
        exact (members Q hQ).1 _ _ hi'
    have columnPlace : (∃ P ∈ l, column e.2 ⊆ P) ∨ ∀ Q ∈ l, Disjoint (column e.2) Q := by
      by_cases old : ∃ d ∈ S.erase e, d.2 = e.2
      · obtain ⟨d, hd, eq⟩ := old
        exact .inl (eq ▸ (whole d hd).2)
      · refine .inr fun Q hQ => Finset.disjoint_left.mpr fun i hi hi' => old ?_
        obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp hi
        exact (members Q hQ).2 _ _ hi'
    -- attach the chain at the row or at the column
    obtain ⟨c, treec, lenc, memc⟩ : ∃ c : List (Finset ((X × C) ⊕ (Y × D))),
        GroupTree (c ++ l) ∧ c.length = r ∧ ∀ Q, Q ∈ c ↔ ∃ k < r, G k = Q := by
      rcases alone with alone | alone
      · refine ⟨_, tree.attach chain.reverse (fun Q hQ => ?_) columnPlace, by simp, fun Q => ?_⟩
        · refine Finset.disjoint_left.mpr fun i hi hi' => ?_
          obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hi
          obtain ⟨d, hd, eq⟩ := (members Q hQ).1 _ _ hi'
          exact (mem_erase.mp hd).1 (alone d (mem_erase.mp hd).2 eq)
        · simp only [List.mem_reverse, List.mem_map, List.mem_range]
          constructor
          · rintro ⟨k, hk, rfl⟩
            exact ⟨r - 1 - k, by omega, rfl⟩
          · rintro ⟨k, hk, rfl⟩
            exact ⟨r - 1 - k, by omega, congrArg G (by omega)⟩
      · refine ⟨_, tree.attach chain (fun Q hQ => ?_) rowPlace, by simp, fun Q => by simp⟩
        refine Finset.disjoint_left.mpr fun i hi hi' => ?_
        obtain ⟨d', -, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨d, hd, eq⟩ := (members Q hQ).2 _ _ hi'
        exact (mem_erase.mp hd).1 (alone d (mem_erase.mp hd).2 eq)
    have inChain {k : ℕ} (hk : k < r) : G k ∈ c ++ l :=
      List.mem_append_left _ ((memc _).mpr ⟨k, hk, rfl⟩)
    refine ⟨c ++ l, treec, ?_, fun Q hQ => ?_, fun d hd a ha b hb mem => ?_, fun Q hQ => ?_,
      fun d hd => ?_⟩
    · rw [List.length_append, lenc, len]
      ring
    · rcases List.mem_append.mp hQ with hQ | hQ
      · obtain ⟨k, hk, rfl⟩ := (memc Q).mp hQ
        exact small k hk
      · exact card Q hQ
    · by_cases eq : d = e
      · subst eq
        obtain ⟨k, hk, h, h'⟩ := both a ha b hb mem
        exact ⟨G k, inChain hk, h, h'⟩
      · obtain ⟨Q, hQ, h⟩ := used d (mem_erase.mpr ⟨eq, hd⟩) a ha b hb mem
        exact ⟨Q, List.mem_append_right _ hQ, h⟩
    · rcases List.mem_append.mp hQ with hQ | hQ
      · obtain ⟨k, hk, rfl⟩ := (memc Q).mp hQ
        refine ⟨fun x a hx => ⟨e, he, ?_⟩, fun y b hy => ⟨e, he, ?_⟩⟩
        · have := chain.sub k hx
          simp only [row, column, Finset.mem_union, Finset.mem_image, Sum.inl.injEq,
            Prod.mk.injEq, reduceCtorEq, and_false, exists_false, or_false] at this
          obtain ⟨_, _, eq, _⟩ := this
          exact eq
        · have := chain.sub k hy
          simp only [row, column, Finset.mem_union, Finset.mem_image, Sum.inr.injEq,
            Prod.mk.injEq, reduceCtorEq, and_false, exists_false, false_or] at this
          obtain ⟨_, _, eq, _⟩ := this
          exact eq
      · obtain ⟨h, h'⟩ := members Q hQ
        refine ⟨fun x a hx => ?_, fun y b hy => ?_⟩
        · obtain ⟨d, hd, eq⟩ := h x a hx
          exact ⟨d, sub hd, eq⟩
        · obtain ⟨d, hd, eq⟩ := h' y b hy
          exact ⟨d, sub hd, eq⟩
    · by_cases eq : d = e
      · subst eq
        exact ⟨⟨G 0, inChain pos, chain.first⟩, G (r - 1), inChain (by omega), chain.last⟩
      · obtain ⟨⟨P, hP, h⟩, Q, hQ, h'⟩ := whole d (mem_erase.mpr ⟨eq, hd⟩)
        exact ⟨⟨P, List.mem_append_right _ hP, h⟩, Q, List.mem_append_right _ hQ, h'⟩

end Forests

end WhichStep.Basic.Compatibility

end

section

/-! ## Finite junction-tree marginal extension

The ordered running-intersection construction is the finite marginal
extension principle used in [Lauritzen and Spiegelhalter's local computations
for graphical models](https://doi.org/10.1111/j.2517-6161.1988.tb01721.x).
See also [Vorob’ev’s measure extension theorem](https://doi.org/10.1137/1107014).
The separator law may have zero atoms.
-/

namespace WhichStep.Basic.Compatibility

open Probability Coupling

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

/-- Restricting a marginal to a smaller bag gives the same law as reading
the smaller bag directly. -/
theorem pushMass_bagRestrict_bagRead {S B : Finset I} (h : S ⊆ B) (μ : (I → V) → ℝ) :
    pushMass (bagRestrict h) (pushMass (bagRead B) μ) = pushMass (bagRead S) μ := by
  exact pushMass_comp _ _ _

private theorem outcomeTable_ge_entry {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq Z] (f : X → Z) (g : Y → Z) {W : X → Y → ℝ}
    (hw : ∀ x y, 0 ≤ W x y) (x : X) (y : Y) :
    W x y ≤ outcomeTable f g W (f x) (g y) := by
  calc
    W x y ≤ pushMass f (fun a ↦ W a y) (f x) := by
      unfold pushMass
      simpa only [ite_true] using
        (Finset.single_le_sum (f := fun a ↦ if f a = f x then W a y else 0)
          (fun a _ ↦ by split <;> simp [hw]) (Finset.mem_univ x))
    _ ≤ outcomeTable f g W (f x) (g y) := by
      unfold outcomeTable
      simpa only [pushMass, ite_true] using
        (Finset.single_le_sum
          (f := fun b ↦ if g b = g y then pushMass f (fun a ↦ W a b) (f x) else 0)
          (fun b _ ↦ by split
                        · exact pushMass_nonneg f (fun a ↦ hw a b) _
                        · exact le_rfl)
          (Finset.mem_univ y))

/-- Glue one new bag onto a joint law while preserving the entire old
bag marginal. The articulation is the full overlap law. -/
theorem glue_bag_to_joint (A B : Finset I) (μ : (I → V) → ℝ)
    (q : BagRow V B → ℝ) (hμ : IsProbVec μ) (hq : IsProbVec q)
    (same : pushMass (bagRead (A ∩ B)) μ =
      pushMass (bagRestrict Finset.inter_subset_right) q) :
    ∃ ν : (I → V) → ℝ, IsProbVec ν ∧
      pushMass (bagRead A) ν = pushMass (bagRead A) μ ∧
      pushMass (bagRead B) ν = q := by
  let f := bagRead (V := V) (A ∩ B)
  let g := bagRestrict (V := V) (show A ∩ B ⊆ B from Finset.inter_subset_right)
  let p := pushMass f μ
  let D : BagRow V (A ∩ B) → BagRow V (A ∩ B) → ℝ :=
    fun x y ↦ if x = y then p x else 0
  have hD : IsCoupling (pushMass f μ) (pushMass g q) D := by
    rw [← same]
    exact Probability.isCoupling_diag (pushMass_nonneg _ hμ.nonneg)
  obtain ⟨W, hW, hout⟩ := lift_outcome_table f g hμ.nonneg hq.nonneg hD
  have support (x : I → V) (y : BagRow V B) (hne : f x ≠ g y) : W x y = 0 := by
    apply le_antisymm _ (hW.nonneg x y)
    simpa only [hout, D, ite_eq_right hne] using outcomeTable_ge_entry f g hW.nonneg x y
  let merge (z : (I → V) × BagRow V B) (i : I) : V :=
    if hi : i ∈ B then z.2 ⟨i, hi⟩ else z.1 i
  have right (x : I → V) (y : BagRow V B) : bagRead B (merge (x, y)) = y := by
    funext i
    exact dite_eq_left i.property
  have left (x : I → V) (y : BagRow V B) (h : f x = g y) :
      bagRead A (merge (x, y)) = bagRead A x := by
    funext i
    by_cases hi : (i : I) ∈ B
    · have hi' : (i : I) ∈ A ∩ B := Finset.mem_inter.mpr ⟨i.property, hi⟩
      have eq := congrFun h ⟨i, hi'⟩
      change (if hb : (i : I) ∈ B then y ⟨i, hb⟩ else x i) = x i
      rw [dite_eq_left hi]
      exact eq.symm
    · exact dite_eq_right hi
  let ν := pushMass merge (fun z ↦ W z.1 z.2)
  refine ⟨ν, ⟨pushMass_nonneg _ (fun z ↦ hW.nonneg z.1 z.2), ?_⟩, ?_, ?_⟩
  · rw [pushMass_sum, Fintype.sum_prod_type]
    simpa only [hW.row] using hμ.sum_eq_one
  · rw [pushMass_comp]
    funext a
    simp only [pushMass, Fintype.sum_prod_type, Function.comp_apply]
    calc
      _ = ∑ x, ∑ y, if bagRead A x = a then W x y else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        by_cases h : f x = g y
        · rw [left x y h]
        · simp [support x y h]
      _ = _ := by simp only [Finset.sum_ite_irrel, hW.row, Finset.sum_const_zero]
  · rw [pushMass_comp]
    funext b
    simp only [pushMass, Fintype.sum_prod_type, Function.comp_apply, right]
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_irrel, hW.col]

/-- Local compatibility of full separator laws is necessary and sufficient
for global realizability of finite bag marginals in running-intersection order. -/
theorem junction_tree_extension [Nonempty V] : JunctionTreeExtension I V := by
  intro bags parent n law running
  constructor
  · intro compatible
    induction n with
    | zero =>
        classical
        let base : I → V := fun _ ↦ Classical.choice ‹Nonempty V›
        refine ⟨fun x ↦ if x = base then 1 else 0, ⟨?_, by simp⟩, ?_⟩
        · intro x
          change 0 ≤ if x = base then (1 : ℝ) else 0
          split <;> norm_num
        · intro k hk
          omega
    | succ n ih =>
        obtain ⟨μ, hμ, old⟩ := ih
          (fun k hk ↦ running k (Nat.lt_succ_of_lt hk))
          ⟨fun k hk ↦ compatible.1 k (Nat.lt_succ_of_lt hk),
            fun k hk ↦ compatible.2 k (Nat.lt_succ_of_lt hk)⟩
        let A := precedingBags bags n
        let B := bags n
        have hp (k : ℕ) (hk : k < n) : bags k ⊆ A :=
          Finset.subset_biUnion_of_mem bags (Finset.mem_range.mpr hk)
        have hs : pushMass (bagRead (A ∩ B)) μ =
            pushMass (bagRestrict Finset.inter_subset_right) (law n) := by
          by_cases hn : 0 < n
          · obtain ⟨hj, hsub⟩ := running n (Nat.lt_succ_self n) hn
            change pushMass (bagRead (bagSeparator bags n)) μ = _
            rw [← pushMass_bagRestrict_bagRead hsub μ, old (parent n) hj]
            exact compatible.2 n (Nat.lt_succ_self n) hn hsub
          · have hz : n = 0 := by omega
            have hconst : Subsingleton (BagRow V (A ∩ B)) := by
              constructor
              intro a b
              funext i
              have hi := i.property
              exfalso
              simp [A, precedingBags, hz] at hi
            funext a
            simp only [pushMass, Subsingleton.elim (bagRead (A ∩ B) _) a,
              Subsingleton.elim (bagRestrict Finset.inter_subset_right _) a, ite_true,
              hμ.sum_eq_one, (compatible.1 n (Nat.lt_succ_self n)).sum_eq_one]
        obtain ⟨ν, hν, hA, hB⟩ :=
          glue_bag_to_joint A B μ (law n) hμ (compatible.1 n (Nat.lt_succ_self n)) hs
        refine ⟨ν, hν, fun k hk ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hkn | rfl
        · rw [← pushMass_bagRestrict_bagRead (hp k hkn) ν, hA,
            pushMass_bagRestrict_bagRead, old k hkn]
        · exact hB
  · rintro ⟨μ, hμ, hbag⟩
    refine ⟨fun k hk ↦ ?_, fun k hk hpos hsub ↦ ?_⟩
    · rw [← hbag k hk]
      exact ⟨pushMass_nonneg _ hμ.nonneg, (pushMass_sum _ _).trans hμ.sum_eq_one⟩
    · rw [← hbag (parent k) ((running k hk hpos).1.trans hk), ← hbag k hk,
        pushMass_bagRestrict_bagRead, pushMass_bagRestrict_bagRead]
      rfl

end WhichStep.Basic.Compatibility

end

section

/-! ## Exact cost certificates from junction-tree bags -/

namespace WhichStep.Basic.Compatibility

open Probability

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

/-- Evaluating local payoffs under the actual bag marginals gives the same
expectation as evaluating their sum under the joint law. -/
theorem junctionJointValue_eq_local (bags : ℕ → Finset I) (n : ℕ)
    (payoff : (k : ℕ) → BagRow V (bags k) → ℝ) (μ : (I → V) → ℝ) :
    junctionJointValue bags n payoff μ = junctionLocalValue bags n payoff
      (fun k ↦ pushMass (bagRead (bags k)) μ) := by
  simp only [junctionJointValue, junctionLocalValue, pushMass_integral, Finset.mul_sum]
  exact Finset.sum_comm

/-- All global menu costs are obtained by the same bag optimization, using
equality of the entire separator distributions. -/
theorem junction_menu_exact [Nonempty V] : JunctionMenuExact I V := by
  intro bags parent n allowed payoff running
  ext z
  constructor
  · rintro ⟨μ, ⟨hμ, hallow⟩, hz⟩
    let law := fun k ↦ pushMass (bagRead (bags k)) μ
    have hsep : BagSeparatorCompatible bags parent n law :=
      (junction_tree_extension bags parent n law running).mpr ⟨μ, hμ, fun _ _ ↦ rfl⟩
    exact ⟨law, hsep, hallow, (junctionJointValue_eq_local bags n payoff μ).symm.trans hz⟩
  · rintro ⟨law, hsep, hallow, hz⟩
    obtain ⟨μ, hμ, hread⟩ := (junction_tree_extension bags parent n law running).mp hsep
    refine ⟨μ, ⟨hμ, fun k hk ↦ (hread k hk).symm ▸ hallow k hk⟩, ?_⟩
    rw [junctionJointValue_eq_local, ← hz]
    apply Finset.sum_congr rfl
    intro k hk
    dsimp only
    rw [hread k (Finset.mem_range.mp hk)]

omit [Fintype I] [DecidableEq V] in
/-- A bag of size `b` contributes precisely `|V| ^ b` table entries. -/
theorem card_bagRow (B : Finset I) : Fintype.card (BagRow V B) = (Fintype.card V) ^ B.card := by
  simp [BagRow]

end WhichStep.Basic.Compatibility

end

section

/-! Compression of a discrete source while preserving its finite list of
observable marginal constraints.
-/

namespace WhichStep.Basic.Compatibility

open Probability (IsProbVec)

/-- A vector of d finite expectations has a positive mixture representation
using at most d+1 atoms from the original outcome space. -/
theorem compress_moments {R D : Type*} [Fintype R] [Fintype D]
    (m : R → ℝ) (nonneg : IsProbVec m) (f : R → D → ℝ) :
    ∃ (n : ℕ) (atom : Fin n → R) (w : Fin n → ℝ), n ≤ Fintype.card D+1 ∧
      (∀ i, 0<w i) ∧ ∑ i, w i=1 ∧ ∀ d, ∑ i, w i*f (atom i) d = ∑ r, m r*f r d := by
  obtain ⟨nonneg, norm⟩ := nonneg
  classical
  let mean := ∑ r, m r • f r
  have inside : mean ∈ convexHull ℝ (Set.range f) :=
    mem_convexHull_of_exists_fintype m f nonneg norm (fun r => ⟨r,rfl⟩) rfl
  obtain ⟨T,inst,z,q,inRange,ind,positive,prob,mom⟩ := eq_pos_convex_span_of_mem_convexHull inside
  let e := Fintype.equivFin T
  choose atom hAtom using fun t => inRange (Set.mem_range_self t)
  have bound : Fintype.card T ≤ Fintype.card D+1 := by
    apply ind.card_le_finrank_succ.trans
    apply Nat.add_le_add_right
    exact (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℝ)
  refine ⟨_,fun i => atom (e.symm i),fun i => q (e.symm i),bound,fun i => positive _,(e.symm.sum_comp q).trans prob,?_⟩
  intro d
  have M := congrFun mom d
  simp only [mean,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at M
  exact (e.symm.sum_comp (fun t => q t * f (atom t) d)).trans (by simpa only [hAtom] using M)

end WhichStep.Basic.Compatibility

end

section

/-! An extreme point of a probability polytope with d specified expectations
uses at most d+1 atoms. This applies after omitting one reference outcome
from each one-coordinate marginal.
-/

namespace WhichStep.Basic.Compatibility

open Set
open Probability (pushMass pushMass_integral pushMass_nonneg pushMass_sum)
open Probability (IsProbVec)
variable {R D : Type*} [Fintype R] [Fintype D]

def momentPolytope (f : R → D → ℝ) (b : D → ℝ) : Set (R → ℝ) :=
  {m | ∀ r, 0 ≤ m r} ∩ {m | ∑ r, m r=1} ∩ {m | ∀ d, ∑ r, m r * f r d = b d}

private theorem atom_le_one {m : R → ℝ} (nn : IsProbVec m) (r : R) :
    m r ≤ 1 :=
  have norm := nn.2
  have nn := nn.1
  norm ▸ Finset.single_le_sum (fun a _ => nn a) (Finset.mem_univ r)

omit [Fintype D] in
theorem momentPolytope_compact (f : R → D → ℝ) (b : D → ℝ) : IsCompact (momentPolytope f b) := by
  have closed : IsClosed (momentPolytope f b) := by
    unfold momentPolytope
    simp only [Set.ofPred_forall]
    refine ((isClosed_iInter fun _ => isClosed_le continuous_const ?_).inter
      (isClosed_eq ?_ continuous_const)).inter (isClosed_iInter fun _ => isClosed_eq ?_ continuous_const) <;> fun_prop
  apply isCompact_Icc.of_isClosed_subset closed (s := Icc (fun _ => 0) (fun _ => 1))
  intro m h
  exact ⟨h.1.1,atom_le_one ⟨h.1.1, h.1.2⟩⟩

omit [Fintype D] in
/-- An extreme point is the only feasible mass supported on its own positive atoms. -/
theorem vertex_support_unique (f : R → D → ℝ) (b : D → ℝ) {m q : R → ℝ}
    (vertex : m ∈ (momentPolytope f b).extremePoints ℝ) (hq : q ∈ momentPolytope f b)
    (sub : ∀ r, m r = 0 → q r = 0) : q=m := by
  classical
  have hm := vertex.1
  have m1 : ∑ r, m r = 1 := hm.1.2
  have q1 : ∑ r, q r = 1 := hq.1.2
  let S := Finset.univ.filter (fun r => 0<m r)
  have ne : S.Nonempty := by
    by_contra! no
    have zero (r : R) : m r=0 := by
      have off : r ∉ S := by simp [no]
      have h : m r ≤ 0 := by simpa [S] using off
      exact le_antisymm h (hm.1.1 r)
    simpa [zero] using hm.1.2
  obtain ⟨j,hj,small⟩ := S.exists_min_image m ne
  have pos : 0<m j := (Finset.mem_filter.mp hj).2
  let e := m j/2
  have ep : 0<e := half_pos pos
  have one : 0<1-e := by have := atom_le_one ⟨hm.1.1, hm.1.2⟩ j; dsimp [e]; linarith
  let z r := (m r - e*q r)/(1-e)
  have hz : z ∈ momentPolytope f b := by
    refine ⟨⟨fun r => div_nonneg (sub_nonneg.mpr ?_) one.le,?_⟩,?_⟩
    · by_cases h : 0<m r
      · calc e * q r ≤ e * 1 := mul_le_mul_of_nonneg_left (atom_le_one ⟨hq.1.1, hq.1.2⟩ r) ep.le
             _ ≤ m r := by
                have := small r (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
                dsimp [e]; linarith
      · have zero := le_antisymm (le_of_not_gt h) (hm.1.1 r)
        simp [zero,sub r zero]
    · change (∑ r, z r)=1
      simp only [z,← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum,m1,q1,mul_one]
      exact div_self one.ne'
    · intro d
      simp only [z,div_mul_eq_mul_div,sub_mul,mul_assoc,← Finset.sum_div,Finset.sum_sub_distrib,
        ← Finset.mul_sum,hm.2 d,hq.2 d]
      field_simp
  apply vertex.2 hq hz
  refine ⟨e,1-e,ep,one,by ring,funext fun r => ?_⟩
  change e*q r+(1-e)*((m r-e*q r)/(1-e))=m r
  field_simp
  ring

theorem vertex_atom_bound (f : R → D → ℝ) (b : D → ℝ) {m : R → ℝ}
    (vertex : m ∈ (momentPolytope f b).extremePoints ℝ) :
    Fintype.card {r // 0<m r} ≤ Fintype.card D+1 := by
  classical
  have hm := vertex.1
  let S := {r : R // 0<m r}
  have onSupport (g : R → ℝ) : (∑ s : S, m s.1*g s.1) = ∑ r, m r*g r := by
    have h := Fintype.sum_subtype_add_sum_subtype (fun r => 0<m r) (fun r => m r*g r)
    have zero (s : {r : R // ¬0<m r}) : m s.1=0 := le_antisymm (le_of_not_gt s.2) (hm.1.1 _)
    simpa [zero] using h
  have norm : ∑ s : S, m s.1=1 := by simpa using (onSupport (fun _ => 1)).trans (by simpa using hm.1.2)
  obtain ⟨n,atom,w,bd,positive,total,mom⟩ := compress_moments (fun s : S => m s.1)
    ⟨fun s => s.2.le, norm⟩ (fun s d => f s.1 d)
  let a (i : Fin n) : R := (atom i).1
  let q := pushMass a w
  have hq : q ∈ momentPolytope f b := by
    refine ⟨⟨pushMass_nonneg _ (fun i => (positive i).le),(pushMass_sum a w).trans total⟩,fun d => ?_⟩
    exact (pushMass_integral a w (fun r => f r d)).trans ((mom d).trans ((onSupport _).trans (hm.2 d)))
  have sub (r : R) (h : m r=0) : q r=0 := by
    have off (i : Fin n) : a i≠r := by
      intro eq
      have hh : 0<m (a i) := (atom i).2
      simp [eq,h] at hh
    simp [q,pushMass,off]
  have eq := vertex_support_unique f b vertex hq sub
  have surj : Function.Surjective atom := by
    intro r
    by_contra! no
    have off (i : Fin n) : a i≠r.1 := fun h => no i (Subtype.ext h)
    have h : q r.1=0 := by simp [q,pushMass,off]
    rw [eq] at h
    exact r.2.ne' h
  exact (Fintype.card_le_of_surjective atom surj).trans (by simpa using bd)

end WhichStep.Basic.Compatibility

end

section

/-! ## Statement: many variables with costs on pairs, as a linear program on small groups

Many random variables have given laws, and a cost is paid on pairs of them. Which expected costs
occur over all joint laws? A joint law has one probability for every assignment of values to all
variables, so written out directly the least cost is a linear program of exponential size.

Suppose that every pair with a cost lies in one of `n` groups of variables, and that the groups can
be listed such that each new group meets all earlier ones inside one of them, its parent
(`BagRunningIntersection`). Then one law for each group is enough, if every group has the given laws
of its variables and agrees with its parent on the common variables. This section defines the linear
program with these unknowns (`pairCostProgram`) and states two facts about it.

* `PairCostProgramExact`: the values of the linear program are the expected costs that occur over
  the joint laws of all variables.
* `PairCostProgramSize`: with groups of at most `w` variables with values in `V` it has at most
  `n |V|^w` unknowns and at most `n (1 + w |V| + |V|^w)` equations. All its coefficients in the
  equations are `0`, `1` or `-1`.
-/

namespace WhichStep.Basic.Compatibility

open Finset
open Probability (IsProbVec IsRowStochastic pushMass)
open Feasibility (LinearProgram)

universe u v

section Definitions

variable {I : Type u} {V : Type v}

/-- The assignments `x` and `s` have the same values on their common variables. -/
def BagAgrees {B S : Finset I} (x : BagRow V B) (s : BagRow V S) : Prop :=
  ∀ i (hi : i ∈ B) (hi' : i ∈ S), x ⟨i, hi⟩ = s ⟨i, hi'⟩

variable [DecidableEq I]

instance [DecidableEq V] {B S : Finset I} (x : BagRow V B) (s : BagRow V S) :
    Decidable (BagAgrees x s) :=
  inferInstanceAs (Decidable (∀ i (hi : i ∈ B) (hi' : i ∈ S), x ⟨i, hi⟩ = s ⟨i, hi'⟩))

/-- The cost that is paid in the group `k` if its variables have the values `x`: the costs of all
pairs in the group that lie in no earlier group. -/
def bagCost (bags : ℕ → Finset I) (cost : I → I → V → V → ℝ) (k : ℕ) (x : BagRow V (bags k)) : ℝ :=
  ∑ i : bags k, ∑ j : bags k,
    if ∃ l < k, i.1 ∈ bags l ∧ j.1 ∈ bags l then 0 else cost i.1 j.1 (x i) (x j)

/-- **The linear program of the groups.** The variable `i` has the law `rows i`, the groups are
`bags 0`, …, `bags (n - 1)`, and `parent k` is the parent of the group `k`. The unknowns are the
probabilities of the assignments of values to each group. The equations say

* that the probabilities of each group have the sum `1`,
* that each variable of a group has its given law,
* that each group except the first and its parent give the same probabilities to the values of the
  variables that the group shares with earlier ones.

There are no inequalities besides the signs of the unknowns. -/
def pairCostProgram [Fintype V] [DecidableEq V] (rows : I → V → ℝ) (bags : ℕ → Finset I)
    (parent : ℕ → ℕ) (n : ℕ) (cost : I → I → V → V → ℝ) :
    LinearProgram (Σ k : Fin n, BagRow V (bags k))
      (Fin n ⊕ (Σ k : Fin n, bags k × V) ⊕ Σ k : Fin n, BagRow V (bagSeparator bags k)) Empty ℝ
      where
  eqRow
    | .inl k, z => if z.1 = k then 1 else 0
    | .inr (.inl e), z =>
        if z.1 = e.1 ∧ ∀ h : e.2.1.1 ∈ bags z.1, z.2 ⟨e.2.1, h⟩ = e.2.2 then 1 else 0
    | .inr (.inr e), z => if (e.1 : ℕ) = 0 then 0 else
        (if (z.1 : ℕ) = parent e.1 ∧ BagAgrees z.2 e.2 then 1 else 0) -
          if z.1 = e.1 ∧ BagAgrees z.2 e.2 then 1 else 0
  eqRhs
    | .inl _ => 1
    | .inr (.inl e) => rows e.2.1 e.2.2
    | .inr (.inr _) => 0
  leRow e := e.elim
  leRhs e := e.elim
  cost z := bagCost bags cost z.1 z.2

end Definitions

/-- **The program on small groups is exact.** The groups are listed such that each new one meets the
earlier ones inside its parent, and every pair with a cost lies in some group. Then the values of
the linear program of the groups are the expected total costs that occur over the joint laws of all
variables with the given laws. -/
def PairCostProgramExact : Prop :=
  ∀ {I : Type u} {V : Type v} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Nonempty V]
    {rows : I → V → ℝ}, IsRowStochastic rows →
    ∀ {bags : ℕ → Finset I} {parent : ℕ → ℕ} {n : ℕ}, BagRunningIntersection bags parent n →
    ∀ {cost : I → I → V → V → ℝ},
      (∀ i j, cost i j ≠ 0 → ∃ k < n, i ∈ bags k ∧ j ∈ bags k) →
      (pairCostProgram rows bags parent n cost).values =
        {r | ∃ μ : (I → V) → ℝ, IsProbVec μ ∧ (∀ i, pushMass (fun x => x i) μ = rows i) ∧
          ∑ x, μ x * ∑ i, ∑ j, cost i j (x i) (x j) = r}

/-- **The size of the program.** Let every group have at most `w` variables. Then the linear program
of `n` groups has at most `n |V|^w` unknowns and at most `n (1 + w |V| + |V|^w)` equations. Every
coefficient of an equation is `0`, `1` or `-1`. -/
def PairCostProgramSize : Prop :=
  ∀ {I : Type u} {V : Type v} [DecidableEq I] [Fintype V] [DecidableEq V] [Nonempty V]
    (bags : ℕ → Finset I) (n w : ℕ), (∀ k < n, #(bags k) ≤ w) →
    Fintype.card (Σ k : Fin n, BagRow V (bags k)) ≤ n * Fintype.card V ^ w ∧
    Fintype.card (Fin n ⊕ (Σ k : Fin n, bags k × V) ⊕
        Σ k : Fin n, BagRow V (bagSeparator bags k)) ≤
      n * (1 + w * Fintype.card V + Fintype.card V ^ w) ∧
    ∀ (rows : I → V → ℝ) (parent : ℕ → ℕ) (cost : I → I → V → V → ℝ) e z,
      (pairCostProgram rows bags parent n cost).eqRow e z = 0 ∨
        (pairCostProgram rows bags parent n cost).eqRow e z = 1 ∨
        (pairCostProgram rows bags parent n cost).eqRow e z = -1

end WhichStep.Basic.Compatibility

end

section

namespace WhichStep.Basic.Compatibility

open Probability (IsCoupling pushMass_id)
open Finset
open Coupling (markovCompose readoutCoupling isCoupling_markovCompose isCoupling_readoutCoupling
  markovCompose_diag_left markovCompose_diag_right markovCompose_assoc markovCompose_transpose)
open SimpleGraph

variable {I V : Type*} [Fintype V] [DecidableEq V]

/-- Compute a walk's Markov endpoint table by joining the edge tables along
their shared vertex marginals. The zero-length walk couples a value to itself. -/
noncomputable def pathEndpointTable {G : SimpleGraph I} (p : I → V → ℝ)
    (K : I → I → V → V → ℝ) : {u v : I} → G.Walk u v → V → V → ℝ
  | _, _, .nil' u => readoutCoupling id (p u)
  | _, _, .cons' u j _ _ tail =>
    markovCompose (p j) (K u j) (pathEndpointTable p K tail)

/-- Local compatibility along the walk suffices for the composed table to
have the prescribed outside marginals. -/
theorem pathEndpointTable_isCoupling {G : SimpleGraph I} (p : I → V → ℝ)
    (K : I → I → V → V → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (hK : ∀ i j, G.Adj i j → IsCoupling (p i) (p j) (K i j))
    {u v : I} (walk : G.Walk u v) :
    IsCoupling (p u) (p v) (pathEndpointTable p K walk) := by
  induction walk with
  | nil =>
    simpa only [pathEndpointTable, pushMass_id] using isCoupling_readoutCoupling id _ (hp _)
  | cons h tail ih =>
    exact isCoupling_markovCompose (hK _ _ h) ih

/-- Concatenation composes the two endpoint tables at the common vertex. -/
theorem pathEndpointTable_append {G : SimpleGraph I} (p : I → V → ℝ)
    (K : I → I → V → V → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (hK : ∀ i j, G.Adj i j → IsCoupling (p i) (p j) (K i j))
    {u v w : I} (left : G.Walk u v) (right : G.Walk v w) :
    pathEndpointTable p K (left.append right) =
      markovCompose (p v) (pathEndpointTable p K left) (pathEndpointTable p K right) := by
  induction left with
  | nil =>
    simp only [SimpleGraph.Walk.nil_append, pathEndpointTable]
    exact (markovCompose_diag_left (pathEndpointTable_isCoupling p K hp hK right)).symm
  | cons h tail ih =>
    simp only [SimpleGraph.Walk.cons_append, pathEndpointTable, ih, markovCompose_assoc]

/-- A single-edge path has exactly the input edge table. -/
theorem pathEndpointTable_edge {G : SimpleGraph I} (p : I → V → ℝ)
    (K : I → I → V → V → ℝ) {u v : I} (h : G.Adj u v)
    (coupled : IsCoupling (p u) (p v) (K u v)) :
    pathEndpointTable p K h.toWalk = K u v := by
  exact markovCompose_diag_right coupled

/-- Enlarging the graph does not change the endpoint table of an existing walk. -/
theorem pathEndpointTable_mapLe {F G : SimpleGraph I} (sub : F ≤ G) (p : I → V → ℝ)
    (K : I → I → V → V → ℝ) {u v : I} (walk : F.Walk u v) :
    pathEndpointTable p K (walk.mapLe sub) = pathEndpointTable p K walk := by
  induction walk <;> simp [pathEndpointTable, *]

/-- Reversing a walk reverses its endpoint table whenever each edge table
has the corresponding transposed reverse orientation. -/
theorem pathEndpointTable_reverse {G : SimpleGraph I} (p : I → V → ℝ)
    (K : I → I → V → V → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (hK : ∀ i j, G.Adj i j → IsCoupling (p i) (p j) (K i j))
    (hT : ∀ i j, G.Adj i j → ∀ a b, K j i b a = K i j a b)
    {u v : I} (walk : G.Walk u v) :
    pathEndpointTable p K walk.reverse = fun b a => pathEndpointTable p K walk a b := by
  induction walk with
  | nil =>
    funext b a
    simp only [Walk.reverse_nil, pathEndpointTable, readoutCoupling, id_eq]
    by_cases h : a = b
    · simp [h]
    · simp [h, Ne.symm h]
  | cons edge tail ih =>
    rw [Walk.reverse_cons, pathEndpointTable_append p K hp hK,
      pathEndpointTable_edge p K edge.symm (hK _ _ edge.symm), ih]
    have turn : K _ _ = fun b a => K _ _ a b := funext fun b => funext fun a => hT _ _ edge a b
    rw [turn]
    exact (markovCompose_transpose _ _ _).symm

end WhichStep.Basic.Compatibility

end

section

/-! ## Response rows indexed by sampler inputs -/

namespace WhichStep.Basic.Compatibility

variable {V I Z A : Type*} [Fintype V] [Fintype I] [Fintype Z] [Fintype A]
  [DecidableEq V] [DecidableEq I] [DecidableEq Z] [DecidableEq A]

/-- A row of the response table has one output for each sampler input. -/
abbrev Row (I V : Type*) := I → V

end WhichStep.Basic.Compatibility

end

section

/-! Simultaneously glue any finite family of edge couplings on a forest.
Removing a bridge splits the graph; coupling two copies
of the smaller joint table at the bridge endpoints then reconnects them.
-/

namespace WhichStep.Basic.Compatibility

open Probability (IsRowNormalized)
open Probability (IsProbVec)
open Probability (IsRowStochastic)
open Probability (IsCoupling pushMass pushMass_integral pushMass_nonneg pushMass_sum)
open SimpleGraph
open Coupling (markovCompose isCoupling_markovCompose markovCompose_assoc
  markovCompose_independent_right markovOutcomeLift markovOutcomeLift_isCoupling outcomeTable
  outcomeTable_atom outcomeTable_markovOutcomeLift outcomeTable_markovOutcomeLift_self
  repeat_readout_diagonal)

variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]

omit [DecidableEq V] in
private theorem independent_marginal (p : I → V → ℝ) (norm : ∀ i, ∑ a, p i a=1) (i : I) (f : V → ℝ) :
    ∑ t : I → V, (∏ j, p j (t j))*f (t i) = ∑ a, p i a * f a := by
  classical
  let w (j : I) (a : V) := p j a * (if j=i then f a else 1)
  have fac (t : I → V) : ∏ j, w j (t j) = (∏ j, p j (t j))*f (t i) := by
    unfold w; rw [Finset.prod_mul_distrib]; simp
  simp only [← fac, ← Fintype.prod_sum]
  rw [Finset.prod_eq_single i]
  · simp [w]
  · intro j _ ne; simp [w,ne,norm]
  · simp

/-- All vertex and edge marginal identities, tested against every finite
real-valued observable. Taking point indicators gives the individual atoms. -/
structure JointTable (G : SimpleGraph I) (p : I → V → ℝ) (K : I → I → V → V → ℝ)
    (m : Row I V → ℝ) : Prop where
  law : IsProbVec m
  vertex : ∀ i (f : V → ℝ), ∑ r, m r * f (r i) = ∑ x, p i x * f x
  edge : ∀ i j, G.Adj i j → ∀ f : V → V → ℝ,
    ∑ r, m r * f (r i) (r j) = ∑ x, ∑ y, K i j x y * f x y

omit [DecidableEq V] in
theorem JointTable.nonneg {G : SimpleGraph I} {p : I → V → ℝ} {K m}
    (hm : JointTable G p K m) : ∀ r, 0 ≤ m r := hm.law.nonneg

omit [DecidableEq V] in
theorem JointTable.norm {G : SimpleGraph I} {p : I → V → ℝ} {K m}
    (hm : JointTable G p K m) : ∑ r, m r = 1 := hm.law.sum_eq_one

theorem JointTable.coordinate {G : SimpleGraph I} {p : I → V → ℝ} {K m}
    (hm : JointTable G p K m) (i : I) : pushMass (fun r : Row I V => r i) m = p i := by
  funext x; simpa [pushMass,mul_ite] using hm.vertex i (fun a => if a=x then 1 else 0)

theorem JointTable.pair {G : SimpleGraph I} {p : I → V → ℝ} {K m}
    (hm : JointTable G p K m) {i j : I} (adj : G.Adj i j) (x y : V) :
    pushMass (fun r : Row I V => (r i,r j)) m (x,y) = K i j x y := by
  simpa [pushMass,Prod.ext_iff,ite_and,mul_ite,Finset.sum_ite_irrel] using
    hm.edge i j adj (fun a b => if a=x ∧ b=y then 1 else 0)

/-- The joint table of a pair of vertex readouts of one full row law. -/
def rowPairMass (m : Row I V → ℝ) (i j : I) (a b : V) : ℝ :=
  pushMass (fun r : Row I V => (r i, r j)) m (a, b)

/-- A cost on two vertices can be evaluated in their pair marginal. -/
theorem rowPairMass_integral (m : Row I V → ℝ) (i j : I) (cost : V → V → ℝ) :
    (∑ a, ∑ b, rowPairMass m i j a b * cost a b) = ∑ r, m r * cost (r i) (r j) := by
  simpa only [Fintype.sum_prod_type, rowPairMass] using
    pushMass_integral (fun r : Row I V => (r i, r j)) m (fun z : V × V => cost z.1 z.2)

/-- Every pair of coordinates of a joint table couples the specified marginals. -/
theorem JointTable.rowPair_isCoupling {G : SimpleGraph I} {p : I → V → ℝ} {K m}
    (hm : JointTable G p K m) (i j : I) : IsCoupling (p i) (p j) (rowPairMass m i j) := by
  refine ⟨fun a b => pushMass_nonneg _ hm.nonneg (a, b), ?_, ?_⟩
  · intro a
    have test := (rowPairMass_integral m i j (fun x _ => if x = a then 1 else 0)).trans
      (hm.vertex i (fun x => if x = a then 1 else 0))
    simpa [mul_ite, Finset.sum_ite_irrel] using test
  · intro b
    have test := (rowPairMass_integral m i j (fun _ y => if y = b then 1 else 0)).trans
      (hm.vertex j (fun y => if y = b then 1 else 0))
    rw [Finset.sum_comm (s := (Finset.univ : Finset V))
      (t := (Finset.univ : Finset V))] at test
    simpa [mul_ite, Finset.sum_ite_irrel] using test

private theorem rowPairMass_atom (m : Row I V → ℝ) (i j : I) (a b : V) :
    rowPairMass m i j a b = ∑ r, m r * (if r i = a ∧ r j = b then 1 else 0) := by
  simp only [rowPairMass, pushMass, Prod.mk.injEq, mul_ite, mul_one, mul_zero]

private theorem rowPairMass_swap (m : Row I V → ℝ) (i j : I) (a b : V) :
    rowPairMass m i j a b = rowPairMass m j i b a := by
  simp only [rowPairMass_atom]
  apply Finset.sum_congr rfl
  intro r _
  simp only [and_comm]

private theorem rowPairMass_independent (p : I → V → ℝ) (hn : IsRowNormalized p)
    (i j : I) (ne : i ≠ j) (a b : V) :
    rowPairMass (fun t => ∏ k, p k (t k)) i j a b = p i a * p j b := by
  let f (k : I) (x : V) : ℝ := if k = i then (if x = a then 1 else 0) else 1
  let g (k : I) (x : V) : ℝ := if k = j then (if x = b then 1 else 0) else 1
  let w (k : I) (x : V) := p k x * (f k x * g k x)
  have factor (t : Row I V) :
      (∏ k, p k (t k)) * (if t i = a ∧ t j = b then 1 else 0) = ∏ k, w k (t k) := by
    have first : (∏ k, f k (t k)) = if t i = a then 1 else 0 := by simp [f]
    have second : (∏ k, g k (t k)) = if t j = b then 1 else 0 := by simp [g]
    simp only [w, Finset.prod_mul_distrib, first, second]
    by_cases hi : t i = a <;> by_cases hj : t j = b <;> simp [hi, hj]
  rw [rowPairMass_atom]
  simp only [factor, ← Fintype.prod_sum]
  have each (k : I) :
      (∑ x, w k x) = (if k = i then p i a else 1) * (if k = j then p j b else 1) := by
    by_cases hi : k = i
    · subst k
      simp [w, f, g, ne, mul_ite]
    · by_cases hj : k = j
      · subst k
        simp [w, f, g, hi, mul_ite]
      · simp [w, f, g, hi, hj, hn.sum_eq_one]
  simp only [each, Finset.prod_mul_distrib]
  simp

omit [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V] in
private theorem reach_after_delete_cases {G : SimpleGraph I} (u v : I) {i j : I}
    (walk : G.Walk i j) :
    let H := G.deleteEdges {s(u,v)}
    H.Reachable i j ∨ (H.Reachable i u ∧ H.Reachable v j) ∨
      (H.Reachable i v ∧ H.Reachable u j) := by
  let H := G.deleteEdges {s(u,v)}
  change H.Reachable i j ∨ _ ∨ _
  induction walk with
  | nil => exact Or.inl .rfl
  | @cons i k j adjacent tail ih =>
    by_cases kept : H.Adj i k
    · rcases ih with same | ⟨iu, vj⟩ | ⟨iv, uj⟩
      · exact Or.inl (kept.reachable.trans same)
      · exact Or.inr (Or.inl ⟨kept.reachable.trans iu, vj⟩)
      · exact Or.inr (Or.inr ⟨kept.reachable.trans iv, uj⟩)
    · have removed : s(i,k) = s(u,v) := by
        by_contra ne
        exact kept (deleteEdges_adj.mpr ⟨adjacent, ne⟩)
      rcases Sym2.eq_iff.mp removed with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rcases ih with same | ⟨_, vj⟩ | ⟨_, uj⟩
        · exact Or.inr (Or.inl ⟨.rfl, same⟩)
        · exact Or.inr (Or.inl ⟨.rfl, vj⟩)
        · exact Or.inl uj
      · rcases ih with same | ⟨_, vj⟩ | ⟨_, uj⟩
        · exact Or.inr (Or.inr ⟨.rfl, same⟩)
        · exact Or.inl vj
        · exact Or.inr (Or.inr ⟨.rfl, uj⟩)

omit [Fintype I] [Fintype V] [DecidableEq V] in
private theorem simple_path_across_bridge {G H : SimpleGraph I} (sub : H ≤ G) {i u v j : I}
    (edge : G.Adj u v) (cut : ¬ H.Reachable u v)
    (left : H.Walk i u) (right : H.Walk v j) (hl : left.IsPath) (hr : right.IsPath) :
    ((left.mapLe sub).append (.cons edge (right.mapLe sub))).IsPath := by
  refine (Walk.isPath_append _ _).mpr ⟨hl.mapLe sub, ?_, ?_⟩
  · simpa using hr.mapLe sub
  · apply List.disjoint_left.mpr
    intro x hx hy
    have li : x ∈ left.support := by simpa using hx
    have ri : x ∈ right.support := by simpa using hy
    have fromLeft := left.reachable.symm.trans (left.takeUntil x li).reachable
    have fromRight := (right.takeUntil x ri).reachable
    exact cut (fromLeft.trans fromRight.symm)

/-- In the Markov forest glued law, a connected pair has the endpoint table
of its simple path, and pairs in disjoint components are independent. -/
structure ForestPathJointTable (G : SimpleGraph I) (p : I → V → ℝ) (K : I → I → V → V → ℝ)
    (m : Row I V → ℝ) : Prop extends JointTable G p K m where
  path : ∀ {i j : I} (w : G.Walk i j), w.IsPath →
    rowPairMass m i j = pathEndpointTable p K w
  separate : ∀ i j, ¬ G.Reachable i j →
    rowPairMass m i j = fun a b => p i a * p j b

/-- Glue compatible edge laws by repeatedly joining the bridge endpoint
fibers. The construction realizes the exact Markov table on every forest
path and keeps distinct components independent. -/
theorem forest_gluing_with_path_endpoints (G : SimpleGraph I) (acyc : G.IsAcyclic) (p : I → V → ℝ)
    (hn : IsRowStochastic p) (K : I → I → V → V → ℝ)
    (coupled : ∀ i j, G.Adj i j → IsCoupling (p i) (p j) (K i j))
    (transpose : ∀ i j, G.Adj i j → ∀ a b, K j i b a = K i j a b) :
    ∃ m, ForestPathJointTable G p K m := by
  have norm : ∀ i, ∑ a, p i a=1 := hn.sum_eq_one
  replace hn : ∀ i a, 0 ≤ p i a := hn.nonneg
  classical
  induction G using WellFoundedLT.induction with
  | ind G ih =>
    by_cases has : ∃ u v, G.Adj u v
    · obtain ⟨u,v,adj⟩ := has
      let H := G.deleteEdges {s(u,v)}
      have sub : H ≤ G := G.deleteEdges_le _
      have cut : ¬ H.Reachable u v := (isAcyclic_iff_forall_adj_isBridge.mp acyc adj)
      have smaller : H < G := lt_of_le_of_ne sub (fun eq => cut (eq ▸ adj.reachable))
      obtain ⟨l, hlPath⟩ := ih H smaller (acyc.anti sub) (fun i j h => coupled i j (sub h))
        (fun i j h => transpose i j (sub h))
      have hl := hlPath.toJointTable
      have connector := coupled u v adj
      have atEdge := connector
      rw [← hl.coordinate u,← hl.coordinate v] at atEdge
      let W := markovOutcomeLift (fun r : Row I V => r u) (fun r : Row I V => r v) l l (K u v)
      have hW : IsCoupling l l W := markovOutcomeLift_isCoupling _ _ hl.nonneg hl.nonneg atEdge
      have pair : outcomeTable (fun r : Row I V => r u) (fun r : Row I V => r v) W = K u v :=
        outcomeTable_markovOutcomeLift_self _ _ _ _ _ atEdge
      let join (z : Row I V × Row I V) (i : I) := if H.Reachable u i then z.1 i else z.2 i
      let m := pushMass join (fun z => W z.1 z.2)
      have moment (f : Row I V → ℝ) : ∑ r, m r * f r =
          ∑ a, ∑ b, W a b * f (join (a,b)) := by
        rw [pushMass_integral, Fintype.sum_prod_type]
      have left (f : Row I V → ℝ) : ∑ a, ∑ b, W a b*f a = ∑ a, l a*f a := by
        simp only [← Finset.sum_mul,hW.row]
      have right (f : Row I V → ℝ) : ∑ a, ∑ b, W a b*f b = ∑ b, l b*f b := by
        rw [Finset.sum_comm]; simp only [← Finset.sum_mul,hW.col]
      have cross (f : V → V → ℝ) :
          ∑ r, m r * f (r u) (r v) = ∑ x, ∑ y, K u v x y * f x y := by
        rw [moment,← pair,Coupling.outcomeTable_integral]
        simp [join,cut]
      have joint : JointTable G p K m := by
        refine ⟨⟨pushMass_nonneg join (fun z => hW.nonneg z.1 z.2), ?_⟩, ?_, ?_⟩
        · rw [pushMass_sum,Fintype.sum_prod_type]; simpa only [hW.row] using hl.norm
        · intro i f; rw [moment]
          by_cases side : H.Reachable u i
          · simpa only [join,side,ite_true,left] using hl.vertex i f
          · simpa only [join,side,ite_false,right] using hl.vertex i f
        · intro i j a f
          by_cases old : H.Adj i j
          · have same := fun (hi : H.Reachable u i) => hi.trans old.reachable
            have back := fun (hj : H.Reachable u j) => hj.trans old.symm.reachable
            rw [moment]
            by_cases hi : H.Reachable u i
            · simpa only [join,hi,same hi,ite_true,left] using hl.edge i j old f
            · simpa only [join,hi,mt back hi,ite_false,right] using hl.edge i j old f
          · have removed : s(i,j)=s(u,v) := by
              by_contra ne
              exact old (deleteEdges_adj.mpr ⟨a,ne⟩)
            rcases Sym2.eq_iff.mp removed with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
            · exact cross f
            · rw [Finset.sum_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset V))]
              simpa only [transpose _ _ adj] using cross (fun a b => f b a)
      have inherited (i j : I) (same : H.Reachable u i ↔ H.Reachable u j) :
          rowPairMass m i j = rowPairMass l i j := by
        funext a b
        rw [rowPairMass_atom m, moment, rowPairMass_atom l]
        let f (r : Row I V) : ℝ := if r i = a ∧ r j = b then 1 else 0
        by_cases hi : H.Reachable u i
        · have hj := same.mp hi
          simpa only [join, hi, hj, ite_true, f] using left f
        · have hj : ¬ H.Reachable u j := fun hr => hi (same.mpr hr)
          simpa only [join, hi, hj, ite_false, f] using right f
      have crossed (i j : I) (hi : H.Reachable u i) (hj : ¬ H.Reachable u j) :
          rowPairMass m i j = markovCompose (p v)
            (markovCompose (p u) (rowPairMass l i u) (K u v)) (rowPairMass l v j) := by
        have eval : rowPairMass m i j = outcomeTable (fun r : Row I V => r i) (fun r => r j) W := by
          funext a b
          rw [rowPairMass_atom, moment, outcomeTable_atom]
          simp only [join, hi, hj, ite_true, ite_false]
        rw [eval]
        unfold W
        rw [outcomeTable_markovOutcomeLift, hl.coordinate u, hl.coordinate v]
        rfl
      have oldPath (i j : I) (w : G.Walk i j) (hw : w.IsPath) (same : H.Reachable i j) :
          rowPairMass m i j = pathEndpointTable p K w := by
        obtain ⟨candidate⟩ := same
        have same := candidate.reachable
        let a := candidate.toPath
        let _ : Subsingleton (G.Path i j) := acyc.subsingleton_path i j
        have unique : a.val.mapLe sub = w := congrArg Subtype.val
          (Subsingleton.elim (⟨a.val.mapLe sub, a.property.mapLe sub⟩ : G.Path i j) ⟨w, hw⟩)
        rw [inherited i j ⟨fun h => h.trans same, fun h => h.trans same.symm⟩,
          ← unique, pathEndpointTable_mapLe]
        exact hlPath.path a.val a.property
      have crossPath (i j : I) (hi : H.Reachable u i) (hvj : H.Reachable v j)
          (w : G.Walk i j) (hw : w.IsPath) :
          rowPairMass m i j = pathEndpointTable p K w := by
        have hj : ¬ H.Reachable u j := fun h => cut (h.trans hvj.symm)
        obtain ⟨leftWalk⟩ := hi.symm
        obtain ⟨rightWalk⟩ := hvj
        let a := leftWalk.toPath
        let b := rightWalk.toPath
        let bridge : G.Walk i j := (a.val.mapLe sub).append (.cons adj (b.val.mapLe sub))
        have simple : bridge.IsPath :=
          simple_path_across_bridge sub adj cut a.val b.val a.property b.property
        let _ : Subsingleton (G.Path i j) := acyc.subsingleton_path i j
        have unique : bridge = w := congrArg Subtype.val
          (Subsingleton.elim (⟨bridge, simple⟩ : G.Path i j) ⟨w, hw⟩)
        rw [crossed i j hi hj, hlPath.path a.val a.property, hlPath.path b.val b.property, ← unique]
        unfold bridge
        rw [pathEndpointTable_append p K hn coupled, pathEndpointTable,
          pathEndpointTable_mapLe, pathEndpointTable_mapLe, markovCompose_assoc]
      have independentCrossed (i j : I) (hi : H.Reachable u i) (hj : ¬ H.Reachable u j)
          (separate : ¬ G.Reachable i j) :
          rowPairMass m i j = fun a b => p i a * p j b := by
        have hvj : ¬ H.Reachable v j := fun hv =>
          separate ((hi.symm.mono sub).trans (adj.reachable.trans (hv.mono sub)))
        rw [crossed i j hi hj, hlPath.separate v j hvj]
        exact markovCompose_independent_right
          (isCoupling_markovCompose (hl.rowPair_isCoupling i u) connector) (p j)
      refine ⟨m, ⟨joint, ?_, ?_⟩⟩
      · intro i j w hw
        rcases reach_after_delete_cases u v w with same | ⟨iu, vj⟩ | ⟨iv, uj⟩
        · exact oldPath i j w hw same
        · exact crossPath i j iu.symm vj w hw
        · have reverse := crossPath j i uj iv.symm w.reverse hw.reverse
          funext a b
          rw [rowPairMass_swap m i j a b, reverse, pathEndpointTable_reverse p K hn coupled transpose]
      · intro i j apart
        have oldApart : ¬ H.Reachable i j := fun h => apart (h.mono sub)
        by_cases hi : H.Reachable u i <;> by_cases hj : H.Reachable u j
        · rw [inherited i j ⟨fun _ => hj, fun _ => hi⟩, hlPath.separate i j oldApart]
        · exact independentCrossed i j hi hj apart
        · have reverse := independentCrossed j i hj hi (fun h => apart h.symm)
          funext a b
          rw [rowPairMass_swap m i j a b, reverse, mul_comm]
        · rw [inherited i j ⟨fun h => (hi h).elim, fun h => (hj h).elim⟩,
            hlPath.separate i j oldApart]
    · let m : Row I V → ℝ := fun t => ∏ i, p i (t i)
      have joint : JointTable G p K m := by
        refine ⟨⟨fun t => Finset.prod_nonneg (fun i _ => hn i (t i)), ?_⟩,
          independent_marginal p norm, fun i j h => (has ⟨i, j, h⟩).elim⟩
        unfold m
        rw [← Fintype.prod_sum p]
        simp [norm]
      refine ⟨m, ⟨joint, ?_, ?_⟩⟩
      · intro i j w _
        cases w with
        | nil =>
          unfold rowPairMass pathEndpointTable
          rw [← joint.coordinate i]
          exact repeat_readout_diagonal (fun r : Row I V => r i) m
        | cons adj _ => exact (has ⟨_, _, adj⟩).elim
      · intro i j apart
        have ne : i ≠ j := fun h => apart (h ▸ Reachable.rfl)
        funext a b
        exact rowPairMass_independent p norm i j ne a b

/-- There is no obstruction beyond consistency of the one-site marginals on
an acyclic graph. Opposite orientations describe the same pair law. -/
theorem forest_gluing (G : SimpleGraph I) (acyc : G.IsAcyclic) (p : I → V → ℝ)
    (hn : IsRowStochastic p) (K : I → I → V → V → ℝ)
    (coupled : ∀ i j, G.Adj i j → IsCoupling (p i) (p j) (K i j))
    (transpose : ∀ i j, G.Adj i j → ∀ a b, K j i b a = K i j a b) :
    ∃ m, JointTable G p K m := by
  obtain ⟨m, ht⟩ := forest_gluing_with_path_endpoints G acyc p hn K coupled transpose
  exact ⟨m, ht.toJointTable⟩

end WhichStep.Basic.Compatibility

end

section

/-! ## Laws on tables with prescribed marginals

When each marginal is normalized, the table law needs one expectation constraint for every
outcome other than a chosen reference outcome in each coordinate.
-/

namespace WhichStep.Basic.Compatibility

open Set
open Probability (pushMass pushMass_sum)
open Probability (IsProbVec)

variable {I : Type*} [Fintype I] [DecidableEq I] {V : I → Type*}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

abbrev CoordinateProbe (base : ∀ i, V i) := (i : I) × {a : V i // a ≠ base i}

def coordinateFeature (base : ∀ i, V i) (r : ∀ i, V i) (d : CoordinateProbe base) : ℝ :=
  if r d.1=d.2.1 then 1 else 0

/-- The full calibrated probability polytope on all deterministic response maps. -/
def tablePolytope (p : (i : I) → V i → ℝ) : Set ((∀ i, V i) → ℝ) :=
  {m | (∀ r, 0≤m r) ∧ (∑ r, m r=1) ∧ ∀ i a, pushMass (fun r => r i) m a=p i a}

theorem tablePolytope_eq_moments (base : ∀ i, V i) (p : (i : I) → V i → ℝ)
    (norm : ∀ i, ∑ a, p i a=1) :
    tablePolytope p = momentPolytope (coordinateFeature base) (fun d => p d.1 d.2.1) := by
  classical
  ext m
  constructor
  · rintro ⟨nn,n,coord⟩
    exact ⟨⟨nn,n⟩,fun ⟨i,a,_⟩ => by simpa [coordinateFeature,mul_ite,pushMass] using coord i a⟩
  · rintro ⟨⟨nn,n⟩,mom⟩
    refine ⟨nn,n,fun i a => ?_⟩
    let q := pushMass (fun r : ∀ i,V i => r i) m
    have qn : ∑ a, q a=1 := (pushMass_sum _ _).trans n
    have agree (x : V i) (hx : x≠base i) : q x=p i x := by
      simpa [coordinateFeature,mul_ite,pushMass,q] using mom ⟨i,x,hx⟩
    by_cases h : a=base i
    · subst a
      have rest : ∑ x ∈ Finset.univ.erase (base i), q x = ∑ x ∈ Finset.univ.erase (base i), p i x :=
        Finset.sum_congr rfl fun x hx => agree x (Finset.mem_erase.mp hx).1
      have A := Finset.sum_erase_add (s := Finset.univ) q (Finset.mem_univ (base i))
      have B := Finset.sum_erase_add (s := Finset.univ) (p i) (Finset.mem_univ (base i))
      change q (base i)=_
      linarith [norm i]
    · exact agree a h

/-- Choosing an answer independently at each input is a calibrated law on tables.
The explicit product assigns positive mass simultaneously to all supported tables. -/
theorem independent_mem_tablePolytope (p : (i : I) → V i → ℝ)
    (nn : ∀ i, IsProbVec (p i)) :
    (fun r => ∏ i, p i (r i)) ∈ tablePolytope p := by
  have norm : ∀ i, ∑ a, p i a=1 := fun i => (nn i).sum_eq_one
  replace nn : ∀ i a, 0≤p i a := fun i => (nn i).nonneg
  classical
  refine ⟨fun r => Finset.prod_nonneg fun i _ => nn i (r i), ?_, ?_⟩
  · rw [← Fintype.prod_sum p]; simp [norm]
  · intro i a
    let w := Function.update p i (fun x => if x=a then p i x else 0)
    have eq (r : ∀ i,V i) : (∏ j, w j (r j)) = if r i=a then ∏ j, p j (r j) else 0 := by
      have rest : (∏ j ∈ Finset.univ.erase i, w j (r j)) = ∏ j ∈ Finset.univ.erase i, p j (r j) :=
        Finset.prod_congr rfl fun j hj => by simp [w,Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [← Finset.mul_prod_erase Finset.univ (fun j => w j (r j)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun j => p j (r j)) (Finset.mem_univ i), rest]
      simp [w,ite_mul]
    simp only [pushMass,← eq,← Fintype.prod_sum w]
    rw [Finset.prod_eq_single i]
    · simp [w]
    · intro j _ ne; simp [w,ne,norm]
    · simp

/-- Independent responses always supply an element of the calibrated polytope. -/
theorem tablePolytope_nonempty (p : (i : I) → V i → ℝ) (nn : ∀ i, IsProbVec (p i)) :
    (tablePolytope p).Nonempty :=
  ⟨_, independent_mem_tablePolytope p nn⟩

theorem tablePolytope_compact (base : ∀ i,V i) (p : (i : I) → V i → ℝ) (n : ∀ i, ∑ a, p i a=1) :
    IsCompact (tablePolytope p) := by
  rw [tablePolytope_eq_moments base p n]
  exact momentPolytope_compact _ _

end WhichStep.Basic.Compatibility

end

section

/-! ## Many variables with costs on pairs, as a linear program on small groups

The least expected cost over all joint laws of many variables is a linear program of exponential
size. If every pair with a cost lies in one of `n` groups and the groups are arranged like a tree,
the linear program `pairCostProgram` with one law for each group has the same values
(`pairCostProgramExact`). Its size is given in `pairCostProgramSize`.

*Why.* A solution of the program is a law for each group, and each group agrees with its parent on
the variables that it shares with earlier groups. Such laws come from one joint law of all variables
in the groups (`junction_tree_extension`). The variables outside the groups are drawn independently.
The total cost is a sum over the groups if each pair is paid in the first group that contains it.
-/

namespace WhichStep.Basic.Compatibility

open Finset
open Probability (IsProbVec IsRowStochastic isProbVec_pushMass pushMass pushMass_comp)
open Feasibility (LinearProgram.isFeasible_iff)

universe u v

variable {I : Type u} {V : Type v} [DecidableEq I] [Fintype V] [DecidableEq V] {rows : I → V → ℝ}
  {bags : ℕ → Finset I} {parent : ℕ → ℕ} {n : ℕ} {cost : I → I → V → V → ℝ}

omit [DecidableEq I] [Fintype V] [DecidableEq V] in
/-- An assignment agrees with one on fewer variables exactly when its restriction equals it. -/
theorem bagAgrees_iff {S B : Finset I} (sub : S ⊆ B) (x : BagRow V B) (s : BagRow V S) :
    BagAgrees x s ↔ bagRestrict sub x = s := by
  constructor
  · exact fun h => funext fun i => h i.1 (sub i.2) i.2
  · rintro rfl i hi hi'
    rfl

/-! ### Solutions of the program are laws of the groups that fit together -/

omit [DecidableEq V] in
/-- A sum over all unknowns that selects one group is a sum over this group. -/
private theorem sum_group (z : (Σ k : Fin n, BagRow V (bags k)) → ℝ) (k : Fin n)
    (P : (Σ k : Fin n, BagRow V (bags k)) → Prop) [DecidablePred P] :
    ∑ y, (if y.1 = k ∧ P y then 1 else 0) * z y = ∑ x, if P ⟨k, x⟩ then z ⟨k, x⟩ else 0 := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single k]
  · simp [ite_mul]
  · intro k' _ ne
    exact Finset.sum_eq_zero fun x _ => by simp [ne]
  · simp

/-- **The solutions of the program.** Laws of the groups solve the program exactly when they are
probability vectors with the given laws of the variables and every group agrees with its parent on
the variables that it shares with earlier groups. -/
theorem pairCostProgram_isFeasible_iff (running : BagRunningIntersection bags parent n)
    {law : (k : ℕ) → BagRow V (bags k) → ℝ} :
    (pairCostProgram rows bags parent n cost).IsFeasible (fun y => law y.1 y.2) ↔
      BagSeparatorCompatible bags parent n law ∧
        ∀ k < n, ∀ i : bags k, pushMass (fun x => x i) (law k) = rows i := by
  let z : (Σ k : Fin n, BagRow V (bags k)) → ℝ := fun y => law y.1 y.2
  let P := pairCostProgram rows bags parent n cost
  have total (k : Fin n) : ∑ y, P.eqRow (.inl k) y * z y = ∑ x, law k x := by
    simpa [P, pairCostProgram, z] using sum_group z k fun _ => True
  have margin (k : Fin n) (i : bags k) (a : V) :
      ∑ y, P.eqRow (.inr (.inl ⟨k, i, a⟩)) y * z y = pushMass (fun x => x i) (law k) a := by
    refine (sum_group z k fun y => ∀ h : i.1 ∈ bags y.1, y.2 ⟨i, h⟩ = a).trans ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [z]
    congr 1
    exact propext ⟨fun h => h i.2, fun h _ => h⟩
  have shared (k : Fin n) (pos : 0 < (k : ℕ)) (sub : bagSeparator bags k ⊆ bags (parent k))
      (s : BagRow V (bagSeparator bags k)) : ∑ y, P.eqRow (.inr (.inr ⟨k, s⟩)) y * z y =
        pushMass (bagRestrict sub) (law (parent k)) s -
          pushMass (bagRestrict inter_subset_right) (law k) s := by
    have below : parent k < n := (running k k.isLt pos).1.trans k.isLt
    have own : bagSeparator bags k ⊆ bags k := inter_subset_right
    change _ = _ - pushMass (bagRestrict own) (law k) s
    have old := sum_group z ⟨parent k, below⟩ fun y => BagAgrees y.2 s
    have new := sum_group z k fun y => BagAgrees y.2 s
    simp only [Fin.ext_iff, bagAgrees_iff sub, bagAgrees_iff own] at old new
    simp only [pushMass]
    rw [← old, ← new, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [P, pairCostProgram, pos.ne', ite_false, sub_mul, Fin.ext_iff]
  rw [LinearProgram.isFeasible_iff]
  constructor
  · rintro ⟨nonneg, eq, -⟩
    refine ⟨⟨fun k hk => ⟨fun x => nonneg ⟨⟨k, hk⟩, x⟩, ?_⟩,
      fun k hk pos sub => funext fun s => ?_⟩, fun k hk i => funext fun a => ?_⟩
    · exact (total ⟨k, hk⟩).symm.trans (eq (.inl ⟨k, hk⟩))
    · exact sub_eq_zero.mp ((shared ⟨k, hk⟩ pos sub s).symm.trans (eq (.inr (.inr ⟨⟨k, hk⟩, s⟩))))
    · exact (margin ⟨k, hk⟩ i a).symm.trans (eq (.inr (.inl ⟨⟨k, hk⟩, i, a⟩)))
  · rintro ⟨⟨prob, agree⟩, rowsEq⟩
    refine ⟨fun y => (prob y.1 y.1.isLt).nonneg _, ?_, fun e => e.elim⟩
    rintro (k | ⟨k, i, a⟩ | ⟨k, s⟩)
    · exact (total k).trans (prob k k.isLt).sum_eq_one
    · exact (margin k i a).trans (congrFun (rowsEq k k.isLt i) a)
    · by_cases first : (k : ℕ) = 0
      · simp [pairCostProgram, first]
      · have pos := Nat.pos_of_ne_zero first
        have sub := (running k k.isLt pos).2
        exact (shared k pos sub s).trans (sub_eq_zero.mpr (congrFun (agree k k.isLt pos sub) s))

/-- The values of the program are the costs of laws of the groups that fit together. -/
theorem pairCostProgram_values_eq_local [Fintype I]
    (running : BagRunningIntersection bags parent n) :
    (pairCostProgram rows bags parent n cost).values = junctionLocalCosts bags parent n
      (fun k p => ∀ i : bags k, pushMass (fun x => x i) p = rows i) (bagCost bags cost) := by
  have value (law : (k : ℕ) → BagRow V (bags k) → ℝ) :
      ∑ y : Σ k : Fin n, BagRow V (bags k), bagCost bags cost y.1 y.2 * law y.1 y.2 =
        junctionLocalValue bags n (bagCost bags cost) law := by
    rw [junctionLocalValue, Finset.sum_range, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => mul_comm _ _
  ext r
  constructor
  · rintro ⟨z, hz, rfl⟩
    -- the unknowns are the values of one law for each group
    let law (k : ℕ) (x : BagRow V (bags k)) : ℝ := if h : k < n then z ⟨⟨k, h⟩, x⟩ else 0
    have eq : z = fun y => law y.1 y.2 := by
      funext y
      simp [law]
    rw [eq] at hz ⊢
    obtain ⟨compatible, rowsEq⟩ := (pairCostProgram_isFeasible_iff running).mp hz
    exact ⟨law, compatible, rowsEq, (value law).symm⟩
  · rintro ⟨law, compatible, rowsEq, rfl⟩
    exact ⟨fun y => law y.1 y.2, (pairCostProgram_isFeasible_iff running).mpr ⟨compatible, rowsEq⟩,
      value law⟩

/-! ### Costs of joint laws -/

omit [Fintype V] [DecidableEq V] in
/-- If every pair with a cost lies in some group, the costs of the groups add up to the total cost
of an assignment. -/
theorem sum_bagCost [Fintype I]
    (covered : ∀ i j, cost i j ≠ 0 → ∃ k < n, i ∈ bags k ∧ j ∈ bags k) (x : I → V) :
    ∑ k ∈ range n, bagCost bags cost k (bagRead (bags k) x) =
      ∑ i, ∑ j, cost i j (x i) (x j) := by
  have members (k : ℕ) (f : I → ℝ) : ∑ i : bags k, f i = ∑ i, if i ∈ bags k then f i else 0 := by
    rw [Finset.sum_coe_sort (bags k) f, Finset.sum_ite_mem, univ_inter]
  have group (k : ℕ) : bagCost bags cost k (bagRead (bags k) x) =
      ∑ i, ∑ j, if i ∈ bags k ∧ j ∈ bags k then
        if ∃ l < k, i ∈ bags l ∧ j ∈ bags l then 0 else cost i j (x i) (x j) else 0 := by
    let c (i j : I) : ℝ := if ∃ l < k, i ∈ bags l ∧ j ∈ bags l then 0 else cost i j (x i) (x j)
    calc bagCost bags cost k (bagRead (bags k) x) = ∑ i : bags k, ∑ j : bags k, c i j := rfl
      _ = ∑ i : bags k, ∑ j, if j ∈ bags k then c i j else 0 :=
        Finset.sum_congr rfl fun i _ => members k (c i)
      _ = ∑ i, if i ∈ bags k then ∑ j, (if j ∈ bags k then c i j else 0) else 0 :=
        members k fun i => ∑ j, if j ∈ bags k then c i j else 0
      _ = _ := Finset.sum_congr rfl fun i _ => by by_cases hi : i ∈ bags k <;> simp [hi, c]
  simp only [group]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases some : ∃ k, k < n ∧ i ∈ bags k ∧ j ∈ bags k
  · -- the pair is paid in the first group that contains it
    obtain ⟨lt, both⟩ := Nat.find_spec some
    rw [Finset.sum_eq_single (Nat.find some), ite_eq_left both, ite_eq_right]
    · rintro ⟨l, hl, mem⟩
      exact Nat.find_min some hl ⟨hl.trans lt, mem⟩
    · intro k hk ne
      by_cases mem : i ∈ bags k ∧ j ∈ bags k
      · have le := Nat.find_min' some ⟨Finset.mem_range.mp hk, mem⟩
        rw [ite_eq_left mem, ite_eq_left ⟨_, lt_of_le_of_ne le ne.symm, both⟩]
      · exact ite_eq_right mem
    · exact fun off => (off (Finset.mem_range.mpr lt)).elim
  · have free : cost i j = 0 := by
      by_contra ne
      obtain ⟨k, hk, mem⟩ := covered i j ne
      exact some ⟨k, hk, mem⟩
    simp [free]

omit [Fintype V] in
/-- A map into a type with one element carries every law to the law of this element. -/
private theorem pushMass_of_subsingleton {X Y : Type*} [Fintype X] [DecidableEq Y] [Subsingleton Y]
    (f : X → Y) {p : X → ℝ} (hp : IsProbVec p) (y : Y) : pushMass f p y = 1 := by
  rw [← hp.sum_eq_one, pushMass]
  exact Finset.sum_congr rfl fun x _ => ite_eq_left (Subsingleton.elim _ _)

/-- Laws of two disjoint groups are the laws of the two groups under one joint law. -/
private theorem exists_joint_of_disjoint [Fintype I] [Nonempty V] {U W : Finset I}
    (disjoint : Disjoint U W) {p : BagRow V U → ℝ} {q : BagRow V W → ℝ} (hp : IsProbVec p)
    (hq : IsProbVec q) : ∃ M : (I → V) → ℝ, IsProbVec M ∧ pushMass (bagRead U) M = p ∧
      pushMass (bagRead W) M = q := by
  let two : ℕ → Finset I
    | 0 => U
    | _ + 1 => W
  let law : (k : ℕ) → BagRow V (two k) → ℝ
    | 0 => p
    | _ + 1 => q
  have empty : bagSeparator two 1 = ∅ := by
    simpa [bagSeparator, precedingBags, two] using Finset.disjoint_iff_inter_eq_empty.mp disjoint
  have running : BagRunningIntersection two (fun _ => 0) 2 := by
    intro k hk pos
    obtain rfl : k = 1 := by omega
    exact ⟨one_pos, by simp [empty]⟩
  have prob : ∀ k, IsProbVec (law k)
    | 0 => hp
    | _ + 1 => hq
  have compatible : BagSeparatorCompatible two (fun _ => 0) 2 law := by
    refine ⟨fun k _ => prob k, fun k hk pos sub => ?_⟩
    obtain rfl : k = 1 := by omega
    have : IsEmpty (bagSeparator two 1) := by
      rw [empty]
      infer_instance
    exact funext fun s => (pushMass_of_subsingleton _ (prob 0) s).trans
      (pushMass_of_subsingleton _ (prob 1) s).symm
  obtain ⟨M, hM, read⟩ := (junction_tree_extension two (fun _ => 0) 2 law running).mp compatible
  exact ⟨M, hM, read 0 (by omega), read 1 (by omega)⟩

/-- **Variables outside the groups.** A joint law whose groups have the given laws of their
variables can be changed outside the groups such that all variables have their given laws. The laws
of the groups stay the same. -/
theorem exists_law_with_rows [Fintype I] [Nonempty V] (hrows : IsRowStochastic rows)
    {μ : (I → V) → ℝ} (hμ : IsProbVec μ)
    (given : ∀ k < n, ∀ i ∈ bags k, pushMass (fun x => x i) μ = rows i) :
    ∃ M : (I → V) → ℝ, IsProbVec M ∧ (∀ i, pushMass (fun x => x i) M = rows i) ∧
      ∀ k < n, pushMass (bagRead (bags k)) M = pushMass (bagRead (bags k)) μ := by
  obtain ⟨m, hm⟩ := tablePolytope_nonempty rows hrows
  have prob : IsProbVec m := ⟨hm.1, hm.2.1⟩
  let U := precedingBags bags n
  -- glue the law of the variables in the groups and that of the others
  obtain ⟨M, hM, inside, outside⟩ := exists_joint_of_disjoint (disjoint_compl_right (a := U))
    (isProbVec_pushMass (bagRead U) hμ) (isProbVec_pushMass (bagRead Uᶜ) prob)
  have entry (B : Finset I) (i : B) (ν : (I → V) → ℝ) :
      pushMass (fun x => x i.1) ν = pushMass (fun x => x i) (pushMass (bagRead B) ν) := by
    rw [pushMass_comp]
    rfl
  refine ⟨M, hM, fun i => ?_, fun k hk => ?_⟩
  · by_cases hi : i ∈ U
    · obtain ⟨k, hk, mem⟩ := Finset.mem_biUnion.mp hi
      rw [entry U ⟨i, hi⟩ M, inside, ← entry U ⟨i, hi⟩ μ]
      exact given k (Finset.mem_range.mp hk) i mem
    · have hi' : i ∈ Uᶜ := Finset.mem_compl.mpr hi
      rw [entry Uᶜ ⟨i, hi'⟩ M, outside, ← entry Uᶜ ⟨i, hi'⟩ m]
      exact funext (hm.2.2 i)
  · have sub : bags k ⊆ U := Finset.subset_biUnion_of_mem bags (Finset.mem_range.mpr hk)
    have restrict (ν : (I → V) → ℝ) :
        pushMass (bagRead (bags k)) ν = pushMass (bagRestrict sub) (pushMass (bagRead U) ν) := by
      rw [pushMass_comp]
      rfl
    rw [restrict, restrict, inside]

/-- **The program on small groups is exact.** If the groups are arranged like a tree and every pair
with a cost lies in some group, the values of the linear program of the groups are the expected
costs that occur over all joint laws of the variables. -/
theorem pairCostProgramExact : PairCostProgramExact.{u, v} := by
  intro I V _ _ _ _ _ rows hrows bags parent n running cost covered
  have value (μ : (I → V) → ℝ) : junctionJointValue bags n (bagCost bags cost) μ =
      ∑ x, μ x * ∑ i, ∑ j, cost i j (x i) (x j) := by
    simp only [junctionJointValue, sum_bagCost covered]
  have entry (k : ℕ) (i : bags k) (ν : (I → V) → ℝ) :
      pushMass (fun x => x i) (pushMass (bagRead (bags k)) ν) = pushMass (fun x => x i.1) ν := by
    rw [pushMass_comp]
    rfl
  rw [pairCostProgram_values_eq_local running, ← junction_menu_exact _ _ _ _ _ running]
  ext r
  constructor
  · rintro ⟨μ, ⟨hμ, allowed⟩, rfl⟩
    obtain ⟨M, hM, given, same⟩ := exists_law_with_rows hrows hμ (bags := bags) (n := n)
      fun k hk i hi => (entry k ⟨i, hi⟩ μ).symm.trans (allowed k hk ⟨i, hi⟩)
    refine ⟨M, hM, given, ?_⟩
    rw [← value, junctionJointValue_eq_local, junctionJointValue_eq_local]
    refine Finset.sum_congr rfl fun k hk => ?_
    dsimp only
    rw [same k (Finset.mem_range.mp hk)]
  · rintro ⟨μ, hμ, given, rfl⟩
    exact ⟨μ, ⟨hμ, fun k _ i => (entry k i μ).trans (given i)⟩, value μ⟩

/-- **The size of the program.** -/
theorem pairCostProgramSize : PairCostProgramSize.{u, v} := by
  intro I V _ _ _ _ bags n w width
  have group {B : Finset I} (card : #B ≤ w) :
      Fintype.card (BagRow V B) ≤ Fintype.card V ^ w := by
    rw [card_bagRow]
    exact Nat.pow_le_pow_right Fintype.card_pos card
  have groups {F : Fin n → Type _} [∀ k, Fintype (F k)] {c : ℕ} (le : ∀ k, Fintype.card (F k) ≤ c) :
      Fintype.card (Σ k, F k) ≤ n * c := by
    rw [Fintype.card_sigma]
    refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => le k).trans_eq ?_
    simp
  refine ⟨groups fun k => group (width k k.isLt), ?_, fun rows parent cost e z => ?_⟩
  · have margins := groups (F := fun k : Fin n => bags k × V) (c := w * Fintype.card V) fun k => by
      rw [Fintype.card_prod, Fintype.card_coe]
      exact Nat.mul_le_mul_right _ (width k k.isLt)
    have shared := groups (F := fun k : Fin n => BagRow V (bagSeparator bags k)) fun k =>
      group ((card_le_card inter_subset_right).trans (width k k.isLt))
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]
    calc _ ≤ n + (n * (w * Fintype.card V) + n * Fintype.card V ^ w) := by gcongr
      _ = _ := by ring
  · rcases e with k | e | e
    · simp only [pairCostProgram]
      split <;> simp
    · simp only [pairCostProgram]
      split <;> simp
    · simp only [pairCostProgram]
      split_ifs <;> norm_num

end WhichStep.Basic.Compatibility

end

section

/-! ## Simultaneous attainable posterior rows from one fresh source

Fix the factual context at a step and the token observed at that context.
Every counterfactual context in the reachable subtree is a leaf of the
same star. The leaves may specify their conditional token laws
independently, subject to their individual sharp row capacities.

The index type may list contexts or distinct next-token distributions.
The factual index must differ from all selected leaves, and different
selected laws must be assigned separate coordinates in the
distribution-reading application.
-/

namespace WhichStep.Basic.Compatibility

open SimpleGraph
open Probability (IsCoupling pushMass pushMass_nonneg)
open Probability (IsRowStochastic)

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

/-- The joint law of two responses drawn from the same fresh table. -/
def pairMass (m : (I → V) → ℝ) (i j : I) (a b : V) : ℝ :=
  pushMass (fun r : I → V => (r i, r j)) m (a, b)

theorem pair_coupled {p : I → V → ℝ} {m : (I → V) → ℝ} (valid : m ∈ tablePolytope p) (i j : I) :
    IsCoupling (p i) (p j) (pairMass m i j) := by
  refine ⟨fun a b => pushMass_nonneg _ valid.1 _, fun a => ?_, fun b => ?_⟩
  · unfold pairMass pushMass
    rw [Finset.sum_comm]
    simpa [Prod.ext_iff, ite_and, Finset.sum_ite_irrel, pushMass] using valid.2.2 i a
  · unfold pairMass pushMass
    rw [Finset.sum_comm]
    simpa [Prod.ext_iff, and_comm, ite_and, Finset.sum_ite_irrel, pushMass] using valid.2.2 j b

/-- Gluing the selected leaves of a star realizes all their pair laws
in one calibrated response table. All unselected coordinates also get
their prescribed marginal. -/
theorem complete_star (p : I → V → ℝ) (nonneg : IsRowStochastic p)
    (center : I) (leaves : Finset I) (distinct : center ∉ leaves)
    (K : I → V → V → ℝ) (coupled : ∀ j ∈ leaves, IsCoupling (p center) (p j) (K j)) :
    ∃ m ∈ tablePolytope p, ∀ j ∈ leaves, pairMass m center j = K j := by
  have norm : ∀ i, ∑ a, p i a = 1 := nonneg.sum_eq_one
  replace nonneg : ∀ i a, 0 ≤ p i a := nonneg.nonneg
  let fallback (j : I) (a b : V) := p center a * p j b
  have fallback_valid (j : I) : IsCoupling (p center) (p j) (fallback j) := by
    refine ⟨fun a b => mul_nonneg (nonneg _ _) (nonneg _ _), fun a => ?_, fun b => ?_⟩
    · simp [fallback, ← Finset.mul_sum, norm]
    · simp [fallback, ← Finset.sum_mul, norm]
  let extended (j : I) : V → V → ℝ := if j ∈ leaves then K j else fallback j
  have law (j : I) : IsCoupling (p center) (p j) (extended j) := by
    by_cases h : j ∈ leaves
    · simpa [extended, h] using coupled j h
    · simpa [extended, h] using fallback_valid j
  let oriented (i j : I) (a b : V) :=
    if i = center then extended j a b else extended i b a
  obtain ⟨m, hm⟩ := forest_gluing (starGraph center) (isAcyclic_starGraph _) p (IsRowStochastic.mk nonneg norm) oriented
    (by
      intro i j adj
      rcases starGraph_adj.mp adj with ⟨ne, hi | hj⟩
      · subst i
        simpa [oriented] using law j
      · subst j
        simpa [oriented, ne] using (law i).transpose)
    (by
      intro i j adj a b
      rcases starGraph_adj.mp adj with ⟨ne, hi | hj⟩
      · subst i
        simp [oriented, Ne.symm ne]
      · subst j
        simp [oriented, ne])
  refine ⟨m, ⟨hm.nonneg, hm.norm, fun i a => congrFun (hm.coordinate i) a⟩, ?_⟩
  intro j hj
  have different : j ≠ center := fun eq => distinct (eq ▸ hj)
  have edge : (starGraph center).Adj center j := starGraph_adj.mpr ⟨different.symm, Or.inl rfl⟩
  funext a b
  simpa [pairMass, oriented, extended, hj] using hm.pair edge a b

/-- At one time step, the exact identified
set for every posterior row around the fixed factual context. The
right side has one constraint per leaf and no restriction linking
two different leaves. -/
theorem star_posterior_iff (p : I → V → ℝ) (nonneg : IsRowStochastic p)
    (center : I) (leaves : Finset I) (distinct : center ∉ leaves)
    (observed : V) (pos : 0 < p center observed) (rows : I → V → ℝ) :
    (∃ m ∈ tablePolytope p, ∀ j ∈ leaves, ∀ b,
      pairMass m center j observed b / p center observed = rows j b) ↔
    (∀ j ∈ leaves, (∀ b, 0 ≤ rows j b ∧ rows j b ≤ p j b / p center observed) ∧
      ∑ b, rows j b = 1) := by
  have norm : ∀ i, ∑ a, p i a = 1 := nonneg.sum_eq_one
  replace nonneg : ∀ i a, 0 ≤ p i a := nonneg.nonneg
  constructor
  · rintro ⟨m, valid, hit⟩ j hj
    exact (Coupling.sharp_conditional_law (nonneg center) ((norm center).trans (norm j).symm)
      observed pos).mp ⟨pairMass m center j, pair_coupled valid center j, hit j hj⟩
  · intro valid
    have pick (j : I) : ∃ K : V → V → ℝ, IsCoupling (p center) (p j) K ∧
        (j ∈ leaves → ∀ b, K observed b / p center observed = rows j b) := by
      by_cases h : j ∈ leaves
      · obtain ⟨K, hK, hit⟩ := (Coupling.sharp_conditional_law (nonneg center)
            ((norm center).trans (norm j).symm) observed pos).mpr (valid j h)
        exact ⟨K, hK, fun _ => hit⟩
      · obtain ⟨K, hK⟩ := Probability.exists_coupling (nonneg center) (nonneg j)
          ((norm center).trans (norm j).symm)
        exact ⟨K, hK, fun hj => (h hj).elim⟩
    choose K hK hit using pick
    obtain ⟨m, hm, pair⟩ := complete_star p (IsRowStochastic.mk nonneg norm) center leaves distinct K (fun j _ => hK j)
    exact ⟨m, hm, fun j hj b => by rw [pair j hj]; exact hit j hj b⟩

end WhichStep.Basic.Compatibility

end

section

/-! ## The weights of a vertex have small denominators

Fix `d` expected values of functions with the values `0` and `1`, and let all of them be multiples
of `1 / q`. The probability laws with these expected values form a polytope. A vertex of this
polytope is given by its support, because its weights solve a linear system with entries `0` and
`1`. By Cramer's rule all its weights are multiples of `1 / (Δ q)`, where `Δ` is a determinant with
entries `0` and `1`, so `0 < Δ ≤ (d + 1)!`. So the weights can be written down with numbers whose
length is bounded by a polynomial in `d` and in the length of `q`.

* `exists_submatrix_det_ne_zero`: independent columns have a square part with determinant not zero.
* `vertex_weights_eq_div`: the weights of a vertex of a set of laws with given expected values.
* `cappedPolytope`, `tight_of_vertex`: for upper bounds instead of values, a vertex is also a vertex
  of the laws that attain the bounds that it attains.
* `capped_vertex_atom_bound`, `capped_vertex_weights_eq_div`: so it has at most `d + 1` atoms, and
  its weights have small denominators, too.
-/

namespace WhichStep.Basic.Compatibility

open Matrix Set
open Decision (isCompact_setOf_isProbVec)
open Probability (IsProbVec)
open scoped Nat

/-- **A square part with determinant not zero.** If the columns of a matrix over a field are
linearly independent, then some choice of rows gives a square matrix whose determinant is not
zero. -/
theorem exists_submatrix_det_ne_zero {F D S : Type*} [Field F] [Fintype D] [Fintype S]
    [DecidableEq S] {A : Matrix D S F} (independent : Function.Injective A.mulVec) :
    ∃ ρ : S → D, (A.submatrix ρ id).det ≠ 0 := by
  classical
  have rank : A.rank = Fintype.card S := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj (f := A.mulVecLin) independent,
      Module.finrank_fintype_fun_eq_card]
  obtain ⟨r, mem, -, indep⟩ := Submodule.exists_fun_fin_finrank_span_eq F (range A.row)
  have card : Fintype.card S = Module.finrank F (Submodule.span F (range A.row)) := by
    rw [← rank, A.rank_eq_finrank_span_row]
  let e := Fintype.equivFinOfCardEq card
  choose ρ hρ using mem
  refine ⟨ρ ∘ e, ?_⟩
  have rows : LinearIndependent F (A.submatrix (ρ ∘ e) id).row := by
    have eq : (A.submatrix (ρ ∘ e) id).row = r ∘ e := funext fun s => hρ (e s)
    rw [eq]
    exact indep.comp _ e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (linearIndependent_row_iff_isUnit.mp rows)).ne_zero

section Moments

variable {R D : Type*} [Fintype R] [Fintype D] {f : R → D → ℝ} {b : D → ℝ} {m : R → ℝ}

omit [Fintype D] in
/-- **The weights of a vertex are determined by the constraints on its support.** The matrix has one
row of ones for the total mass and one row for each expected value, and one column for each atom of
the vertex. -/
theorem vertex_constraints_injective (vertex : m ∈ (momentPolytope f b).extremePoints ℝ) :
    Function.Injective (Matrix.of fun (o : Option D) (s : {r // 0 < m r}) =>
      o.elim (1 : ℝ) (f s.1)).mulVec := by
  classical
  have hm := vertex.1
  set A : Matrix (Option D) {r // 0 < m r} ℝ := Matrix.of fun o s => o.elim (1 : ℝ) (f s.1)
  change Function.Injective A.mulVecLin
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  -- a small step in the direction `z` stays in the polytope
  let B : ℝ := 1 + ∑ s, |z s| / m s.1
  have large (s : {r // 0 < m r}) : |z s| / m s.1 < B := by
    have := Finset.single_le_sum (f := fun s : {r // 0 < m r} => |z s| / m s.1)
      (fun s _ => div_nonneg (abs_nonneg _) s.2.le) (Finset.mem_univ s)
    simp only [B]
    linarith
  have pos : 0 < B := by
    have : 0 ≤ ∑ s : {r // 0 < m r}, |z s| / m s.1 :=
      Finset.sum_nonneg fun s _ => div_nonneg (abs_nonneg _) s.2.le
    simp only [B]
    linarith
  let y : R → ℝ := fun r => if h : 0 < m r then z ⟨r, h⟩ / B else 0
  have off (r : R) (h : ¬0 < m r) : m r = 0 := le_antisymm (not_lt.mp h) (hm.1.1 r)
  have moment (g : R → ℝ) : ∑ r, y r * g r = (∑ s : {r // 0 < m r}, z s * g s.1) / B := by
    have split := Fintype.sum_subtype_add_sum_subtype (fun r => 0 < m r) fun r => y r * g r
    have zero (s : {r // ¬0 < m r}) : y s.1 = 0 := dite_eq_right s.2
    have on (s : {r // 0 < m r}) : y s.1 = z s / B := dite_eq_left s.2
    simp only [zero, on, zero_mul, Finset.sum_const_zero, add_zero] at split
    rw [← split, Finset.sum_div]
    exact Finset.sum_congr rfl fun s _ => by ring
  have solves (o : Option D) : ∑ s : {r // 0 < m r}, z s * o.elim (1 : ℝ) (f s.1) = 0 := by
    have row := congrFun hz o
    rw [Matrix.mulVecLin_apply] at row
    simpa [Matrix.mulVec, dotProduct, A, mul_comm] using row
  have inside : (fun r => m r + y r) ∈ momentPolytope f b := by
    refine ⟨⟨fun r => ?_, ?_⟩, fun d => ?_⟩
    · by_cases h : 0 < m r
      · simp only [y, dite_eq_left h]
        have small : |z ⟨r, h⟩ / B| ≤ m r := by
          rw [abs_div, abs_of_pos pos, div_le_iff₀ pos, ← div_le_iff₀' h]
          exact (large ⟨r, h⟩).le
        linarith [neg_abs_le (z ⟨r, h⟩ / B)]
      · simp only [y, dite_eq_right h, add_zero]
        exact hm.1.1 r
    · have total := moment fun _ => 1
      have none := solves none
      simp only [Option.elim_none] at none
      rw [none, zero_div] at total
      change ∑ r, (m r + y r) = 1
      rw [Finset.sum_add_distrib]
      simp only [mul_one] at total
      rw [total, add_zero]
      exact hm.1.2
    · have value := moment fun r => f r d
      have some := solves (some d)
      simp only [Option.elim_some] at some
      rw [some, zero_div] at value
      simp only [add_mul, Finset.sum_add_distrib]
      rw [value, add_zero]
      exact hm.2 d
  have same := vertex_support_unique f b vertex inside fun r h => by
    simp only [y, h, lt_self_iff_false, dite_false, add_zero]
  funext s
  have eq := congrFun same s.1
  simp only [y, dite_eq_left s.2, add_eq_left, div_eq_zero_iff, pos.ne', or_false] at eq
  exact eq

/-- **The weights of a vertex have small denominators.** The laws in question give `d` functions
with the values `0` and `1` fixed expected values, and all of these are multiples of `1 / q`. Then
all weights of a vertex are multiples of `1 / (Δ q)` for one number `Δ` between `1` and
`(d + 1)!`. -/
theorem vertex_weights_eq_div (bits : ∀ r d, f r d = 0 ∨ f r d = 1) {q : ℕ} (pos : 0 < q)
    (multiples : ∀ d, ∃ k : ℕ, b d = k / q)
    (vertex : m ∈ (momentPolytope f b).extremePoints ℝ) :
    ∃ Δ : ℕ, 0 < Δ ∧ Δ ≤ (Fintype.card D + 1)! ∧ ∀ r, ∃ k : ℕ, m r = k / (Δ * q) := by
  classical
  have hm := vertex.1
  choose β hβ using multiples
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  -- the constraints on the support, over the integers
  let A : Matrix (Option D) {r // 0 < m r} ℤ :=
    Matrix.of fun o s => o.elim 1 fun d => if f s.1 d = 1 then 1 else 0
  let y : Option D → ℤ := fun o => o.elim (q : ℤ) fun d => β d
  have cast : A.map (Int.castRingHom ℝ) =
      Matrix.of fun (o : Option D) (s : {r // 0 < m r}) => o.elim (1 : ℝ) (f s.1) := by
    ext o s
    cases o with
    | none => simp [A]
    | some d => rcases bits s.1 d with h | h <;> simp [A, h]
  obtain ⟨ρ, hρ⟩ := exists_submatrix_det_ne_zero (vertex_constraints_injective vertex)
  rw [← cast] at hρ
  let B : Matrix {r // 0 < m r} {r // 0 < m r} ℤ := A.submatrix ρ id
  have det : (B.map (Int.castRingHom ℝ)).det = (B.det : ℝ) :=
    ((Int.castRingHom ℝ).map_det B).symm
  have hB : B.det ≠ 0 := fun zero => hρ (by
    change (B.map (Int.castRingHom ℝ)).det = 0
    rw [det, zero, Int.cast_zero])
  have onSupport (g : R → ℝ) : ∑ s : {r // 0 < m r}, m s.1 * g s.1 = ∑ r, m r * g r := by
    have split := Fintype.sum_subtype_add_sum_subtype (fun r => 0 < m r) fun r => m r * g r
    have zero (s : {r // ¬0 < m r}) : m s.1 = 0 := le_antisymm (not_lt.mp s.2) (hm.1.1 _)
    simpa [zero] using split
  have solves : (A.map (Int.castRingHom ℝ)).mulVec (fun s => q * m s.1) =
      fun o => (y o : ℝ) := by
    rw [cast]
    funext o
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    have eq : ∑ s : {r // 0 < m r}, o.elim (1 : ℝ) (f s.1) * (q * m s.1) =
        q * ∑ s : {r // 0 < m r}, m s.1 * o.elim (1 : ℝ) (f s.1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [eq]
    cases o with
    | none =>
      have total := onSupport fun _ => 1
      simp only [mul_one] at total
      have one : ∑ r, m r = 1 := hm.1.2
      simp only [Option.elim_none, mul_one, total, one, y]
      simp
    | some d =>
      have value := onSupport fun r => f r d
      simp only [Option.elim_some, value, hm.2 d, hβ d, y]
      field_simp
      simp
  have key (s : {r // 0 < m r}) : (B.det : ℝ) * (q * m s.1) =
      ((B.adjugate.mulVec fun i => y (ρ i)) s : ℤ) := by
    have square : (B.map (Int.castRingHom ℝ)).mulVec (fun s => q * m s.1) =
        fun i => (y (ρ i) : ℝ) := funext fun i => congrFun solves (ρ i)
    have adj : (B.map (Int.castRingHom ℝ)).adjugate.mulVec
        ((B.map (Int.castRingHom ℝ)).mulVec fun s => q * m s.1) =
          (B.map (Int.castRingHom ℝ)).det • fun s : {r // 0 < m r} => q * m s.1 := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have at_s := congrFun adj s
    rw [square, det, Pi.smul_apply, smul_eq_mul] at at_s
    rw [← at_s, ← eq_intCast (Int.castRingHom ℝ), RingHom.map_mulVec]
    congr 2
    exact ((Int.castRingHom ℝ).map_adjugate B).symm
  refine ⟨B.det.natAbs, Int.natAbs_pos.mpr hB, ?_, fun r => ?_⟩
  · have bound := Matrix.det_le (A := B) (abv := AbsoluteValue.abs) (x := 1) fun i j => by
      change |B i j| ≤ 1
      simp only [B, Matrix.submatrix_apply, A, Matrix.of_apply]
      cases ρ i with
      | none => simp
      | some d =>
        simp only [Option.elim_some]
        split_ifs <;> simp
    rw [one_pow, nsmul_eq_mul, mul_one] at bound
    have atoms : Fintype.card {r // 0 < m r} ≤ Fintype.card D + 1 := vertex_atom_bound f b vertex
    have le : (B.det.natAbs : ℤ) ≤ ((Fintype.card {r // 0 < m r})! : ℕ) := by
      rw [Int.natCast_natAbs]
      exact bound
    exact (by exact_mod_cast le : B.det.natAbs ≤ (Fintype.card {r // 0 < m r})!).trans
      (Nat.factorial_le atoms)
  · by_cases h : 0 < m r
    · refine ⟨((B.adjugate.mulVec fun i => y (ρ i)) ⟨r, h⟩).natAbs, ?_⟩
      have abs := congrArg abs (key ⟨r, h⟩)
      rw [abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg q) h.le)] at abs
      have ne : ((B.det.natAbs : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Int.natAbs_pos.mpr hB).ne'
      rw [eq_div_iff (mul_ne_zero ne hq), Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs,
        Int.cast_abs, ← abs]
      ring
    · exact ⟨0, by rw [le_antisymm (not_lt.mp h) (hm.1.1 r), Nat.cast_zero, zero_div]⟩

end Moments

section Capped

variable {R D : Type*} [Fintype R] {f : R → D → ℝ} {b : D → ℝ} {m : R → ℝ}

/-- The probability laws under which the expected value of each function `f · d` is at most
`b d`. -/
def cappedPolytope (f : R → D → ℝ) (b : D → ℝ) : Set (R → ℝ) :=
  {m | IsProbVec m ∧ ∀ d, ∑ r, m r * f r d ≤ b d}

/-- These laws form a compact set. -/
theorem isCompact_cappedPolytope (f : R → D → ℝ) (b : D → ℝ) : IsCompact (cappedPolytope f b) := by
  have eq : cappedPolytope f b = {m | IsProbVec m} ∩ ⋂ d, {m | ∑ r, m r * f r d ≤ b d} := by
    ext m
    simp [cappedPolytope]
  rw [eq]
  exact isCompact_setOf_isProbVec.inter_right
    (isClosed_iInter fun d => isClosed_le (by fun_prop) continuous_const)

/-- **A vertex is determined by the bounds that it attains.** Let `m` be a vertex of the set of laws
whose expected values are at most `b`. Then `m` is also a vertex of the set of laws with the
expected values `b d` for all `d` where `m` attains the bound. -/
theorem tight_of_vertex [Finite D] (vertex : m ∈ (cappedPolytope f b).extremePoints ℝ) :
    m ∈ (momentPolytope (fun r (d : {d // ∑ r, m r * f r d = b d}) => f r d.1)
      fun d => b d.1).extremePoints ℝ := by
  have hm := vertex.1
  -- a short way from `m` to another such law stays below all bounds
  have near {z : R → ℝ} (hz : z ∈ momentPolytope
      (fun r (d : {d // ∑ r, m r * f r d = b d}) => f r d.1) fun d => b d.1) :
      ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
        (fun r => m r + ε * (z r - m r)) ∈ cappedPolytope f b := by
    have caps : ∀ᶠ ε in nhds (0 : ℝ), ∀ d,
        ∑ r, m r * f r d + ε * (∑ r, z r * f r d - ∑ r, m r * f r d) ≤ b d := by
      refine Filter.eventually_all.mpr fun d => ?_
      by_cases tight : ∑ r, m r * f r d = b d
      · exact .of_forall fun ε => by rw [hz.2 ⟨d, tight⟩, tight, sub_self, mul_zero, add_zero]
      · have cont : Continuous fun ε : ℝ =>
            ∑ r, m r * f r d + ε * (∑ r, z r * f r d - ∑ r, m r * f r d) := by fun_prop
        have lim := cont.tendsto 0
        rw [zero_mul, add_zero] at lim
        exact (lim.eventually_lt_const ((hm.2 d).lt_of_ne tight)).mono fun ε h => h.le
    have small : ∀ᶠ ε in nhds (0 : ℝ), ε < 1 := eventually_lt_nhds one_pos
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds caps, nhdsWithin_le_nhds small]
      with ε pos caps small
    have pos : 0 < ε := pos
    refine ⟨⟨fun r => ?_, ?_⟩, fun d => ?_⟩
    · have := mul_nonneg (sub_nonneg.mpr small.le) (hm.1.nonneg r)
      have := mul_nonneg pos.le (hz.1.1 r)
      linarith
    · have one : ∑ r, z r = 1 := hz.1.2
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, one, hm.1.sum_eq_one]
      ring
    · refine le_trans (le_of_eq ?_) (caps d)
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
  refine ⟨⟨⟨hm.1.nonneg, hm.1.sum_eq_one⟩, fun d => d.2⟩, fun x hx y hy mid => ?_⟩
  obtain ⟨ε, ⟨hx', hy'⟩, pos⟩ := (((near hx).and (near hy)).and self_mem_nhdsWithin).exists
  have pos : 0 < ε := pos
  obtain ⟨u, v, hu, hv, one, eq⟩ := mid
  have same := vertex.2 hx' hy' ⟨u, v, hu, hv, one, by
    funext r
    have at_r := congrFun eq r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at at_r ⊢
    linear_combination (1 - ε) * m r * one + ε * at_r⟩
  funext r
  have at_r := congrFun same r
  simp only [add_eq_left, mul_eq_zero, pos.ne', false_or] at at_r
  exact sub_eq_zero.mp at_r

variable [Fintype D]

/-- A vertex of the laws below `d` bounds has at most `d + 1` atoms. -/
theorem capped_vertex_atom_bound (vertex : m ∈ (cappedPolytope f b).extremePoints ℝ) :
    Fintype.card {r // 0 < m r} ≤ Fintype.card D + 1 := by
  classical
  exact (vertex_atom_bound _ _ (tight_of_vertex vertex)).trans
    (Nat.add_le_add_right (Fintype.card_subtype_le _) 1)

/-- **The weights of a vertex below given bounds have small denominators.** The laws in question
have an expected value of at most `b d` for each of `d` functions with the values `0` and `1`, and
all bounds are multiples of `1 / q`. Then all weights of a vertex are multiples of `1 / (Δ q)` for
one number `Δ` between `1` and `(d + 1)!`. -/
theorem capped_vertex_weights_eq_div (bits : ∀ r d, f r d = 0 ∨ f r d = 1) {q : ℕ} (pos : 0 < q)
    (multiples : ∀ d, ∃ k : ℕ, b d = k / q)
    (vertex : m ∈ (cappedPolytope f b).extremePoints ℝ) :
    ∃ Δ : ℕ, 0 < Δ ∧ Δ ≤ (Fintype.card D + 1)! ∧ ∀ r, ∃ k : ℕ, m r = k / (Δ * q) := by
  classical
  obtain ⟨Δ, posΔ, le, weights⟩ := vertex_weights_eq_div
    (f := fun r (d : {d // ∑ r, m r * f r d = b d}) => f r d.1) (b := fun d => b d.1)
    (fun r d => bits r d.1) pos (fun d => multiples d.1) (tight_of_vertex vertex)
  exact ⟨Δ, posΔ, le.trans (Nat.factorial_le
    (Nat.add_le_add_right (Fintype.card_subtype_le _) 1)), weights⟩

end Capped

end WhichStep.Basic.Compatibility

end
