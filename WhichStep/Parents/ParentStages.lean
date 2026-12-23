module

public import WhichStep.Parents.ParentBisection
public import WhichStep.Parents.ParentCostStatement

/-! # Building a search from independent stages

A stage has its own fresh units and its own random seed. It receives the set of known parents and
returns a new one. Stages can be put one after the other (`Stage.comp`) and repeated
(`Stage.iterate`). Two facts make this useful.

* Expected values compose: `Stage.mean_comp`. A potential that shrinks by a factor `c` in every
  round shrinks by `c ^ n` in `n` rounds (`Stage.iterate_mean_le`).
* Costs compose: if every new parent pays for its own bisection, the bisections cost at most `b r`
  over the whole search (`Stage.Costs`, `Stage.Costs.comp`, `Stage.Costs.iterate`).

A stage that starts from the empty set and returns the parents with high probability is a procedure
in the sense of `Recovers` (`Stage.recovers`).
-/

@[expose] public section

namespace WhichStep.Parents

universe u v w

/-! ### Renaming queries and answers of a tree -/

section Trees

open Basic.Sequence

variable {Q Q' A A' O : Type*}

/-- Rename the queries of a tree. -/
def _root_.WhichStep.Basic.Sequence.QueryTree.mapQuery (g : Q → Q') :
    QueryTree Q A O → QueryTree Q' A O
  | .done o => .done o
  | .ask q next => .ask (g q) fun a => (next a).mapQuery g

@[simp] theorem _root_.WhichStep.Basic.Sequence.QueryTree.run_mapQuery (g : Q → Q')
    (oracle : Q' → A) (t : QueryTree Q A O) :
    (t.mapQuery g).run oracle = t.run fun q => oracle (g q) := by
  induction t with
  | done => rfl
  | ask q next ih => exact ih _

@[simp] theorem _root_.WhichStep.Basic.Sequence.QueryTree.queries_mapQuery (g : Q → Q')
    (oracle : Q' → A) (t : QueryTree Q A O) :
    (t.mapQuery g).queries oracle = (t.queries fun q => oracle (g q)).map g := by
  induction t with
  | done => rfl
  | ask q next ih => exact congrArg (List.cons (g q)) (ih _)

@[simp] theorem _root_.WhichStep.Basic.Sequence.QueryTree.depth_mapQuery (g : Q → Q')
    (oracle : Q' → A) (t : QueryTree Q A O) :
    (t.mapQuery g).depth oracle = t.depth fun q => oracle (g q) := by
  simp [QueryTree.depth]

/-- Read the answers through a map before the tree sees them. -/
def _root_.WhichStep.Basic.Sequence.QueryTree.comapAnswer (e : A → A') :
    QueryTree Q A' O → QueryTree Q A O
  | .done o => .done o
  | .ask q next => .ask q fun a => (next (e a)).comapAnswer e

@[simp] theorem _root_.WhichStep.Basic.Sequence.QueryTree.run_comapAnswer (e : A → A')
    (oracle : Q → A) (t : QueryTree Q A' O) :
    (t.comapAnswer e).run oracle = t.run fun q => e (oracle q) := by
  induction t with
  | done => rfl
  | ask q next ih => exact ih _

@[simp] theorem _root_.WhichStep.Basic.Sequence.QueryTree.queries_comapAnswer (e : A → A')
    (oracle : Q → A) (t : QueryTree Q A' O) :
    (t.comapAnswer e).queries oracle = t.queries fun q => e (oracle q) := by
  induction t with
  | done => rfl
  | ask q next ih => exact congrArg (List.cons q) (ih _)

@[simp] theorem _root_.WhichStep.Basic.Sequence.QueryTree.depth_comapAnswer (e : A → A')
    (oracle : Q → A) (t : QueryTree Q A' O) :
    (t.comapAnswer e).depth oracle = t.depth fun q => e (oracle q) := by
  simp [QueryTree.depth]

end Trees

open Finset Basic.Probability Basic.Sequence

/-! ### Admissible populations -/

section Populations

variable {I Y U : Type*} [Fintype I] [DecidableEq I] [Fintype U] {F : U → (I → Bool) → Y}
  {w : U → ℝ} {S : Finset I} {γ : ℝ}

/-- For `γ > 0` the set `S` of an admissible population is determined by the population. It
consists of the inputs that are pivotal with positive probability, the functional parents. -/
theorem mem_iff_pivotal (law : IsProbVec w) (signal : ParentSignal F w S γ) (pos : 0 < γ)
    (i : I) : i ∈ S ↔ ∃ z, 0 < w z ∧ Pivotal (F z) i := by
  classical
  constructor
  · intro hi
    by_contra none
    have zero : (∑ z, if Pivotal (F z) i then w z else 0) = 0 := by
      apply sum_eq_zero
      intro z _
      split_ifs with piv
      · exact le_antisymm (not_lt.mp fun p => none ⟨z, p, piv⟩) (law.nonneg z)
      · rfl
    linarith [signal.2 i hi]
  · rintro ⟨z, hz, piv⟩
    exact (dependsOn_iff_pivotal (F z) S).mp (signal.1 z hz) i piv

omit [Fintype I] [DecidableEq I] in
/-- Renaming the units does not change whether a population is admissible. -/
theorem ParentSignal.comp_equiv {U' : Type*} [Fintype U'] (signal : ParentSignal F w S γ)
    (e : U' ≃ U) : ParentSignal (F ∘ e) (w ∘ e) S γ := by
  classical
  refine ⟨fun z hz => signal.1 (e z) hz, fun i hi => (signal.2 i hi).trans (le_of_eq ?_)⟩
  exact (e.sum_comp fun z => if Pivotal (F z) i then w z else 0).symm

variable {J : Type*} [Fintype J] [DecidableEq J]

omit [Fintype I] [DecidableEq I] in
theorem treeError_nonneg (tree : QueryTree (UnitQuery J I) Y (Finset I)) (law : IsProbVec w) :
    0 ≤ treeError tree F w S :=
  eventMass_nonneg (isProbVec_tensor fun _ => law).nonneg _

omit [Fintype I] in
/-- The error as a sum over the draws of the units. -/
theorem treeError_eq_sum (tree : QueryTree (UnitQuery J I) Y (Finset I)) :
    treeError tree F w S = ∑ z : J → U, tensor (fun _ => w) z *
      if tree.run (unitAnswers F z) = S then 0 else 1 := by
  rw [treeError, eventMass_def]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : tree.run (unitAnswers F z) = S <;> simp [hz]

omit [Fintype I] [DecidableEq I] in
/-- The error depends only on the law of the answer tables, not on the names of the units. -/
theorem treeError_comp_equiv {U' : Type*} [Fintype U']
    (tree : QueryTree (UnitQuery J I) Y (Finset I)) (e : U' ≃ U) :
    treeError tree (F ∘ e) (w ∘ e) S = treeError tree F w S := by
  classical
  rw [treeError, treeError, eventMass_def, eventMass_def,
    ← (Equiv.arrowCongr (Equiv.refl J) e).sum_comp]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- Renaming the fresh units in a tree does not change its error. -/
theorem treeError_mapQuery {J' : Type*} [Fintype J'] [DecidableEq J']
    (tree : QueryTree (UnitQuery J I) Y (Finset I)) (e : J ≃ J') :
    treeError (tree.mapQuery fun q => (e q.1, q.2)) F w S = treeError tree F w S := by
  classical
  rw [treeError, treeError, eventMass_def, eventMass_def,
    ← (Equiv.arrowCongr e (Equiv.refl U)).sum_comp]
  refine sum_congr rfl fun z _ => ?_
  have run : (tree.mapQuery fun q => (e q.1, q.2)).run
      (unitAnswers F (Equiv.arrowCongr e (Equiv.refl U) z)) = tree.run (unitAnswers F z) := by
    rw [QueryTree.run_mapQuery]
    congr 1
    funext q
    simp [unitAnswers]
  have mass : tensor (fun _ : J' => w) (Equiv.arrowCongr e (Equiv.refl U) z) =
      tensor (fun _ : J => w) z := by
    simp only [tensor]
    rw [← e.prod_comp]
    simp
  simp only [Set.mem_ofPred_eq, run, mass]

end Populations

/-! ### Procedures -/

section Procedures

variable {I : Type u} [Fintype I] [DecidableEq I] {Y : Type v} {r : ℕ} {γ δ : ℝ} {T : ℕ}

/-- More reads and more error are allowed. -/
theorem Recovers.mono {δ' : ℝ} {T' : ℕ} (h : Recovers I Y r γ δ T) (hδ : δ ≤ δ') (hT : T ≤ T') :
    Recovers I Y r γ δ' T' := by
  obtain ⟨n, m, μ, tree, hμ, cost, err⟩ := h
  exact ⟨n, m, μ, tree, hμ, fun k a => (cost k a).trans hT,
    fun law signal hS => (err law signal hS).trans hδ⟩

/-- The seeds and the fresh units may be named by any finite types. -/
theorem Recovers.of_fintype {J K : Type*} [Fintype J] [DecidableEq J] [Fintype K] {μ : K → ℝ}
    (hμ : IsProbVec μ) (tree : K → QueryTree (UnitQuery J I) Y (Finset I))
    (cost : ∀ k answers, (tree k).depth answers ≤ T)
    (err : ∀ {U : Type} [Fintype U] {F : U → (I → Bool) → Y} {w : U → ℝ} {S : Finset I},
      IsProbVec w → ParentSignal F w S γ → #S ≤ r → ∑ k, μ k * treeError (tree k) F w S ≤ δ) :
    Recovers I Y r γ δ T := by
  let e := Fintype.equivFin J
  let g := Fintype.equivFin K
  refine ⟨Fintype.card J, Fintype.card K, μ ∘ g.symm,
    fun k => (tree (g.symm k)).mapQuery fun q => (e q.1, q.2), hμ.comp_equiv g.symm,
    fun k answers => ?_, fun {U} _ F w S law signal hS => ?_⟩
  · rw [QueryTree.depth_mapQuery]
    exact cost _ _
  · refine (le_of_eq ?_).trans (err law signal hS)
    simp_rw [treeError_mapQuery]
    exact g.symm.sum_comp fun k => μ k * treeError (tree k) F w S

/-- The error bound holds for populations on finite types in any universe. -/
theorem Recovers.exists_trees (h : Recovers I Y r γ δ T) :
    ∃ (n m : ℕ) (μ : Fin m → ℝ) (tree : Fin m → QueryTree (UnitQuery (Fin n) I) Y (Finset I)),
      IsProbVec μ ∧ (∀ k answers, (tree k).depth answers ≤ T) ∧
      ∀ {U : Type w} [Fintype U] {F : U → (I → Bool) → Y} {w : U → ℝ} {S : Finset I},
        IsProbVec w → ParentSignal F w S γ → #S ≤ r →
          ∑ k, μ k * treeError (tree k) F w S ≤ δ := by
  obtain ⟨n, m, μ, tree, hμ, cost, err⟩ := h
  refine ⟨n, m, μ, tree, hμ, cost, fun {U} _ F w S law signal hS => ?_⟩
  have := err (law.comp_equiv (Fintype.equivFin U).symm)
    (signal.comp_equiv (Fintype.equivFin U).symm) hS
  simpa only [treeError_comp_equiv] using this

/-- A procedure for answers in `Y` gives one for every type of answers that embeds into `Y`. -/
theorem Recovers.comapAnswer {Y' : Type*} (h : Recovers I Y r γ δ T) {e : Y' → Y}
    (inj : Function.Injective e) : Recovers I Y' r γ δ T := by
  classical
  obtain ⟨n, m, μ, tree, hμ, cost, err⟩ := h
  refine ⟨n, m, μ, fun k => (tree k).comapAnswer e, hμ, fun k answers => ?_,
    fun {U} _ F w S law signal hS => ?_⟩
  · rw [QueryTree.depth_comapAnswer]
    exact cost k _
  · have dep (f : (I → Bool) → Y') (s : Set I) :
        DependsOn (fun x => e (f x)) s ↔ DependsOn f s :=
      ⟨fun h x y eq => inj (h eq), fun h x y eq => congrArg e (h eq)⟩
    have signal' : ParentSignal (fun z x => e (F z x)) w S γ := by
      refine ⟨fun z hz => (dep _ _).mpr (signal.1 z hz),
        fun i hi => (signal.2 i hi).trans (le_of_eq ?_)⟩
      exact sum_congr rfl fun z _ => if_congr (not_congr (dep (F z) _)).symm rfl rfl
    refine (le_of_eq ?_).trans (err law signal' hS)
    refine sum_congr rfl fun k _ => ?_
    simp only [treeError, QueryTree.run_comapAnswer]
    rfl

/-- Lower bounds for binary answers hold for every type with two values. -/
theorem Recovers.toBool [Nontrivial Y] (h : Recovers I Y r γ δ T) : Recovers I Bool r γ δ T := by
  obtain ⟨a, b, ne⟩ := exists_pair_ne Y
  refine h.comapAnswer (e := fun c => if c then a else b) fun c d hcd => ?_
  cases c <;> cases d <;> simp_all [eq_comm]

end Procedures

/-! ### Stages -/

/-- A randomized step of a search. `J` names its fresh units and `K` is its random seed. From the
set of known parents and the seed it runs a deterministic adaptive tree that returns a new set. -/
structure Stage (I : Type u) (Y : Type v) where
  /-- The names of the fresh units. -/
  J : Type
  /-- The random seeds. -/
  K : Type u
  [fintypeUnits : Fintype J]
  [decidableUnits : DecidableEq J]
  [fintypeSeeds : Fintype K]
  /-- The law of the seed. -/
  law : K → ℝ
  isProbVec : IsProbVec law
  /-- The adaptive tree for a seed and a set of known parents. -/
  tree : K → Finset I → QueryTree (UnitQuery J I) Y (Finset I)

attribute [instance] Stage.fintypeUnits Stage.decidableUnits Stage.fintypeSeeds

namespace Stage

variable {I : Type u} {Y : Type v} {U : Type w} [Fintype U] {F : U → (I → Bool) → Y} {w : U → ℝ}

/-- The expected value of `φ` at the set that the stage returns from `R`. -/
noncomputable def mean (A : Stage I Y) (F : U → (I → Bool) → Y) (w : U → ℝ)
    (φ : Finset I → ℝ) (R : Finset I) : ℝ :=
  ∑ k, A.law k * ∑ z : A.J → U, tensor (fun _ => w) z * φ ((A.tree k R).run (unitAnswers F z))

/-- To compare two expected values it suffices to look at units of positive mass. -/
theorem mean_mono (A : Stage I Y) (law : IsProbVec w) {φ ψ : Finset I → ℝ} {R : Finset I}
    (le : ∀ k (z : A.J → U), (∀ j, 0 < w (z j)) →
      φ ((A.tree k R).run (unitAnswers F z)) ≤ ψ ((A.tree k R).run (unitAnswers F z))) :
    A.mean F w φ R ≤ A.mean F w ψ R := by
  refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_)
    (A.isProbVec.nonneg k)
  by_cases hz : ∀ j, 0 < w (z j)
  · exact mul_le_mul_of_nonneg_left (le k z hz) (prod_nonneg fun j _ => law.nonneg _)
  · obtain ⟨j, hj⟩ := not_forall.mp hz
    have zero : tensor (fun _ : A.J => w) z = 0 :=
      prod_eq_zero (mem_univ j) (le_antisymm (not_lt.mp hj) (law.nonneg _))
    rw [zero, zero_mul, zero_mul]

theorem mean_const (A : Stage I Y) (law : IsProbVec w) (c : ℝ) (R : Finset I) :
    A.mean F w (fun _ => c) R = c := by
  simp only [mean, ← sum_mul, (isProbVec_tensor fun _ : A.J => law).sum_eq_one, one_mul,
    A.isProbVec.sum_eq_one]

theorem mean_const_mul (A : Stage I Y) (c : ℝ) (φ : Finset I → ℝ) (R : Finset I) :
    A.mean F w (fun R => c * φ R) R = c * A.mean F w φ R := by
  simp only [mean, mul_sum]
  exact sum_congr rfl fun k _ => sum_congr rfl fun z _ => by ring

theorem mean_add (A : Stage I Y) (φ ψ : Finset I → ℝ) (R : Finset I) :
    A.mean F w (fun R => φ R + ψ R) R = A.mean F w φ R + A.mean F w ψ R := by
  simp only [mean, mul_add, sum_add_distrib]

/-- Run `A`, then `B` on new units with a new seed. -/
def comp (A B : Stage I Y) : Stage I Y where
  J := A.J ⊕ B.J
  K := A.K × B.K
  law k := A.law k.1 * B.law k.2
  isProbVec := isProbVec_mul_prod A.isProbVec B.isProbVec
  tree k R := ((A.tree k.1 R).mapQuery fun q => (Sum.inl q.1, q.2)).bind fun R' =>
    (B.tree k.2 R').mapQuery fun q => (Sum.inr q.1, q.2)

theorem run_comp (A B : Stage I Y) (k : A.K) (l : B.K) (R : Finset I)
    (oracle : UnitQuery (A.J ⊕ B.J) I → Y) :
    QueryTree.run oracle ((A.comp B).tree (k, l) R) =
      (B.tree l ((A.tree k R).run fun q => oracle (Sum.inl q.1, q.2))).run
        fun q => oracle (Sum.inr q.1, q.2) := by
  refine (QueryTree.run_bind _ _ _).trans ?_
  rw [QueryTree.run_mapQuery, QueryTree.run_mapQuery]

theorem depth_comp (A B : Stage I Y) (k : A.K) (l : B.K) (R : Finset I)
    (oracle : UnitQuery (A.J ⊕ B.J) I → Y) :
    QueryTree.depth oracle ((A.comp B).tree (k, l) R) =
      (A.tree k R).depth (fun q => oracle (Sum.inl q.1, q.2)) +
      (B.tree l ((A.tree k R).run fun q => oracle (Sum.inl q.1, q.2))).depth
        fun q => oracle (Sum.inr q.1, q.2) := by
  refine (QueryTree.depth_bind _ _ _).trans ?_
  rw [QueryTree.depth_mapQuery, QueryTree.depth_mapQuery, QueryTree.run_mapQuery]

/-- **Expected values compose.** The units and the seed of `B` are independent of those of `A`. -/
theorem mean_comp (A B : Stage I Y) (φ : Finset I → ℝ) (R : Finset I) :
    (A.comp B).mean F w φ R = A.mean F w (B.mean F w φ) R := by
  classical
  have inner (k : A.K) (l : B.K) :
      ∑ z : A.J ⊕ B.J → U, tensor (fun _ => w) z *
        φ (QueryTree.run (unitAnswers F z) ((A.comp B).tree (k, l) R)) =
      ∑ z₁ : A.J → U, tensor (fun _ => w) z₁ * ∑ z₂ : B.J → U, tensor (fun _ => w) z₂ *
        φ ((B.tree l ((A.tree k R).run (unitAnswers F z₁))).run (unitAnswers F z₂)) := by
    rw [← (Equiv.sumArrowEquivProdArrow A.J B.J U).symm.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun z₁ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun z₂ _ => ?_
    have split : tensor (fun _ : A.J ⊕ B.J => w)
        ((Equiv.sumArrowEquivProdArrow A.J B.J U).symm (z₁, z₂)) =
        tensor (fun _ => w) z₁ * tensor (fun _ => w) z₂ := by
      simp [tensor, Fintype.prod_sum_type]
    rw [split, mul_assoc, run_comp]
    rfl
  change ∑ k : A.K × B.K, (A.law k.1 * B.law k.2) * (∑ z : A.J ⊕ B.J → U, tensor (fun _ => w) z *
    φ (QueryTree.run (unitAnswers F z) ((A.comp B).tree k R))) = _
  rw [Fintype.sum_prod_type]
  simp only [mean]
  refine sum_congr rfl fun k _ => ?_
  calc ∑ l, A.law k * B.law l * _
      = A.law k * ∑ l, B.law l * ∑ z₁ : A.J → U, tensor (fun _ => w) z₁ *
          ∑ z₂ : B.J → U, tensor (fun _ => w) z₂ *
            φ ((B.tree l ((A.tree k R).run (unitAnswers F z₁))).run (unitAnswers F z₂)) := by
        rw [mul_sum]
        refine sum_congr rfl fun l _ => ?_
        rw [inner, mul_assoc]
    _ = _ := by
        congr 1
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun z₁ _ => sum_congr rfl fun l _ => sum_congr rfl fun z₂ _ => ?_
        ring

/-- The stage that does nothing. -/
def skip : Stage I Y where
  J := Empty
  K := PUnit
  law _ := 1
  isProbVec := ⟨fun _ => zero_le_one, by simp⟩
  tree _ R := .done R

@[simp] theorem mean_skip (φ : Finset I → ℝ) (R : Finset I) :
    (skip : Stage I Y).mean F w φ R = φ R := by
  change ∑ _k : PUnit.{u+1}, (1 : ℝ) * ∑ z : Empty → U, tensor (fun _ => w) z * φ R = φ R
  simp [tensor]

/-- `n` rounds of a stage, each with new units and a new seed. -/
def iterate (A : Stage I Y) : ℕ → Stage I Y
  | 0 => skip
  | n + 1 => (A.iterate n).comp A

/-- Every set that the stage returns from a set in `Good` is again in `Good`, on units of
positive mass. -/
def Keeps (A : Stage I Y) (F : U → (I → Bool) → Y) (w : U → ℝ) (Good : Finset I → Prop) : Prop :=
  ∀ k R (z : A.J → U), Good R → (∀ j, 0 < w (z j)) → Good ((A.tree k R).run (unitAnswers F z))

omit [Fintype U] in
theorem Keeps.comp {A B : Stage I Y} {Good : Finset I → Prop} (hA : A.Keeps F w Good)
    (hB : B.Keeps F w Good) : (A.comp B).Keeps F w Good := by
  intro kl R (z : A.J ⊕ B.J → U) hR pos
  obtain ⟨k, l⟩ : A.K × B.K := kl
  change Good (QueryTree.run (unitAnswers F z) ((A.comp B).tree (k, l) R))
  rw [run_comp]
  exact hB l _ (fun j => z (Sum.inr j)) (hA k R (fun j => z (Sum.inl j)) hR fun j => pos _)
    fun j => pos _

omit [Fintype U] in
theorem Keeps.iterate {A : Stage I Y} {Good : Finset I → Prop} (hA : A.Keeps F w Good) (n : ℕ) :
    (A.iterate n).Keeps F w Good := by
  induction n with
  | zero => exact fun _ _ _ hR _ => hR
  | succ n ih => exact ih.comp hA

/-- **A shrinking potential.** If one round multiplies the expected potential by at most `c`, then
`n` rounds multiply it by at most `c ^ n`. The hypothesis is needed only on sets that the search
can reach. -/
theorem iterate_mean_le {A : Stage I Y} (law : IsProbVec w) {Good : Finset I → Prop}
    (keep : A.Keeps F w Good) {φ : Finset I → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (drop : ∀ R, Good R → A.mean F w φ R ≤ c * φ R) (n : ℕ) {R : Finset I} (hR : Good R) :
    (A.iterate n).mean F w φ R ≤ c ^ n * φ R := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    rw [iterate, mean_comp]
    calc _ ≤ (A.iterate n).mean F w (fun R => c * φ R) R :=
          mean_mono _ law fun k z pos => drop _ (keep.iterate n k R z hR pos)
      _ = c * (A.iterate n).mean F w φ R := mean_const_mul ..
      _ ≤ c * (c ^ n * φ R) := mul_le_mul_of_nonneg_left ih hc
      _ = _ := by ring

/-- A path costs at most `n` reads and at most `b` more for every new parent. The stage never
forgets a parent and never returns more than `r`. This holds for all answers, even impossible
ones. -/
def Costs (A : Stage I Y) (r b n : ℕ) : Prop :=
  ∀ k R answers, #R ≤ r → R ⊆ (A.tree k R).run answers ∧ #((A.tree k R).run answers) ≤ r ∧
    (A.tree k R).depth answers ≤ n + b * (#((A.tree k R).run answers) - #R)

theorem costs_skip (r b : ℕ) : (skip : Stage I Y).Costs r b 0 :=
  fun _ _ _ hR => ⟨subset_rfl, hR, Nat.zero_le _⟩

theorem Costs.mono {A : Stage I Y} {r b b' n n' : ℕ} (hA : A.Costs r b n) (hb : b ≤ b')
    (hn : n ≤ n') : A.Costs r b' n' := fun k R answers hR => by
  obtain ⟨sub, card, cost⟩ := hA k R answers hR
  exact ⟨sub, card, cost.trans (Nat.add_le_add hn (Nat.mul_le_mul_right _ hb))⟩

/-- **Costs compose.** The price of the bisections is shared by both stages. -/
theorem Costs.comp {A B : Stage I Y} {r b n m : ℕ} (hA : A.Costs r b n) (hB : B.Costs r b m) :
    (A.comp B).Costs r b (n + m) := by
  intro kl R (answers : UnitQuery (A.J ⊕ B.J) I → Y) hR
  obtain ⟨k, l⟩ : A.K × B.K := kl
  obtain ⟨sub, card, cost⟩ := hA k R (fun q => answers (Sum.inl q.1, q.2)) hR
  obtain ⟨sub', card', cost'⟩ := hB l _ (fun q => answers (Sum.inr q.1, q.2)) card
  have le := card_le_card sub
  have le' := card_le_card sub'
  change R ⊆ QueryTree.run answers ((A.comp B).tree (k, l) R) ∧
    #(QueryTree.run answers ((A.comp B).tree (k, l) R)) ≤ r ∧
    QueryTree.depth answers ((A.comp B).tree (k, l) R) ≤
      n + m + b * (#(QueryTree.run answers ((A.comp B).tree (k, l) R)) - #R)
  rw [run_comp, depth_comp]
  refine ⟨sub.trans sub', card', (Nat.add_le_add cost cost').trans (le_of_eq ?_)⟩
  zify [le, le', le.trans le']
  ring

theorem Costs.iterate {A : Stage I Y} {r b n : ℕ} (hA : A.Costs r b n) (t : ℕ) :
    (A.iterate t).Costs r b (t * n) := by
  induction t with
  | zero =>
    rw [Nat.zero_mul]
    exact costs_skip r b
  | succ t ih =>
    rw [Nat.succ_mul]
    exact ih.comp hA

/-! ### A stage on a single unit -/

/-- A stage that reads only one fresh unit. -/
def single {K : Type u} [Fintype K] (law : K → ℝ) (isProbVec : IsProbVec law)
    (tree : K → Finset I → QueryTree (I → Bool) Y (Finset I)) : Stage I Y where
  J := Unit
  K := K
  law := law
  isProbVec := isProbVec
  tree k R := (tree k R).mapQuery fun x => ((), x)

section Single

variable {K : Type u} [Fintype K] {law : K → ℝ} {isProbVec : IsProbVec law}
  {tree : K → Finset I → QueryTree (I → Bool) Y (Finset I)}

theorem mean_single (φ : Finset I → ℝ) (R : Finset I) :
    (single law isProbVec tree).mean F w φ R =
      ∑ k, law k * ∑ u, w u * φ ((tree k R).run (F u)) := by
  change ∑ k : K, law k * ∑ z : Unit → U, tensor (fun _ => w) z *
    φ (((tree k R).mapQuery fun x => ((), x)).run (unitAnswers F z)) = _
  refine sum_congr rfl fun k _ => congrArg _ ?_
  rw [← (Equiv.funUnique Unit U).symm.sum_comp]
  refine sum_congr rfl fun z _ => ?_
  have mass : tensor (fun _ : Unit => w) ((Equiv.funUnique Unit U).symm z) = w z := by
    simp [tensor]
  rw [QueryTree.run_mapQuery, mass]
  rfl

omit [Fintype U] in
theorem keeps_single {Good : Finset I → Prop}
    (keep : ∀ k R u, Good R → 0 < w u → Good ((tree k R).run (F u))) :
    (single law isProbVec tree).Keeps F w Good := by
  intro (k : K) R (z : Unit → U) hR pos
  change Good (((tree k R).mapQuery fun x => ((), x)).run (unitAnswers F z))
  rw [QueryTree.run_mapQuery]
  exact keep k R (z ()) hR (pos ())

theorem costs_single {r b n : ℕ}
    (cost : ∀ k R (f : (I → Bool) → Y), #R ≤ r → R ⊆ (tree k R).run f ∧
      #((tree k R).run f) ≤ r ∧ (tree k R).depth f ≤ n + b * (#((tree k R).run f) - #R)) :
    (single law isProbVec tree).Costs r b n := by
  intro (k : K) R (answers : UnitQuery Unit I → Y) hR
  change R ⊆ ((tree k R).mapQuery fun x => ((), x)).run answers ∧
    #(((tree k R).mapQuery fun x => ((), x)).run answers) ≤ r ∧
    ((tree k R).mapQuery fun x => ((), x)).depth answers ≤
      n + b * (#(((tree k R).mapQuery fun x => ((), x)).run answers) - #R)
  rw [QueryTree.run_mapQuery, QueryTree.depth_mapQuery]
  exact cost k R _ hR

end Single

/-- **From a stage to a procedure.** Start from the empty set. The bisections cost at most `b r`
reads in total. -/
theorem recovers [Fintype I] [DecidableEq I] (A : Stage I Y) {r b n : ℕ} {γ δ : ℝ}
    (cost : A.Costs r b n)
    (ok : ∀ {U : Type} [Fintype U] {F : U → (I → Bool) → Y} {w : U → ℝ} {S : Finset I},
      IsProbVec w → ParentSignal F w S γ → #S ≤ r →
      A.mean F w (fun R => if R = S then 0 else 1) ∅ ≤ δ) :
    Recovers I Y r γ δ (n + b * r) := by
  refine Recovers.of_fintype A.isProbVec (fun k => A.tree k ∅) (fun k answers => ?_)
    fun law signal hS => ?_
  · obtain ⟨-, card, le⟩ := cost k ∅ answers (by simp)
    exact le.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by simpa using card)) _)
  · refine le_trans (le_of_eq ?_) (ok law signal hS)
    simp only [treeError_eq_sum]
    rfl

end Stage

end WhichStep.Parents
