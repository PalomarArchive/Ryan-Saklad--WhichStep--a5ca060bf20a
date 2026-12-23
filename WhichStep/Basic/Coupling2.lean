module

public import WhichStep.Basic.Compatibility

/-! # Joint laws with given marginals, part 2 -/

@[expose] public section

section

/-! Transportation vertices have acyclic positive support. The oriented
traversal of a simple bipartite cycle would give a nonzero feasible
perturbation on its edges, contradicting extremality.
-/

namespace WhichStep.Basic.Coupling

open Set SimpleGraph
open Probability (IsCoupling)
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

set_option backward.privateInPublic true in
private def moments (r : X × Y) : X ⊕ Y → ℝ
  | .inl x => if r.1=x then 1 else 0
  | .inr y => if r.2=y then 1 else 0

set_option backward.privateInPublic true in
def transport (p : X → ℝ) (q : Y → ℝ) := Compatibility.momentPolytope moments (Sum.elim p q)

theorem mem_transport (p : X → ℝ) (q : Y → ℝ) (hn : ∑ x, p x=1) (m : X × Y → ℝ) :
    m ∈ transport p q ↔ IsCoupling p q (fun x y => m (x,y)) := by
  have row (x : X) : (∑ r, m r*moments r (.inl x))=∑ y, m (x,y) := by
    simp only [moments,Fintype.sum_prod_type,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_comm]; simp
  constructor
  · rintro ⟨⟨nn,_⟩,h⟩
    refine ⟨fun x y => nn (x,y),fun x => ?_,fun y => ?_⟩
    · simpa only [row,Sum.elim_inl] using h (.inl x)
    · simpa [moments,Fintype.sum_prod_type,mul_ite] using h (.inr y)
  · intro h
    refine ⟨⟨fun r => h.nonneg r.1 r.2,?_⟩,?_⟩
    · change (∑ r, m r)=1
      simpa [Fintype.sum_prod_type,h.row] using hn
    · rintro (x|y)
      · simpa only [row,Sum.elim_inl] using h.row x
      · simpa [moments,Fintype.sum_prod_type,mul_ite] using h.col y

def supportGraph (m : X × Y → ℝ) : SimpleGraph (X ⊕ Y) where
  Adj a b := match a,b with
    | .inl x,.inr y | .inr y,.inl x => 0<m (x,y)
    | _,_ => False
  symm := ⟨by rintro (x|y) (u|v) <;> simp_all⟩
  loopless := ⟨by rintro (x|y) <;> simp⟩

private def delta (u v : X ⊕ Y) (r : X × Y) : ℝ :=
  (if u=.inl r.1 ∧ v=.inr r.2 then 1 else 0) -
  (if u=.inr r.2 ∧ v=.inl r.1 then 1 else 0)

private def flux {m : X × Y → ℝ} {u v} (w : (supportGraph m).Walk u v) (r : X × Y) : ℝ :=
  match w with
  | .nil => 0
  | .cons (v := t) _ tail => delta u t r + flux tail r

omit [Fintype X] in
private theorem flux_row {m : X × Y → ℝ} {u v} (w : (supportGraph m).Walk u v) (x : X) :
    ∑ y, flux w (x,y) = (if u=.inl x then 1 else 0) - (if v=.inl x then 1 else 0) := by
  induction w with
  | nil => simp [flux]
  | @cons u t v edge tail ih =>
    simp only [flux,Finset.sum_add_distrib,ih]
    have step : ∑ y:Y, delta u t (x,y) = (if u=.inl x then 1 else 0) - (if t=.inl x then 1 else 0) := by
      cases u <;> cases t <;> simp [supportGraph] at edge <;>
        simp [delta,ite_and,Finset.sum_ite_irrel]
    rw [step]; ring

omit [Fintype Y] in
private theorem flux_col {m : X × Y → ℝ} {u v} (w : (supportGraph m).Walk u v) (y : Y) :
    ∑ x, flux w (x,y) = (if v=.inr y then 1 else 0) - (if u=.inr y then 1 else 0) := by
  induction w with
  | nil => simp [flux]
  | @cons u t v edge tail ih =>
    simp only [flux,Finset.sum_add_distrib,ih]
    have step : ∑ x:X, delta u t (x,y) = (if t=.inr y then 1 else 0) - (if u=.inr y then 1 else 0) := by
      cases u <;> cases t <;> simp [supportGraph] at edge <;>
        simp [delta,ite_and,Finset.sum_ite_irrel]
    rw [step]; ring

omit [Fintype X] [Fintype Y] in
private theorem flux_off {m : X × Y → ℝ} {u v} (w : (supportGraph m).Walk u v) (x : X) (y : Y)
    (off : s((Sum.inl x : X ⊕ Y),Sum.inr y) ∉ w.edges) : flux w (x,y)=0 := by
  induction w with
  | nil => rfl
  | @cons u t v edge tail ih =>
    simp only [Walk.edges_cons,List.mem_cons,not_or] at off
    rw [flux,ih off.2,add_zero]
    have dir : ¬(u=.inl x ∧ t=.inr y) := by rintro ⟨rfl,rfl⟩; exact off.1 rfl
    have rev : ¬(u=.inr y ∧ t=.inl x) := by rintro ⟨rfl,rfl⟩; exact off.1 (Sym2.eq_swap)
    simp [delta,dir,rev]

omit [Fintype X] [Fintype Y] in
private theorem flux_nonzero {m : X × Y → ℝ} {u} (w : (supportGraph m).Walk u u)
    (cycle : w.IsCycle) : ∃ r, flux w r ≠ 0 := by
  cases w with
  | nil => simp at cycle
  | @cons _ t _ edge tail =>
    have missing := ((Walk.cons_isCycle_iff _ _).mp cycle).2
    cases u with
    | inl x =>
      cases t with
      | inl x' => exact False.elim edge
      | inr y =>
        exact ⟨(x,y),by simp [flux,delta,flux_off tail x y missing]⟩
    | inr y =>
      cases t with
      | inr y' => exact False.elim edge
      | inl x =>
        have off : s((Sum.inl x : X ⊕ Y),Sum.inr y) ∉ tail.edges := by rwa [Sym2.eq_swap]
        exact ⟨(x,y),by simp [flux,delta,flux_off tail x y off]⟩

/-- An extreme transportation plan cannot have a positive bipartite cycle. -/
theorem transport_vertex_forest (p : X → ℝ) (q : Y → ℝ) (hn : ∑ x, p x=1)
    {m : X × Y → ℝ} (vertex : m ∈ (transport p q).extremePoints ℝ) : (supportGraph m).IsAcyclic := by
  classical
  intro u w cycle
  obtain ⟨r,nonzero⟩ := flux_nonzero w cycle
  have pos := (mem_transport p q hn m).mp vertex.1
  have off (s : X × Y) (h : m s=0) : flux w s=0 := by
    apply flux_off w s.1 s.2
    intro mem
    have a : 0<m s := w.adj_of_mem_edges mem
    linarith
  let shifted (e : ℝ) (s : X × Y) := m s+e*flux w s
  have nearby : ∀ᶠ e in nhds (0 : ℝ), ∀ s, 0 ≤ shifted e s := by
    apply Filter.eventually_all.mpr
    intro s
    by_cases hz : m s=0
    · exact Filter.Eventually.of_forall fun e => by simp [shifted,hz,off s hz]
    · have gt : 0<m s := lt_of_le_of_ne (pos.nonneg s.1 s.2) (Ne.symm hz)
      have cont : ContinuousAt (fun e => shifted e s) 0 := by unfold shifted; fun_prop
      exact (continuousAt_const.eventually_lt cont (by simpa [shifted] using gt)).mono fun _ h => h.le
  obtain ⟨d,hd,subset⟩ := Metric.mem_nhds_iff.mp nearby
  let e := d/2
  have ep : 0<e := half_pos hd
  have nn : ∀ s, 0≤shifted e s := subset (by simp [Metric.mem_ball,e,abs_of_pos hd]; linarith)
  have feasible : shifted e ∈ transport p q := by
    apply (mem_transport p q hn _).mpr
    refine ⟨fun x y => nn _,fun x => ?_,fun y => ?_⟩
    · simp [shifted,Finset.sum_add_distrib,← Finset.mul_sum,flux_row,pos.row]
    · simp [shifted,Finset.sum_add_distrib,← Finset.mul_sum,flux_col,pos.col]
  have eq := Compatibility.vertex_support_unique moments (Sum.elim p q) vertex feasible
    (fun s hs => by simp [shifted,hs,off s hs])
  have same := congrFun eq r
  change m r + e*flux w r = m r at same
  exact nonzero ((mul_eq_zero.mp (by linarith : e*flux w r=0)).resolve_left ep.ne')

/-- A transportation plan is a *finite* convex combination of vertices.
Finite support patterns distinguish all vertices, so no topological closure
is needed in Krein–Milman here. -/
theorem transport_convexHull_vertices (p : X → ℝ) (q : Y → ℝ) :
    convexHull ℝ ((transport p q).extremePoints ℝ) = transport p q := by
  classical
  let K := transport p q
  have finite : (K.extremePoints ℝ).Finite := by
    apply Set.Finite.of_injOn (f := fun m : X × Y → ℝ => {s | 0<m s})
      (t := Set.univ) (by simp [Set.MapsTo]) _ (Set.finite_univ)
    intro m hm z hz same
    have eq := Compatibility.vertex_support_unique moments (Sum.elim p q) hm hz.1 (fun r mr => by
      have iff : 0<m r ↔ 0<z r := Set.ext_iff.mp same r
      have le : z r ≤ 0 := le_of_not_gt fun h => by simpa [mr] using iff.mpr h
      exact le_antisymm le (hz.1.1.1 r))
    exact eq.symm
  have compact : IsCompact K := Compatibility.momentPolytope_compact _ _
  have convex : Convex ℝ K := by
    intro m hm z hz a b ha hb coeff
    have mn : ∑ r, m r=1 := hm.1.2
    have zn : ∑ r, z r=1 := hz.1.2
    refine ⟨⟨fun r => add_nonneg (mul_nonneg ha (hm.1.1 r)) (mul_nonneg hb (hz.1.1 r)),?_⟩,fun d => ?_⟩
    · change (∑ r, (a*m r+b*z r))=1
      simpa [Finset.sum_add_distrib,← Finset.mul_sum,mn,zn] using coeff
    · change (∑ r, (a*m r+b*z r)*moments r d)=_
      simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
      rw [hm.2 d,hz.2 d,← add_mul,coeff,one_mul]
  simpa only [(finite.isClosed_convexHull ℝ).closure_eq] using closure_convexHull_extremePoints compact convex

end WhichStep.Basic.Coupling

end

section

/-! ## Extreme joint laws of two finite laws

The joint laws of two finite laws `p` and `q` form a polytope. This section collects what a search
over its extreme points needs.

* `mem_extremePoints_isCoupling_iff`: an extreme joint law, written as a table with two arguments,
  is a vertex of `transport p q`.
* `exists_extreme_coupling_le`: for every cost and every joint law some extreme joint law costs at
  most as much.
* `cellForest_of_extreme`: the cells of positive probability of an extreme joint law have no cycle.
* `eq_of_extreme`: these cells determine the extreme joint law.
* `ncard_extreme_couplings_le`: if `p` and `q` have at most `n` possible outcomes each, they have at
  most `n ^ (2 n)` extreme joint laws.
-/

namespace WhichStep.Basic.Coupling

open Set
open Combinatorics (CellForest cellForest_of_isAcyclic)
open Probability (IsCoupling IsProbVec)

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] {p : X → ℝ}
  {q : Y → ℝ}

/-- An extreme joint law, written as a table with two arguments, is a vertex of the transportation
polytope. -/
theorem mem_extremePoints_isCoupling_iff (hp : ∑ x, p x = 1) {J : X → Y → ℝ} :
    J ∈ {L | IsCoupling p q L}.extremePoints ℝ ↔
      (fun r : X × Y => J r.1 r.2) ∈ (transport p q).extremePoints ℝ := by
  have image : {L | IsCoupling p q L} = LinearEquiv.curry ℝ ℝ X Y '' transport p q := by
    ext L
    constructor
    · exact fun hL => ⟨fun r => L r.1 r.2, (mem_transport p q hp _).mpr hL, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      exact (mem_transport p q hp m).mp hm
  rw [image, ← image_extremePoints]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact hm
  · exact fun h => ⟨_, h, rfl⟩

/-- **Extreme joint laws suffice.** For every cost and every joint law some extreme joint law costs
at most as much. -/
theorem exists_extreme_coupling_le (hp : ∑ x, p x = 1) {J : X → Y → ℝ} (hJ : IsCoupling p q J)
    (w : X → Y → ℝ) : ∃ L ∈ {L | IsCoupling p q L}.extremePoints ℝ,
      ∑ x, ∑ y, L x y * w x y ≤ ∑ x, ∑ y, J x y * w x y := by
  have mem : (fun r : X × Y => J r.1 r.2) ∈ convexHull ℝ ((transport p q).extremePoints ℝ) := by
    rw [transport_convexHull_vertices]
    exact (mem_transport p q hp _).mpr hJ
  let cost : (X × Y → ℝ) →ₗ[ℝ] ℝ := ∑ r, w r.1 r.2 • LinearMap.proj r
  have cost_apply (m : X × Y → ℝ) : cost m = ∑ x, ∑ y, m (x, y) * w x y := by
    simp [cost, Fintype.sum_prod_type, mul_comm]
  obtain ⟨m, vertex, le⟩ := (cost.concaveOn convex_univ).exists_le_of_mem_convexHull
    (subset_univ _) mem
  rw [cost_apply, cost_apply] at le
  exact ⟨fun x y => m (x, y), (mem_extremePoints_isCoupling_iff hp).mpr vertex, le⟩

/-- The cells of positive probability of an extreme joint law have no cycle. -/
theorem cellForest_of_extreme (hp : ∑ x, p x = 1) {J : X → Y → ℝ}
    (extreme : J ∈ {L | IsCoupling p q L}.extremePoints ℝ) :
    CellForest (Finset.univ.filter fun c : X × Y => J c.1 c.2 ≠ 0) :=
  cellForest_of_isAcyclic
    (transport_vertex_forest p q hp ((mem_extremePoints_isCoupling_iff hp).mp extreme))
    fun c hc => show 0 < J c.1 c.2 from
      lt_of_le_of_ne (extreme.1.nonneg _ _) (Finset.mem_filter.mp hc).2.symm

/-- **The cells determine an extreme joint law.** No other joint law of `p` and `q` lives on the
cells of an extreme one. -/
theorem eq_of_extreme (hp : ∑ x, p x = 1) {J L : X → Y → ℝ}
    (extreme : J ∈ {L | IsCoupling p q L}.extremePoints ℝ) (hL : IsCoupling p q L)
    (sub : ∀ x y, J x y = 0 → L x y = 0) : L = J := by
  have eq := Compatibility.vertex_support_unique _ _
    ((mem_extremePoints_isCoupling_iff hp).mp extreme) ((mem_transport p q hp _).mpr hL)
    fun r => sub r.1 r.2
  exact funext fun x => funext fun y => congrFun eq (x, y)

/-- **There are few extreme joint laws.** If `p` and `q` have at most `n` possible outcomes each,
then they have at most `n ^ (2 n)` extreme joint laws. Two maps between the possible outcomes
describe the cells of positive probability of such a law. -/
theorem ncard_extreme_couplings_le (hp : IsProbVec p) (hq : IsProbVec q) {n : ℕ}
    (rows : (Finset.univ.filter fun x => 0 < p x).card ≤ n)
    (columns : (Finset.univ.filter fun y => 0 < q y).card ≤ n) :
    ({J | IsCoupling p q J}.extremePoints ℝ).Finite ∧
      ({J | IsCoupling p q J}.extremePoints ℝ).ncard ≤ n ^ (2 * n) := by
  classical
  have one := hp.sum_eq_one
  obtain ⟨x₀, hx₀⟩ := hp.exists_pos
  obtain ⟨y₀, hy₀⟩ := hq.exists_pos
  have : Nonempty {x // 0 < p x} := ⟨⟨x₀, hx₀⟩⟩
  have : Nonempty {y // 0 < q y} := ⟨⟨y₀, hy₀⟩⟩
  -- two maps between the possible outcomes for each extreme joint law
  have maps (J : X → Y → ℝ) (extreme : J ∈ {J | IsCoupling p q J}.extremePoints ℝ) :
      ∃ m : ({x // 0 < p x} → {y // 0 < q y}) × ({y // 0 < q y} → {x // 0 < p x}),
        ∀ x y, J x.1 y.1 ≠ 0 ↔ m.1 x = y ∨ m.2 y = x := by
    have coupled : IsCoupling p q J := extreme.1
    have positive {x : X} {y : Y} (ne : J x y ≠ 0) : 0 < J x y :=
      lt_of_le_of_ne (coupled.nonneg x y) ne.symm
    let e : {x // 0 < p x} ⊕ {y // 0 < q y} ↪ X ⊕ Y :=
      ⟨Sum.map Subtype.val Subtype.val,
        Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩⟩
    have forest : CellForest (Finset.univ.filter fun c : {x // 0 < p x} × {y // 0 < q y} =>
        J c.1.1 c.2.1 ≠ 0) :=
      cellForest_of_isAcyclic ((transport_vertex_forest p q one
        ((mem_extremePoints_isCoupling_iff one).mp extreme)).of_comap e)
        fun c hc => show 0 < J c.1.1 c.2.1 from positive (Finset.mem_filter.mp hc).2
    obtain ⟨f, g, fg⟩ := forest.exists_maps
      (fun x => by
        by_contra! none
        refine x.2.ne' ((coupled.row x.1).symm.trans (Finset.sum_eq_zero fun y _ => ?_))
        by_contra ne
        exact none ⟨y, (positive ne).trans_le (coupled.le_right x.1 y)⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne⟩))
      (fun y => by
        by_contra! none
        refine y.2.ne' ((coupled.col y.1).symm.trans (Finset.sum_eq_zero fun x _ => ?_))
        by_contra ne
        exact none ⟨x, (positive ne).trans_le (coupled.le_left x y.1)⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne⟩))
    exact ⟨(f, g), fun x y => by simpa using fg x y⟩
  choose! m hm using maps
  have injective : InjOn m ({J | IsCoupling p q J}.extremePoints ℝ) := by
    intro J hJ L hL eq
    refine (eq_of_extreme one hJ hL.1 fun x y zero => ?_).symm
    by_cases hx : 0 < p x
    · by_cases hy : 0 < q y
      · by_contra ne
        exact (hm J hJ ⟨x, hx⟩ ⟨y, hy⟩).mpr (eq ▸ (hm L hL ⟨x, hx⟩ ⟨y, hy⟩).mp ne) zero
      · exact hL.1.eq_zero_of_right_eq_zero (le_antisymm (not_lt.mp hy) (hq.nonneg y)) x
    · exact hL.1.eq_zero_of_left_eq_zero (le_antisymm (not_lt.mp hx) (hp.nonneg x)) y
  have finite : ({J | IsCoupling p q J}.extremePoints ℝ).Finite :=
    Finite.of_injOn (mapsTo_univ _ _) injective finite_univ
  refine ⟨finite, (ncard_le_ncard_of_injOn m (fun _ _ => mem_univ _) injective
    finite_univ).trans ?_⟩
  have pos : 0 < n := (Finset.card_pos.mpr
    ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩⟩).trans_le rows
  rw [ncard_univ, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype, two_mul, pow_add]
  exact Nat.mul_le_mul
    ((Nat.pow_le_pow_left columns _).trans (Nat.pow_le_pow_right pos rows))
    ((Nat.pow_le_pow_left rows _).trans (Nat.pow_le_pow_right pos columns))

end WhichStep.Basic.Coupling

end
