module

public import WhichStep.Basic.Coupling2

/-! The short-horizon prompt case. Arbitrary first-step
couplings decompose into transportation vertices. On each vertex's positive
forest the second-step conditional couplings have a common response table.
-/

@[expose] public section

namespace WhichStep.Basic.Compatibility.ShortHorizon

open Set
open Probability (IsCoupling pushMass pushMass_nonneg)
open Probability (IsProbVec IsRowStochastic)
variable {X Y V : Type*} [Fintype X] [Fintype Y] [Fintype V]
  [DecidableEq X] [DecidableEq Y] [DecidableEq V]
abbrev Law (X Y V : Type*) := X × Y → V → V → ℝ

variable (p : X → ℝ) (q : Y → ℝ) (k : X ⊕ Y → V → ℝ)

/-- Conditional marginal constraints written before division by the mass of
the history, so zero histories and convex combinations behave linearly. -/
def Stepwise : Set (Law X Y V) := {L | ∃ J ∈ Coupling.transport p q, ∀ s : X × Y,
  IsCoupling (fun a => J s*k (.inl s.1) a) (fun b => J s*k (.inr s.2) b) (L s)}

def emission (m : (X ⊕ Y → V) → ℝ) (s : X × Y) (a b : V) :=
  pushMass (fun r : X ⊕ Y → V => (r (.inl s.1),r (.inr s.2))) m (a,b)

def Noise : Set (Law X Y V) := {L | ∃ J ∈ Coupling.transport p q, ∃ m ∈ tablePolytope k,
  ∀ s a b, L s a b = J s * emission m s a b}

private theorem emission_coupled {m : (X ⊕ Y → V) → ℝ} (hm : m ∈ tablePolytope k) (s : X × Y) :
    IsCoupling (k (.inl s.1)) (k (.inr s.2)) (emission m s) := by
  refine ⟨fun a b => pushMass_nonneg _ hm.1 _,fun a => ?_,fun b => ?_⟩
  · unfold emission pushMass
    rw [Finset.sum_comm]
    simpa [Prod.ext_iff,ite_and,Finset.sum_ite_irrel,pushMass] using hm.2.2 (.inl s.1) a
  · unfold emission pushMass
    rw [Finset.sum_comm]
    simpa [Prod.ext_iff,and_comm,ite_and,Finset.sum_ite_irrel,pushMass] using hm.2.2 (.inr s.2) b

theorem noise_subset : Noise p q k ⊆ Stepwise p q k := by
  rintro L ⟨J,hJ,m,hm,path⟩
  refine ⟨J,hJ,fun s => ?_⟩
  have eq : L s=fun a b => J s*emission m s a b := funext fun a => funext fun b => path s a b
  rw [eq]
  exact (emission_coupled k hm s).smul (hJ.1.1 s)

omit [DecidableEq V] in
theorem stepwise_convex (pn : ∑ x, p x=1) : Convex ℝ (Stepwise p q k) := by
  rintro L ⟨J,hJ,lc⟩ M ⟨H,hH,mc⟩ a b ha hb ab
  let Q := a • J + b • H
  refine ⟨Q,?_,fun s => ?_⟩
  · apply (Coupling.mem_transport p q pn _).mpr
    have h := (((Coupling.mem_transport p q pn _).mp hJ).smul ha).add
      (((Coupling.mem_transport p q pn _).mp hH).smul hb)
    rw [← add_smul, ← add_smul, ab, one_smul, one_smul] at h
    exact h
  · have h := ((lc s).smul ha).add ((mc s).smul hb)
    simpa [Q,Pi.add_def,Pi.smul_def,add_mul,mul_assoc] using h

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [DecidableEq V] in
/-- Complete each positive first-step cell by conditioning. At zero cells
use a product coupling, without constraining the trajectory. -/
private theorem disintegrate (nn : IsRowStochastic k)
    {L : Law X Y V} {J : X × Y → ℝ} (pos : ∀ s,0≤J s)
    (hc : ∀ s : X × Y, IsCoupling (fun a => J s*k (.inl s.1) a) (fun b => J s*k (.inr s.2) b) (L s)) :
    ∃ K : Law X Y V, (∀ s, IsCoupling (k (.inl s.1)) (k (.inr s.2)) (K s)) ∧
      ∀ s a b, L s a b=J s*K s a b := by
  have kn : ∀ i, ∑ a, k i a=1 := nn.sum_eq_one
  replace nn : ∀ i a, 0≤k i a := nn.nonneg
  have h (s : X × Y) : ∃ K, IsCoupling (k (.inl s.1)) (k (.inr s.2)) K ∧ ∀ a b, L s a b=J s*K a b := by
    by_cases hz : J s=0
    · obtain ⟨M,hm⟩ := Probability.exists_coupling (nn (.inl s.1)) (nn (.inr s.2)) ((kn _).trans (kn _).symm)
      refine ⟨M,hm,fun a b => ?_⟩
      have le := Finset.single_le_sum (f := L s a) (fun z _ => (hc s).nonneg a z) (Finset.mem_univ b)
      rw [(hc s).row,hz,zero_mul] at le
      simpa [hz] using le_antisymm le ((hc s).nonneg a b)
    · refine ⟨fun a b => (J s)⁻¹*L s a b,?_,fun a b => by field_simp⟩
      simpa [hz,← mul_assoc,Pi.smul_def] using (hc s).smul (inv_nonneg.mpr (pos s))
  choose K coupled path using h
  exact ⟨K,coupled,path⟩

private def oriented (K : Law X Y V) : X ⊕ Y → X ⊕ Y → V → V → ℝ
  | .inl x,.inr y,a,b => K (x,y) a b
  | .inr y,.inl x,a,b => K (x,y) b a
  | _,_,_,_ => 0

/-- Every coupling of the second-step kernels is a common table when
restricted to the positive support of a transportation vertex. -/
theorem realize_vertex (pn : ∑ x, p x=1) (nn : IsRowStochastic k)
    (K : Law X Y V) (hK : ∀ s, IsCoupling (k (.inl s.1)) (k (.inr s.2)) (K s))
    {J : X × Y → ℝ} (v : J ∈ (Coupling.transport p q).extremePoints ℝ) :
    (fun s a b => J s*K s a b) ∈ Noise p q k := by
  have kn : ∀ i, ∑ a, k i a=1 := nn.sum_eq_one
  replace nn : ∀ i a, 0≤k i a := nn.nonneg
  obtain ⟨m,hm⟩ := forest_gluing (Coupling.supportGraph J) (Coupling.transport_vertex_forest p q pn v) k (IsRowStochastic.mk nn kn) (oriented K)
    (by rintro (x|y) (z|w) adj
        · exact False.elim adj
        · exact hK (x,w)
        · exact (hK (z,y)).transpose
        · exact False.elim adj)
    (by rintro (x|y) (z|w) adj <;> intros <;> rfl)
  refine ⟨J,v.1,m,⟨hm.nonneg,hm.norm,fun i a => congrFun (hm.coordinate i) a⟩,fun s a b => ?_⟩
  by_cases zero : J s=0
  · simp [zero]
  · have edge : (Coupling.supportGraph J).Adj (.inl s.1) (.inr s.2) := lt_of_le_of_ne (v.1.1.1 s) (Ne.symm zero)
    exact congrArg (J s * ·) (hm.pair edge a b).symm

/-- Equality of the short-prompt stepwise class and the (unclosed) convex
hull of the independent-noise class. -/
theorem convexHull_noise (pn : ∑ x, p x=1) (nn : IsRowStochastic k) :
    convexHull ℝ (Noise p q k) = Stepwise p q k := by
  have kn : ∀ i, ∑ a, k i a=1 := nn.sum_eq_one
  replace nn : ∀ i a, 0≤k i a := nn.nonneg
  refine Set.Subset.antisymm (convexHull_min (noise_subset p q k) (stepwise_convex p q k pn)) ?_
  rintro L ⟨J,hJ,h⟩
  obtain ⟨K,hK,path⟩ := disintegrate k (IsRowStochastic.mk nn kn) hJ.1.1 h
  let F : (X × Y → ℝ) →ₗ[ℝ] Law X Y V :=
    { toFun := fun j s a b => j s*K s a b
      map_add' := by intros; funext s a b; exact add_mul _ _ _
      map_smul' := by intros; funext s a b; exact mul_assoc _ _ _ }
  have eq : L=F J := funext fun s => funext fun a => funext fun b => path s a b
  rw [eq]
  have inside : F J ∈ F '' convexHull ℝ ((Coupling.transport p q).extremePoints ℝ) :=
    ⟨J,by rwa [Coupling.transport_convexHull_vertices],rfl⟩
  rw [F.image_convexHull] at inside
  exact convexHull_mono (by
    rintro _ ⟨j,vert,rfl⟩
    exact realize_vertex p q k pn (IsRowStochastic.mk nn kn) K hK vert) inside

theorem noise_compact (base : V) (kn : ∀ i, ∑ a, k i a=1) : IsCompact (Noise p q k) := by
  let F (z : (X × Y → ℝ) × ((X ⊕ Y → V) → ℝ)) : Law X Y V :=
    fun s a b => z.1 s * emission z.2 s a b
  have image : Noise p q k = F '' ((Coupling.transport p q) ×ˢ (tablePolytope k)) := by
    ext L
    constructor
    · rintro ⟨j,h,m,hm,path⟩
      exact ⟨(j,m),⟨h,hm⟩,(funext fun s => funext fun a => funext fun b => path s a b).symm⟩
    · rintro ⟨⟨j,m⟩,⟨h,hm⟩,rfl⟩
      exact ⟨j,h,m,hm,fun _ _ _ => rfl⟩
  rw [image]
  apply ((momentPolytope_compact _ _).prod (tablePolytope_compact (fun _ => base) k kn)).image
  unfold F emission pushMass
  apply continuous_pi; intro s
  apply continuous_pi; intro a
  apply continuous_pi; intro b
  apply Continuous.mul (by fun_prop)
  apply continuous_finsetSum; intro r _
  split <;> fun_prop

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- A continuous linear query on a compact nonempty class attains both
extrema; these very same witnesses optimize it over its whole convex hull. -/
theorem hull_query_extrema {A B : Set E} (compact : IsCompact A) (ne : A.Nonempty)
    (eq : convexHull ℝ A=B) (f : E →ₗ[ℝ] ℝ) (cont : Continuous f) :
    ∃ l ∈ A, ∃ h ∈ A, ∀ z ∈ B, f l ≤ f z ∧ f z ≤ f h := by
  obtain ⟨l,hl,lo⟩ := compact.exists_isMinOn ne cont.continuousOn
  obtain ⟨h,hh,hi⟩ := compact.exists_isMaxOn ne cont.continuousOn
  have bounded : f '' A ⊆ Icc (f l) (f h) := by rintro _ ⟨x,hx,rfl⟩; exact ⟨lo hx,hi hx⟩
  have convex := convexHull_min bounded (convex_Icc (𝕜 := ℝ) _ _)
  refine ⟨l,hl,h,hh,fun z hz => convex ?_⟩
  rw [← f.image_convexHull,eq]
  exact ⟨z,hz,rfl⟩

theorem query_extrema (base : V) (hp : IsProbVec p) (hq : IsProbVec q)
    (nn : IsRowStochastic k)
    (f : Law X Y V →ₗ[ℝ] ℝ) :
    ∃ l ∈ Noise p q k, ∃ h ∈ Noise p q k, ∀ z ∈ Stepwise p q k, f l ≤ f z ∧ f z ≤ f h := by
  obtain ⟨hp, pn⟩ := hp
  obtain ⟨hq, qn⟩ := hq
  have kn : ∀ i, ∑ a, k i a=1 := nn.sum_eq_one
  replace nn : ∀ i a, 0≤k i a := nn.nonneg
  apply hull_query_extrema (noise_compact p q k base kn) _ (convexHull_noise p q k pn (IsRowStochastic.mk nn kn))
    f f.continuous_of_finiteDimensional
  obtain ⟨j,h⟩ := Probability.exists_coupling hp hq (pn.trans qn.symm)
  obtain ⟨m,hm⟩ := tablePolytope_nonempty k (fun i => ⟨nn i, kn i⟩)
  exact ⟨_,fun s => j s.1 s.2,(Coupling.mem_transport p q pn _).mpr h,m,hm,fun _ _ _ => rfl⟩

end WhichStep.Basic.Compatibility.ShortHorizon
