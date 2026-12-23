module

public import WhichStep.Joint.EarlyComponentsStatement
public import WhichStep.Joint.FrequencyCertificate

/-! # Posterior rows realizing an early tuple law

At each depth, draw its tuple, then draw answers independently given that tuple.
The coordinates outside the chosen sites can take any admissible marginals.
The full table has independent rows, and projecting to the sites recovers the joint
answer law, even when several of them belong to the same row.
-/

@[expose] public section

namespace WhichStep.Joint.EarlySlots

open Basic.Sequence Basic.Probability EarlyComponents
open scoped Classical

variable {V I D Y : Type} {T : ℕ} {E : D → Type}

/-- Products of functions of independent tuples factor when each tuple affects at
most one factor. A depth without any tuple has a constant factor. -/
theorem factor_depths [Fintype D] [DecidableEq D] [∀ d, Fintype (E d)]
    {u : ∀ d, E d → ℝ} (hu : ∀ d, IsProbVec (u d))
    (e : D → Fin T) (f : Fin T → (∀ d, E d) → ℝ)
    (dep : ∀ r z w, (∀ d, e d = r → z d = w d) → f r z = f r w)
    (A : Finset (Fin T)) :
    (∑ z, tensor u z * ∏ r ∈ A, f r z) =
      ∏ r ∈ A, ∑ z, tensor u z * f r z := by
  induction A using Finset.induction_on with
  | empty => simp [(isProbVec_tensor hu).sum_eq_one]
  | @insert r A hr ih =>
    have disj : Disjoint (Finset.univ.filter fun d => e d = r)
        (Finset.univ.filter fun d => e d ∈ A) := by
      simp only [Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun d eq mem => hr (eq ▸ mem)
    simp only [Finset.prod_insert hr]
    rw [sum_tensor_mul_mul (p := u) (f := f r) (g := fun z => ∏ s ∈ A, f s z)
      (fun d => (hu d).sum_eq_one) disj, ih]
    · intro z w eq
      exact dep r z w fun d hd => eq d (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
    · intro z w eq
      exact Finset.prod_congr rfl fun s hs => dep s z w fun d hd =>
        eq d (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd.symm ▸ hs⟩)

variable [Fintype V] [Fintype I]

/-- Restricting a product of conditionally independent answers to an arbitrary set
of distinct sites keeps their product law. -/
theorem push_sites (idx : I ↪ Point V T) (k : Point V T → V → ℝ)
    (hk : ∀ p, IsProbVec (k p)) :
    pushMass (fun (z : (r : Fin T) → StepRow V r) i => z (idx i).1 (idx i).2)
      (tensor (fun r => tensor (fun h => k ⟨r, h⟩))) = tensor (fun i => k (idx i)) := by
  funext a
  let L : Point V T → V → ℝ := Function.extend idx
    (fun i b => if b = a i then k (idx i) b else 0) k
  have site (i b) : L (idx i) b = if b = a i then k (idx i) b else 0 := by
    rw [show L (idx i) = _ from idx.injective.extend_apply _ k i]
  have other (p) (h : p ∉ Set.range idx) : L p = k p :=
    Function.extend_apply' _ _ _ h
  have atom (z : (r : Fin T) → StepRow V r) :
      (if (fun i => z (idx i).1 (idx i).2) = a then
          tensor (fun r => tensor (fun h => k ⟨r, h⟩)) z else 0) =
        tensor (fun r => tensor (fun h => L ⟨r, h⟩)) z := by
    by_cases eq : (fun i => z (idx i).1 (idx i).2) = a
    · rw [ite_eq_left eq]
      have same (p : Point V T) : k p (z p.1 p.2) = L p (z p.1 p.2) := by
        by_cases hit : p ∈ Set.range idx
        · obtain ⟨i, rfl⟩ := hit
          rw [site, ite_eq_left (congrFun eq i)]
        rw [other _ hit]
      exact Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun h _ => same ⟨r, h⟩
    · rw [ite_eq_right eq]
      obtain ⟨i, ne⟩ := Function.ne_iff.mp eq
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ (idx i).1) ?_
      refine Finset.prod_eq_zero (Finset.mem_univ (idx i).2) ?_
      exact (site i _).trans (ite_eq_right ne)
  unfold pushMass
  simp_rw [atom]
  rw [tensor_sum]
  simp_rw [tensor_sum]
  symm
  change (∏ i, k (idx i) (a i)) = _
  rw [← Fintype.prod_sigma' (fun r h => ∑ b, L ⟨r, h⟩ b)]
  refine Fintype.prod_of_injective idx idx.injective _ _ ?_ ?_
  · intro p hp
    rw [other p hp]
    exact (hk p).sum_eq_one
  · intro i
    simp [site]

variable [Fintype D] [DecidableEq D] [∀ d, Fintype (E d)]

/-- Drawing separate tuples at each depth and then conditionally independent
answers realizes the requested joint law on any collection of sites. -/
theorem mix_sites (idx : I ↪ Point V T) (e : D → Fin T)
    {u : ∀ d, E d → ℝ} (hu : ∀ d, IsProbVec (u d))
    (L : Point V T → (∀ d, E d) → V → ℝ)
    (law : ∀ p z, IsProbVec (L p z))
    (dep : ∀ p z w, (∀ d, e d = p.1 → z d = w d) → L p z = L p w) :
    let q := fun (r : Fin T) => mixRows (tensor u)
      (fun z => tensor (fun h => L ⟨r, h⟩ z))
    pushMass (fun (z : (r : Fin T) → StepRow V r) i => z (idx i).1 (idx i).2) (tensor q) =
      mixRows (tensor u) (fun z => tensor (fun i => L (idx i) z)) := by
  intro q
  have factors : tensor q = mixRows (tensor u)
      (fun z => tensor (fun r => tensor (fun h => L ⟨r, h⟩ z))) := by
    funext y
    symm
    refine factor_depths hu e (fun r z => tensor (fun h => L ⟨r, h⟩ z) (y r)) ?_ _
    intro r z w eq
    exact Finset.prod_congr rfl fun h _ => congrFun (dep ⟨r, h⟩ z w eq) _
  rw [factors, pushMass_mixRows]
  exact congrArg (mixRows (tensor u)) (funext fun z =>
    push_sites idx (fun p => L p z) (fun p => law p z))

variable [Inhabited V] [DecidableEq I] {K : TokenKernel V} {s : Fin T → V}

/-- **Tuple laws have a posterior realization.** Choose one tuple independently
at each represented depth, read a label at each site and draw conditionally
independent answers. If the marginal answer caps hold then there are full
independent posterior rows with exactly this joint law at the sites. -/
theorem tupleRows (hK : IsRowStochastic K) (hs : Observed K s) (idx : I ↪ Point V T)
    (e : D ↪ Fin T) (depth : I → D) (depth_match : ∀ i, e (depth i) = (idx i).1)
    (read : ∀ i, E (depth i) → Y)
    {u : ∀ d, E d → ℝ} {k : I → Y → V → ℝ} {p : I → V → ℝ}
    (hu : ∀ d, IsProbVec (u d)) (hk : ∀ i, IsRowStochastic (k i))
    (hmarg : ∀ i, pushMass (fun a : I → V => a i)
      (mixRows (tensor u) (fun z => tensor (fun i => k i (read i (z (depth i)))))) = p i)
    (hcap : ∀ i x, p i x ≤ min 1 (answerCap K s (idx i).1 ((idx i).2, x))) :
    ∃ q : (r : Fin T) → StepRow V r → ℝ, (∀ r, PosteriorRow K s r (q r)) ∧
      pushMass (fun (z : (r : Fin T) → StepRow V r) i => z (idx i).1 (idx i).2) (tensor q) =
        mixRows (tensor u) (fun z => tensor (fun i => k i (read i (z (depth i))))) := by
  obtain ⟨q₀, hq₀⟩ := exists_posteriorRow hK hs
  let base (j : Point V T) := pushMass (fun y => y j.2) (q₀ j.1)
  let C (i : I) (z : ∀ d, E d) := k i (read i (z (depth i)))
  let L := Function.extend idx C (fun j _ => base j)
  have site (i) : L (idx i) = C i := idx.injective.extend_apply _ _ i
  have other (j) (h : j ∉ Set.range idx) : L j = fun _ => base j :=
    Function.extend_apply' _ _ _ h
  have law (j z) : IsProbVec (L j z) := by
    by_cases hit : j ∈ Set.range idx
    · obtain ⟨i, rfl⟩ := hit
      rw [site]
      exact (hk i).row _
    rw [other _ hit]
    exact isProbVec_pushMass _ (hq₀ _).law
  have dep (j z w) (eq : ∀ d, e d = j.1 → z d = w d) : L j z = L j w := by
    by_cases hit : j ∈ Set.range idx
    · obtain ⟨i, rfl⟩ := hit
      rw [site]
      simp only [C, eq _ (depth_match i)]
    rw [other _ hit]
  let q (r : Fin T) := mixRows (tensor u) (fun z => tensor (fun h => L ⟨r, h⟩ z))
  have prob (r) : IsProbVec (q r) := isProbVec_mixRows
    (fun z => isProbVec_tensor fun h => law ⟨r, h⟩ z) (isProbVec_tensor hu)
  refine ⟨q, ?_, ?_⟩
  · have marg (j : Point V T) :
        pushMass (fun y => y j.2) (q j.1) = mixRows (tensor u) (L j) := by
      unfold q
      rw [pushMass_mixRows]
      exact congrArg (mixRows (tensor u)) (funext fun z =>
        pushMass_eval_tensor_of_normalized (fun h => L ⟨j.1, h⟩ z) j.2
          fun h _ => (law ⟨j.1, h⟩ z).sum_eq_one)
    have cap (j : Point V T) (x) : mixRows (tensor u) (L j) x ≤ answerCap K s j.1 (j.2, x) := by
      by_cases hit : j ∈ Set.range idx
      · obtain ⟨i, rfl⟩ := hit
        rw [site]
        have eq := hmarg i
        rw [pushMass_mixRows] at eq
        have same : mixRows (tensor u) (C i) = p i := by
          refine Eq.trans (congrArg (mixRows (tensor u)) ?_) eq
          exact funext fun z => (pushMass_eval_tensor_of_normalized (fun t => C t z) i
            (fun t _ => ((hk t).row _).sum_eq_one)).symm
        rw [same]
        exact (hcap i x).trans (min_le_right _ _)
      have adm : q₀ j.1 ∈ {v | PosteriorRow K s j.1 v} := hq₀ _
      rw [posteriorRow_eq_capped hK hs] at adm
      rw [other _ hit]
      simp only [mixRows, ← Finset.sum_mul, (isProbVec_tensor hu).sum_eq_one, one_mul]
      simpa [base, pushMass, mul_ite] using adm.2 (j.2, x)
    intro r
    change q r ∈ {v | PosteriorRow K s r v}
    rw [posteriorRow_eq_capped hK hs]
    refine ⟨prob r, fun ⟨h, x⟩ => ?_⟩
    have le := cap ⟨r, h⟩ x
    rw [← marg] at le
    simpa [pushMass, mul_ite] using le
  · have eq := mix_sites idx e hu L law dep
    simpa only [site] using eq

end WhichStep.Joint.EarlySlots
