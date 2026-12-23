module

public import WhichStep.Structural.Names

/-! # Leaving out variables that have names

In this file the variables of a model have names in a type `κ`. To leave out a variable means to
substitute it out. All other variables keep their names and their ranks (`leaveOut`). If a rule
ignores variables without inputs, and perhaps also variables that nothing reads, then it ignores
any finite number of them together (`NamedRule.ignores_many`).

The proof needs three facts about models.

* A model is determined by its ranks and its solutions (`Model.eq_of_solve`).
* A refinement without new variables has the same arrows, the same detours and the same
  bystanders (`reads_along`, `detour_along`, `Bystander.along`).
* When `v` is left out, `i` reads `k` only if it did so before, or if `i` read `v` and `v` read
  `k` (`reads_leaveOut`).
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-! ## Models with the same solutions -/

section

variable {U ι κ : Type} {V : ι → Type} {W : κ → Type}

/-- **A model is determined by its ranks and its solutions.** -/
theorem Model.eq_of_solve {M M' : Model U ι V} (rank : ∀ i, M.rank i = M'.rank i)
    (same : ∀ u d i, M.solve u d i = M'.solve u d i) : M = M' := by
  obtain ⟨r, e⟩ := M
  obtain ⟨r', e'⟩ := M'
  have h : r = r' := funext rank
  subst h
  congr
  funext u i a
  let s : (j : ι) → V j := fun j =>
    if h : r j < r i then a j h else (Model.mk r e).actual u j
  have ha : a = fun j _ => s j := by
    funext j h
    exact (dite_eq_left h).symm
  rw [ha]
  exact ((Model.mk r e).eqn_eq_solve u i s).trans
    ((same u _ i).trans ((Model.mk r e').eqn_eq_solve u i s).symm)

/-- If a model refines two others in the same way, then these have the same solutions. -/
theorem Refines.same_solve {e : ι → κ} (inj : ∀ i j, e i = e j → i = j) {N : Model U κ W}
    {M M' : Model U ι (fun i => W (e i))} (h : Refines e N M) (h' : Refines e N M') (u : U)
    (d : Act (fun i => W (e i))) (i : ι) : M.solve u d i = M'.solve u d i :=
  (h u d _ (push_lifts inj d) i).symm.trans (h' u d _ (push_lifts inj d) i)

/-- If there are no new variables, then every intervention on `N` is one on `M`. -/
theorem Refines.solve_onto {f : ι → κ} (onto : ∀ k, ∃ i, f i = k) {N : Model U κ W}
    {M : Model U ι (fun i => W (f i))} (ref : Refines f N M) (u : U) (D : Act W) (i : ι) :
    N.solve u D (f i) = M.solve u (fun i => D (f i)) i :=
  ref u _ D ⟨fun _ => rfl, fun k h => (onto k).elim fun i q => absurd q (h i)⟩ i

/-- A projection of a projection is a projection. -/
theorem Model.project_project {ι₁ : Type} (N : Model U κ W) {f : ι₁ → κ} {e : ι → ι₁}
    (injf : ∀ i j, f i = f j → i = j) (inje : ∀ i j, e i = e j → i = j) :
    (N.project f).project e = N.project (fun i => f (e i)) := by
  refine Model.eq_of_solve (fun _ => rfl) (fun u d i => ?_)
  exact Refines.same_solve (W := W) (e := fun i => f (e i))
    (fun i j q => inje _ _ (injf _ _ q))
    (Refines.trans injf (N.refines_project injf) ((N.project f).refines_project inje))
    (N.refines_project (fun i j q => inje _ _ (injf _ _ q))) u d i

/-- If `N` and `N₁` both refine `M`, and `N₁` has the variables of `M` only, then `N` refines
`N₁`. -/
theorem Refines.of_onto {ι₁ : Type} {e : ι₁ → κ} {f : ι → ι₁} (onto : ∀ k, ∃ i, f i = k)
    {N : Model U κ W} {N₁ : Model U ι₁ (fun k => W (e k))} {M : Model U ι (fun i => W (e (f i)))}
    (h : Refines (fun i => e (f i)) N M) (h₁ : Refines (W := fun k => W (e k)) f N₁ M) :
    Refines e N N₁ := by
  intro u d D ⟨old, new⟩ k
  obtain ⟨i, rfl⟩ := onto k
  rw [h₁.solve_onto onto]
  exact h u _ D ⟨fun i => old (f i), fun k n => new k (fun j q => by
    obtain ⟨i, rfl⟩ := onto j
    exact n i q)⟩ i

/-- If the equation of `k` gives different values in two states that differ only in the value of
`j`, then `j` comes before `k` in every order that fits. -/
theorem Fits.before {M : Model U ι V} {r : ι → Nat} (fit : Fits M r) {u : U} {k j : ι}
    (s t : (i : ι) → V i) (same : ∀ i, i ≠ j → s i = t i)
    (ne : M.eqn u k (fun i _ => s i) ≠ M.eqn u k (fun i _ => t i)) : r j < r k :=
  Classical.byContradiction fun n => ne (fit u k s t fun i l => same i fun q => n (q ▸ l))

/-! ## The same model with other names has the same arrows -/

section

variable {f : ι → κ} (inj : ∀ i j, f i = f j → i = j) (onto : ∀ k, ∃ i, f i = k)
  {N : Model U κ W} {M : Model U ι (fun i => W (f i))} (ref : Refines f N M) {u : U}
include inj onto

/-- Values for the old names are values for the new names. -/
theorem extend_along (c : (i : ι) → W (f i)) : ∃ c' : (k : κ) → W k, ∀ i, c' (f i) = c i := by
  have each : ∀ k, ∃ v : W k, ∀ i, f i = k → HEq (c i) v := by
    intro k
    obtain ⟨i, rfl⟩ := onto k
    exact ⟨c i, fun j q => by rw [inj _ _ q]⟩
  exact ⟨fun k => (each k).choose, fun i => (eq_of_heq ((each (f i)).choose_spec i rfl)).symm⟩

include ref

/-- If `N` refines `M` without new variables, then a bystander in `M` is one in `N`. -/
theorem Bystander.along {x y : ι} (h : Bystander M u x y) : Bystander N u (f x) (f y) := by
  intro d d' same
  rw [ref.solve_onto onto, ref.solve_onto onto]
  exact h _ _ (fun k q => same _ (fun r => q (inj _ _ r)))

omit onto in
/-- The equations are the same. -/
theorem eqn_along (onto : ∀ k, ∃ i, f i = k) (i : ι) (s : (k : κ) → W k) :
    M.eqn u i (fun j _ => s (f j)) = N.eqn u (f i) (fun k _ => s k) := by
  rw [M.eqn_eq_solve, N.eqn_eq_solve, ref.solve_onto onto]
  congr 1
  funext j
  by_cases q : j = i
  · exact (ite_eq_left q).trans (ite_eq_left (congrArg f q)).symm
  · exact (ite_eq_right q).trans (ite_eq_right (fun r => q (inj _ _ r))).symm

/-- The arrows are the same. -/
theorem reads_along {i j : ι} : Reads N u (f i) (f j) ↔ Reads M u i j := by
  rw [reads_iff, reads_iff]
  constructor
  · rintro ⟨s, s', same, ne⟩
    refine ⟨fun i => s (f i), fun i => s' (f i), fun k q => same _ (fun r => q (inj _ _ r)), ?_⟩
    rw [eqn_along inj ref onto, eqn_along inj ref onto]
    exact ne
  · rintro ⟨s, s', same, ne⟩
    obtain ⟨t, ht⟩ := extend_along inj onto s
    obtain ⟨t', ht'⟩ := extend_along inj onto s'
    refine ⟨t, t', fun k q => ?_, ?_⟩
    · obtain ⟨i', rfl⟩ := onto k
      rw [ht, ht']
      exact same i' (fun r => q (congrArg f r))
    · rw [← eqn_along inj ref onto, ← eqn_along inj ref onto,
        show (fun j (_ : M.rank j < M.rank i) => t (f j)) = fun j _ => s j from
          funext fun j => funext fun _ => ht j,
        show (fun j (_ : M.rank j < M.rank i) => t' (f j)) = fun j _ => s' j from
          funext fun j => funext fun _ => ht' j]
      exact ne

/-- The detours are the same. -/
theorem detour_along {h : ι} : Detour N u (f h) ↔ Detour M u h := by
  constructor
  · rintro ⟨k, j, kh, hj, kj⟩
    obtain ⟨k, rfl⟩ := onto k
    obtain ⟨j, rfl⟩ := onto j
    exact ⟨k, j, (reads_along inj onto ref).mp kh, (reads_along inj onto ref).mp hj,
      (reads_along inj onto ref).mp kj⟩
  · rintro ⟨k, j, kh, hj, kj⟩
    exact ⟨f k, f j, (reads_along inj onto ref).mpr kh, (reads_along inj onto ref).mpr hj,
      (reads_along inj onto ref).mpr kj⟩

omit ref in
/-- A bijection does not change how many things have a property. -/
theorem exactly_along {n : Nat} {P : κ → Prop} {Q : ι → Prop} (h : ∀ i, P (f i) ↔ Q i)
    (e : Exactly n Q) : Exactly n P := by
  obtain ⟨g, injg, all⟩ := e
  refine ⟨fun a => f (g a), fun a b q => injg _ _ (inj _ _ q), fun k => ?_⟩
  obtain ⟨i, rfl⟩ := onto k
  exact (h i).trans ((all i).trans ⟨fun ⟨a, q⟩ => ⟨a, congrArg f q⟩,
    fun ⟨a, q⟩ => ⟨a, inj _ _ q⟩⟩)

end

end

/-! ## Leaving out variables -/

section

variable {U κ β : Type}

/-- The model without the variable `v`, which is substituted out. All other variables keep their
names and their ranks. -/
noncomputable abbrev leaveOut {S : κ → Prop} {W : {k // S k} → Type}
    (N : Model U {k // S k} W) (v : {k // S k}) :
    Model U {k // S k ∧ k ≠ v.val} (fun k => W (keep (fun _ h => h.1) k)) :=
  N.project (keep fun _ h => h.1)

/-- The verdicts of `Δ` do not change when a variable of kind `P` is left out. -/
def NamedRule.Ignores (Δ : NamedRule U κ β)
    (P : ∀ {κ : Type} {W : κ → Type}, Model U κ W → U → κ → Prop) : Prop :=
  ∀ (S : κ → Prop) (W : {k // S k} → Type) (N : Model U {k // S k} W) (u : U) (v : {k // S k}),
    P N u v → ∀ (C : {k // S k ∧ k ≠ v.val} → Prop) (y : {k // S k ∧ k ≠ v.val}), ¬ C y →
      Δ S W N u (fun k => ∃ i, C i ∧ keep (fun _ h => h.1) i = k) (keep (fun _ h => h.1) y) =
        Δ _ _ (leaveOut N v) u C y

section

variable {S : κ → Prop} {W : {k // S k} → Type}

/-- **Arrows after a removal.** If `i` reads `k` once `v` is left out, then `i` read `k` before,
or `i` read `v` and `v` read `k`. -/
theorem reads_leaveOut (N : Model U {k // S k} W) (u : U) (v : {k // S k})
    {i k : {k // S k ∧ k ≠ v.val}} (h : Reads (leaveOut N v) u i k) :
    Reads N u (keep (fun _ h => h.1) i) (keep (fun _ h => h.1) k) ∨
      (Reads N u (keep (fun _ h => h.1) i) v ∧ Reads N u v (keep (fun _ h => h.1) k)) := by
  let f : {k // S k ∧ k ≠ v.val} → {k : {k // S k} // k ≠ v} := fun k =>
    ⟨keep (fun _ h => h.1) k, fun q => k.property.2 (congrArg Subtype.val q)⟩
  have sub : ∀ k, S k ∧ k ≠ v.val → S k := fun _ h => h.1
  have inj : ∀ i j, f i = f j → i = j := fun i j q => keep_inj sub i j (Subtype.mk.inj q)
  have onto : ∀ k, ∃ i, f i = k := fun ⟨k, h⟩ =>
    ⟨⟨k.val, k.property, fun q => h (Subtype.ext q)⟩, rfl⟩
  have ref : Refines f (without N v) (leaveOut N v) :=
    Refines.cancel (fun _ _ => Subtype.ext) (N.refines_project fun _ _ => Subtype.ext)
      (N.refines_project (keep_inj sub))
  exact reads_without N u v ((reads_along inj onto ref).mpr h)

/-- A variable without inputs still has none after a removal. -/
theorem Input.leaveOut {N : Model U {k // S k} W} {u : U} {v : {k // S k}}
    {k : {k // S k ∧ k ≠ v.val}} (h : Input N u (keep (fun _ h => h.1) k)) :
    Input (Structural.leaveOut N v) u k :=
  fun _ r => (reads_leaveOut N u v r).elim (h _) (fun r => h _ r.1)

/-- A variable that nothing reads is still not read after a removal. -/
theorem Unread.leaveOut {N : Model U {k // S k} W} {u : U} {v : {k // S k}}
    {k : {k // S k ∧ k ≠ v.val}} (h : Unread N u (keep (fun _ h => h.1) k)) :
    Unread (Structural.leaveOut N v) u k :=
  fun _ r => (reads_leaveOut N u v r).elim (h _) (fun r => h _ r.2)

end

/-- **Many removals.** Let a rule ignore variables without inputs. If `p` holds, let it also
ignore variables that nothing reads. Then it ignores any finite number of variables of these
kinds together. The list `l` contains the names of the variables that are left out. -/
theorem NamedRule.ignores_many {Δ : NamedRule U κ β} {p : Prop}
    (ig₁ : Δ.Ignores (fun N u v => Input N u v))
    (ig₂ : p → Δ.Ignores (fun N u v => Unread N u v)) (l : List κ) {S S' : κ → Prop}
    (sub : ∀ k, S k → S' k) {W : {k // S' k} → Type} (N : Model U {k // S' k} W) (u : U)
    (cover : ∀ k, S' k → ¬ S k → k ∈ l)
    (kind : ∀ k : {k // S' k}, ¬ S k.val → Input N u k ∨ (p ∧ Unread N u k))
    (C : {k // S k} → Prop) (y : {k // S k}) (hy : ¬ C y) :
    Δ S' W N u (fun k => ∃ i, C i ∧ keep sub i = k) (keep sub y) =
      Δ S _ (N.project (keep sub)) u C y := by
  induction l generalizing S' with
  | nil =>
    -- nothing is left out
    have same : S = S' := funext fun k => propext ⟨sub k, fun h =>
      Classical.byContradiction fun n => List.not_mem_nil (cover k h n)⟩
    subst same
    have image : (fun k => ∃ i, C i ∧ keep sub i = k) = C := by
      funext k
      exact propext ⟨fun ⟨i, h, q⟩ => q ▸ h, fun h => ⟨k, h, rfl⟩⟩
    rw [image]
    have eq : N.project (keep sub) = N :=
      Model.eq_of_solve (fun _ => rfl) (fun u d i =>
        Refines.same_solve (W := W) (e := keep sub) (keep_inj sub)
          (N.refines_project (keep_inj sub)) (refines_self N) u d i)
    exact congrArg (fun M => Δ S W M u C y) eq.symm
  | cons v l ih =>
    by_cases new : ∃ h : S' v, ¬ S v
    · -- leave out `v` first
      obtain ⟨hv, new⟩ := new
      let v' : {k // S' k} := ⟨v, hv⟩
      have sub₁ : ∀ k, S k → S' k ∧ k ≠ v'.val := fun k h =>
        ⟨sub k h, fun q => new ((show k = v from q) ▸ h)⟩
      have one : Δ S' W N u (fun k => ∃ i, (∃ j, C j ∧ keep sub₁ j = i) ∧
          keep (fun _ h => h.1) i = k) (keep (fun _ h => h.1) (keep sub₁ y)) =
          Δ _ _ (leaveOut N v') u (fun i => ∃ j, C j ∧ keep sub₁ j = i) (keep sub₁ y) := by
        have out : ¬ ∃ j, C j ∧ keep sub₁ j = keep sub₁ y := fun ⟨j, h, q⟩ =>
          hy (keep_inj sub₁ _ _ q ▸ h)
        rcases kind v' new with h | ⟨hp, h⟩
        · exact ig₁ S' W N u v' h _ _ out
        · exact ig₂ hp S' W N u v' h _ _ out
      rw [image_image] at one
      have two := ih sub₁ (leaveOut N v')
        (fun k h n => (List.mem_cons.mp (cover k h.1 n)).resolve_left h.2)
        (fun k n => (kind (keep (fun _ h => h.1) k) n).imp Input.leaveOut
          (fun h => ⟨h.1, h.2.leaveOut⟩))
      rw [Model.project_project N (keep_inj _) (keep_inj sub₁)] at two
      exact one.trans two
    · -- `v` stays, so the rest of the list is enough
      refine ih sub N (fun k h n => (List.mem_cons.mp (cover k h n)).resolve_left ?_) kind
      rintro rfl
      exact new ⟨h, n⟩

end

end WhichStep.Structural
