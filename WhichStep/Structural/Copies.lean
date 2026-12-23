module

public import WhichStep.Structural.DeclaredCauses
public import WhichStep.Structural.Ness

/-! # One copy of every variable settles the matter

The model `relayed M` adds one variable for each variable `x` of `M`, directly after `x`,
which copies `x`. A variable `y` of `M` takes a fixed nonactual value as soon as the copy of
some variable before `y` differs from that variable. Otherwise `y` keeps its old equation.

If every variable has at least two values, this model settles the verdicts about the old
variables. They are the same in `relayed M` and in every refinement of it, however many
variables are added (`copies_settle`):

* If `x` is before `y`, then `x` is a cause of `y` on its own, in all three Halpern-Pearl
  versions. It is also a NESS cause, as long as every variable has a finite set that suffices
  for it. This condition cannot be dropped, by `ness_needs_finite`.
* If `x` is after `y`, then `x` belongs to no cause of `y` and is no NESS cause of `y`.
* For every set of declared variables, the declared causes of `y` are the declared variables
  that are causes of `y` on their own in the modified version, after all undeclared variables
  of `M` are substituted out.

So the first two verdicts depend only on the order of the variables. The model `M` may have
infinitely many variables.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-! ## Settled verdicts -/

section

variable {U ι κ : Type} {W : κ → Type}

/-- The verdicts about the variables of `M` are **settled** in the refinement `N`. They
depend only on the order of the variables and, for declared causes, on how the declared
variables respond to interventions. Nothing is said about two variables of equal rank. -/
structure Settled (e : ι → κ) (N : Model U κ W) (M : Model U ι (fun i => W (e i))) :
    Prop where
  /-- `N` refines `M`. -/
  refines : Refines e N M
  /-- Every variable before `y` is a cause of `y` on its own, in all three versions. -/
  cause : ∀ (v : Version) (u : U) {x y : ι}, M.rank x < M.rank y →
    v.Cause N u (fun k => k = e x) (e y)
  /-- Every variable before `y` is a NESS cause of `y`, if every variable has a finite set
  that suffices for it. -/
  ness : ∀ {u : U}, FiniteReasons N u → ∀ {x y : ι}, M.rank x < M.rank y →
    Ness N u (e x) (e y)
  /-- No variable after `y` belongs to a cause of `y`, and none is a NESS cause of `y`. -/
  later : ∀ (u : U) {x y : ι}, M.rank y < M.rank x →
    (∀ v : Version, ¬ v.Blames N u (e x) (e y)) ∧ ¬ Ness N u (e x) (e y)
  /-- Let `P` be the set of declared variables. A declared variable `x` is a declared cause of
  `y` exactly if it is a cause of `y` on its own in the projection of `M` to `P`, in the
  modified version. -/
  declared : ∀ (u : U) (P : ι → Prop) (x y : {i // P i}),
    DeclaredCause N u (fun k => ∃ i, P i ∧ e i = k) (e x.val) (e y.val) ↔
      HPCause (M.project (Subtype.val : {i // P i} → ι)) u
        (Keeps (M.project (Subtype.val : {i // P i} → ι)) u y) (fun k => k = x)

/-- A variable that comes after `y` is a bystander for `y`. -/
theorem bystander_of_later {N : Model U κ W} {u : U} {x y : κ} (l : N.rank y < N.rank x) :
    Bystander N u x y := by
  intro d d' same
  refine N.hold u d' d (fun k => N.rank k ≤ N.rank y)
    (fun _ _ h l => Nat.le_trans (Nat.le_of_lt l) h) (fun k hk => .inl (same k ?_)) y
    (Nat.le_refl _)
  rintro rfl
  exact Nat.not_le_of_lt l hk

/-- **Two properties of a refinement `R` of `M` settle the verdicts in all refinements of
`R`.** In `R`, every variable of `M` passes alone for every later one. And no variable is a
declared cause in `R`, unless `y` changes in `M` when `x` is changed while other declared
variables are held at their actual values. -/
theorem settled_of {κ₁ : Type} {f : κ₁ → κ} {e : ι → κ₁}
    (injₑ : ∀ i j, e i = e j → i = j) (inj : ∀ i j, f i = f j → i = j)
    (N : Model U κ W) (R : Model U κ₁ (fun k => W (f k))) (M : Model U ι (fun i => W (f (e i))))
    (ref : Refines f N R) (refM : Refines (W := fun k => W (f k)) e R M)
    (alone : ∀ u x y, M.rank x < M.rank y → Passes R u (Keeps R u (e y)) (fun k => k = e x))
    (only : ∀ u (P : ι → Prop) x y,
      DeclaredCause R u (fun k => ∃ i, P i ∧ e i = k) (e x) (e y) → ChangesHeld M u P x y) :
    Settled (fun i => f (e i)) N M := by
  have both : ∀ i j, f (e i) = f (e j) → i = j := fun i j q => injₑ i j (inj _ _ q)
  have refines := Refines.trans inj ref refM
  have ne : ∀ {x y : ι}, M.rank x < M.rank y → e x ≠ e y :=
    fun l q => Nat.lt_irrefl _ (injₑ _ _ q ▸ l)
  have cause : ∀ (v : Version) (u : U) {x y : ι}, M.rank x < M.rank y →
      v.Cause N u (fun k => k = f (e x)) (f (e y)) := fun v u x y l =>
    passing_variable_persists inj N R ref u (ne l) (alone u x y l) v
  refine ⟨refines, cause, fun fin x y l =>
    passing_variable_stays_ness inj N R ref fin (ne l) (alone _ x y l), fun u x y l => ?_,
    fun u P x y => ?_⟩
  · -- `y` is a cause of `x`, so `y` is before `x` in `N` as well
    obtain ⟨h, p, _⟩ := cause .modified u l
    obtain ⟨_, rfl, l, _⟩ := Version.member p h
    exact ⟨fun v => Version.spares (bystander_of_later l), fun h => Nat.lt_asymm l h.before⟩
  · rw [← changesHeld_iff_cause, ← changesHeld_iff_projection]
    constructor
    · intro h
      refine only u P x y (declared_of_refinement inj N R ref u _ _ _ ?_)
      have set : (fun k => ∃ j, (∃ i, P i ∧ e i = j) ∧ f j = k) =
          fun k => ∃ i, P i ∧ f (e i) = k := by
        funext k
        exact propext ⟨fun ⟨_, ⟨i, h, q⟩, r⟩ => ⟨i, h, q ▸ r⟩, fun ⟨i, h, r⟩ => ⟨_, ⟨i, h, rfl⟩, r⟩⟩
      rw [set]
      exact h
    · exact fun h => (h.persists both N M refines).declared

end

/-! ## The model with copies -/

section

variable {U ι : Type} {V : ι → Type}

/-- In the model with copies, all variables except `x` together do not suffice for any later
variable `y`: if `x` changes and its copy does not, then `y` takes a nonactual value. -/
theorem copies_not_suffice (M : Model U ι V) (u : U) {x y : ι} (l : M.rank x < M.rank y)
    (hx : ∃ a, a ≠ M.actual u x) (hy : ∃ b, b ≠ M.actual u y) :
    ¬ Suffices (relayed M) u (fun k => k ≠ .inl x) (.inl y) := by
  intro suf
  have act := (relayed_refines M).actual u
  let s : (k : ι ⊕ ι) → Sum.elim V V k := fun k =>
    if k = .inl x then other ((relayed M).actual u k) else (relayed M).actual u k
  have sx : s (.inl x) = other (M.actual u x) := (ite_eq_left rfl).trans (congrArg other (act x))
  have copy : s (.inr x) = M.actual u x :=
    ((ite_eq_right (fun q => by cases q)).trans (actual_eqn (relayed M) u (.inr x))).trans (act x)
  have differs : ∃ (j : ι) (_ : M.rank j < M.rank y), (s (.inr j) : V j) ≠ s (.inl j) :=
    ⟨x, l, fun q => other_ne hx (sx.symm.trans (q.symm.trans copy))⟩
  obtain ⟨b, hb⟩ := hy
  exact another_ne hb ((ite_eq_left differs).symm.trans
    ((suf s fun k hk => ite_eq_right hk).trans (act y)))

/-- **One copy of every variable settles the matter.** Let every variable of `M` have at
least two values. Then the verdicts about the variables of `M` are settled in the model with
copies, and in every refinement of this model. -/
theorem copies_settle (M : Model U ι V) (two : ∀ i (a : V i), ∃ b, b ≠ a) :
    Settled (W := Sum.elim V V) (Sum.inl (α := ι)) (relayed M) M ∧
      ∀ (ν : Type) (V' : ν → Type)
        (N : Model U ((ι ⊕ ι) ⊕ ν) (Sum.elim (Sum.elim V V) V')),
        Refines (Sum.inl (α := ι ⊕ ι)) N (relayed M) →
          Settled (W := Sum.elim (Sum.elim V V) V') (fun i => Sum.inl (Sum.inl i)) N M := by
  have alone : ∀ u x y, M.rank x < M.rank y →
      Passes (relayed M) u (Keeps (relayed M) u (.inl y)) (fun k => k = .inl x) :=
    fun u x y l => passes_of_not_suffices (copies_not_suffice M u l (two x _) (two y _))
  have only := fun u P x y => (relayed_declared M u P x y).mp
  exact ⟨settled_of (W := Sum.elim V V) (f := id) (e := Sum.inl (α := ι)) inl_inj
      (fun _ _ q => q) (relayed M) (relayed M) M (refines_self _) (relayed_refines M) alone only,
    fun ν V' N ref => settled_of (W := Sum.elim (Sum.elim V V) V') (f := Sum.inl (α := ι ⊕ ι))
      (e := Sum.inl (α := ι)) inl_inj inl_inj N (relayed M) M ref (relayed_refines M) alone only⟩

end

end WhichStep.Structural
