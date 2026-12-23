module

public import WhichStep.Structural.Detours
public import WhichStep.Structural.Older
public import WhichStep.Structural.Quantify

/-! # The NESS test, and how far added variables can move its verdicts

Wright's NESS test asks whether an event was a necessary element of a set of conditions that
was sufficient for the outcome. This file states the test for structural models as Beckers
does (*The counterfactual NESS definition of causation*, 2021, Definitions 5 and 6). A set of
variables before `v` suffices for `v` if the actual values of its members force the actual
value of `v`. A direct NESS cause of `v` belongs to a set that suffices for `v` and stops
doing so without it. NESS causes are linked by chains of direct ones.

* If `x` alone passes for `y` in the modified Halpern-Pearl version, then `x` is a NESS cause
  of `y` (`ness_of_passes_alone`). More generally, every group that passes contains a NESS
  cause (`ness_of_passes`).
* For every context `u` and every outcome `y` choose a set `C u y` of variables before `y`.
  Some refinement has exactly these sets as its NESS verdicts about old variables if and only
  if they obey two rules: every group that passes for `y` has a member in `C u y`, and causes
  of causes are causes (`ness_range`). In this refinement the three Halpern-Pearl versions
  give the same verdicts as the NESS test (`ness_realized`). So what the NESS test says in
  one model, all four tests say in a finer model (`ness_versions_agree`).
* Some refinement clears a group `X` of `y` if and only if `X` is not *stuck* with `y`. This
  is defined by induction from the groups that pass (`ness_clearable`). A boulder falls, a
  hiker ducks because of it, and she survives. Under the NESS test, no added detail clears
  the boulder of the survival (`boulder_never_cleared`).

The results that find NESS causes need one condition: every variable has a finite set that
suffices for it. This holds if only finitely many variables come before it, or if its equation
depends on only finitely many of them. Without this condition, every model has a refinement
in which no old variable has any NESS cause (`ness_needs_finite`).
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-! ## The definition -/

section

variable {U κ : Type} {W : κ → Type}

/-- The set `S` **suffices** for `v` if every assignment that gives the members of `S` their
actual values makes the equation of `v` return the actual value of `v`. The equation reads
only the variables before `v`, which are those of smaller rank. So other members of `S` make
no difference. -/
def Suffices (N : Model U κ W) (u : U) (S : κ → Prop) (v : κ) : Prop :=
  ∀ s : (k : κ) → W k, (∀ k, S k → s k = N.actual u k) →
    N.eqn u v (fun j _ => s j) = N.actual u v

/-- `x` is a **direct NESS cause** of `v` if it belongs to a set that suffices for `v` and
stops doing so without `x`. -/
def DirectNess (N : Model U κ W) (u : U) (x v : κ) : Prop :=
  ∃ S : κ → Prop, S x ∧ Suffices N u S v ∧ ¬ Suffices N u (fun k => S k ∧ k ≠ x) v

/-- `x` is a **NESS cause** of `v` if a chain of direct NESS causes leads from `x` to `v`. -/
def Ness (N : Model U κ W) (u : U) : κ → κ → Prop := Relation.TransGen (DirectNess N u)

variable {N : Model U κ W} {u : U} {S S' : κ → Prop} {v x y z : κ}

/-- If `S` suffices for `v`, then so does every set that contains the members of `S` before
`v`. -/
theorem Suffices.mono (h : Suffices N u S v)
    (sub : ∀ k, S k → N.rank k < N.rank v → S' k) : Suffices N u S' v := by
  intro s hs
  let t : (k : κ) → W k := fun k => if N.rank k < N.rank v then s k else N.actual u k
  have e : N.eqn u v (fun j _ => s j) = N.eqn u v (fun j _ => t j) := by
    congr 1; funext j hj
    exact (ite_eq_left hj).symm
  rw [e]
  refine h t (fun k hk => ?_)
  by_cases l : N.rank k < N.rank v
  · exact (ite_eq_left l).trans (hs k (sub k hk l))
  · exact ite_eq_right l

/-- All variables together suffice for `v`. -/
theorem suffices_all (N : Model U κ W) (u : U) (v : κ) : Suffices N u (fun _ => True) v := by
  intro s hs
  rw [actual_eqn]
  congr 1; funext j _
  exact hs j trivial

/-- A direct NESS cause of `v` is before `v`. -/
theorem DirectNess.before (h : DirectNess N u x v) : N.rank x < N.rank v := by
  obtain ⟨S, _, suf, need⟩ := h
  refine Classical.byContradiction fun n => need (suf.mono fun k hk l => ⟨hk, fun q => ?_⟩)
  exact n (q ▸ l)

/-- A direct NESS cause and its effect can both take a value that is not their actual one. -/
theorem DirectNess.two (h : DirectNess N u x v) :
    (∃ a, a ≠ N.actual u x) ∧ ∃ b, b ≠ N.actual u v := by
  obtain ⟨S, _, suf, need⟩ := h
  refine Classical.byContradiction fun n => need fun s hs => ?_
  refine Classical.byContradiction fun ne => n ⟨⟨s x, fun q => ne (suf s fun k hk => ?_)⟩, _, ne⟩
  by_cases r : k = x
  · rw [r]; exact q
  · exact hs k ⟨hk, r⟩

/-- A direct NESS cause is a NESS cause. -/
theorem DirectNess.ness (h : DirectNess N u x v) : Ness N u x v := .single h

/-- **Causes of causes are causes.** -/
theorem Ness.trans (h : Ness N u x z) (h' : Ness N u z y) : Ness N u x y :=
  Relation.TransGen.trans h h'

/-- A NESS cause of `y` is before `y`. -/
theorem Ness.before (h : Ness N u x y) : N.rank x < N.rank y := by
  replace h : Relation.TransGen (DirectNess N u) x y := h
  induction h with
  | single h => exact h.before
  | tail _ h ih => exact Nat.lt_trans ih h.before

/-- A NESS cause and its effect can both take a value that is not their actual one. -/
theorem Ness.two (h : Ness N u x y) :
    (∃ a, a ≠ N.actual u x) ∧ ∃ b, b ≠ N.actual u y := by
  replace h : Relation.TransGen (DirectNess N u) x y := h
  induction h with
  | single h => exact h.two
  | tail _ h ih => exact ⟨ih.1, h.two.2⟩

/-! ## A variable that passes alone is a NESS cause -/

/-- Every variable has a finite set that suffices for it in the context `u`. -/
def FiniteReasons (N : Model U κ W) (u : U) : Prop :=
  ∀ v, ∃ l : List κ, Suffices N u (fun k => k ∈ l) v

/-- This holds if only finitely many variables come before each variable. -/
theorem finiteReasons_of_before (fin : FiniteBefore N) (u : U) : FiniteReasons N u := by
  intro v
  obtain ⟨l, hl⟩ := fin v
  exact ⟨l, (suffices_all N u v).mono fun k _ lt => hl k lt⟩

/-- **The direct NESS causes of `v` together suffice for `v`**, if some finite set does. -/
theorem direct_suffices {l : List κ} (h : Suffices N u (fun k => k ∈ l) v) :
    Suffices N u (fun k => DirectNess N u k v) v := by
  -- go through a list of variables and remove those that are not needed
  have shrink : ∀ t : List κ, ∃ S : κ → Prop, (∀ k, S k → k ∈ l) ∧ Suffices N u S v ∧
      ∀ k, k ∈ t → S k → ¬ Suffices N u (fun j => S j ∧ j ≠ k) v := by
    intro t
    induction t with
    | nil => exact ⟨_, fun _ hk => hk, h, fun k hk => absurd hk List.not_mem_nil⟩
    | cons a t ih =>
      obtain ⟨S, sub, suf, need⟩ := ih
      by_cases q : Suffices N u (fun j => S j ∧ j ≠ a) v
      · refine ⟨_, fun k hk => sub k hk.1, q, fun k hk hS r => ?_⟩
        exact need k ((List.mem_cons.mp hk).resolve_left hS.2) hS.1
          (r.mono fun j h _ => ⟨h.1.1, h.2⟩)
      · refine ⟨S, sub, suf, fun k hk hS => ?_⟩
        rcases List.mem_cons.mp hk with rfl | hk
        · exact q
        · exact need k hk hS
  obtain ⟨S, sub, suf, need⟩ := shrink l
  exact suf.mono fun k hk _ => ⟨S, hk, suf, need k (sub k hk) hk⟩

/-- Let the set `K` suffice for each of its members, and let no member of `K` be set to a
value that is not its actual one. Then all members of `K` keep their actual values, whatever
is done to the other variables. -/
theorem keeps_of_suffices {K : κ → Prop} (closed : ∀ v, K v → Suffices N u K v) {d : Act W}
    (held : ∀ k, K k → d k = none ∨ d k = some (N.actual u k)) :
    ∀ k, K k → N.solve u d k = N.actual u k := by
  have key : ∀ r k, N.rank k = r → K k → N.solve u d k = N.actual u k := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro k hr hk
      rcases held k hk with h | h
      · rw [N.solve_free h]
        exact (closed k hk).mono (S' := fun j => K j ∧ N.rank j < N.rank k)
          (fun j hj l => ⟨hj, l⟩) _ (fun j hj => ih _ (hr ▸ hj.2) j rfl hj.1)
      · exact N.solve_set h
  exact fun k => key _ k rfl

/-- **Every group that passes contains a NESS cause.** The group does not contain `y` and
passes for `y` in the modified version. Every variable must have a finite set that suffices
for it. -/
theorem ness_of_passes (fin : FiniteReasons N u) {G : κ → Prop} (hy : ¬ G y)
    (p : Passes N u (Keeps N u y) G) : ∃ x, G x ∧ Ness N u x y := by
  obtain ⟨d, b, h⟩ := p
  refine Classical.byContradiction fun none_ => h ?_
  refine keeps_of_suffices (K := fun k => k = y ∨ Ness N u k y) (fun v hv => ?_) ?_ y (.inl rfl)
  · obtain ⟨l, hl⟩ := fin v
    refine (direct_suffices hl).mono fun k hk _ => .inr ?_
    rcases hv with rfl | c
    · exact hk.ness
    · exact hk.ness.trans c
  · rintro k (rfl | c)
    · exact (b _).resolve_left hy
    · exact (b k).resolve_left (fun g => none_ ⟨k, g, c⟩)

/-- **A variable that passes alone is a NESS cause.** If `x` alone passes for `y` in the
modified version, then `x` is a NESS cause of `y`. Every variable must have a finite set that
suffices for it. -/
theorem ness_of_passes_alone (fin : FiniteReasons N u) (xy : x ≠ y)
    (p : Passes N u (Keeps N u y) (fun k => k = x)) : Ness N u x y := by
  obtain ⟨_, rfl, h⟩ := ness_of_passes fin (fun q => xy q.symm) p
  exact h

/-- If `y` can change although all variables except `x` are actual, then `x` passes alone. -/
theorem passes_of_not_suffices (h : ¬ Suffices N u (fun k => k ≠ x) y) :
    Passes N u (Keeps N u y) (fun k => k = x) := by
  obtain ⟨s, h⟩ := Classical.not_forall.mp h
  obtain ⟨hs, ne⟩ := Classical.not_imp.mp h
  refine ⟨fun k => if k = y then none else some (s k), fun k => ?_, fun q => ne ?_⟩
  · by_cases kx : k = x
    · exact .inl kx
    · by_cases ky : k = y
      · exact .inr (.inl (ite_eq_left ky))
      · exact .inr (.inr ((ite_eq_right ky).trans (congrArg some (hs k kx))))
  · exact (N.eqn_eq_solve u y s).trans q

end

/-- If `x` alone passes for `y` in `M` in the modified version, then `x` is a NESS cause of
`y` in every refinement in which every variable has a finite set that suffices for it. -/
theorem passing_variable_stays_ness {U ι κ : Type} {W : κ → Type} {e : ι → κ}
    (inj : ∀ i j, e i = e j → i = j) (N : Model U κ W) (M : Model U ι (fun i => W (e i)))
    (ref : Refines e N M) {u : U} (fin : FiniteReasons N u) {x y : ι} (xy : x ≠ y)
    (p : Passes M u (Keeps M u y) (fun k => k = x)) : Ness N u (e x) (e y) := by
  have q := passes_persists inj N M ref u y _ p
  rw [image_single] at q
  exact ness_of_passes_alone fin (fun q => xy (inj _ _ q)) q

/-! ## Two rules that all NESS verdicts obey -/

section

variable {U ι : Type} {V : ι → Type}

/-- Two rules for sets `C u y` that are to be the NESS causes of `y` among the variables of
`M`, in the context `u`. -/
structure NessRules (M : Model U ι V) (C : U → ι → ι → Prop) : Prop where
  /-- Rule (P). Every group of variables before `y` that passes for `y` in `M` in the
  modified version has a member in `C u y`. -/
  meets : ∀ u y (G : ι → Prop), (∀ i, G i → M.rank i < M.rank y) →
    Passes M u (Keeps M u y) G → ∃ i, G i ∧ C u y i
  /-- Rule (T). Causes of causes are causes: if `z` is in `C u y`, then all of `C u z` is in
  `C u y`. -/
  chain : ∀ u y z, C u y z → ∀ i, C u z i → C u y i

/-- **The rules are necessary.** Let `N` be a refinement of `M` in which every variable has a
finite set that suffices for it. Let `C u y` consist of the NESS causes of `y` in `N` that
are variables of `M` before `y`. Then these sets obey the two rules. -/
theorem ness_rules {κ : Type} {W : κ → Type} {e : ι → κ} (inj : ∀ i j, e i = e j → i = j)
    (N : Model U κ W) (M : Model U ι (fun i => W (e i))) (ref : Refines e N M)
    (fin : ∀ u, FiniteReasons N u) {C : U → ι → ι → Prop}
    (before : ∀ u y i, C u y i → M.rank i < M.rank y)
    (causes : ∀ u y i, M.rank i < M.rank y → (Ness N u (e i) (e y) ↔ C u y i)) :
    NessRules M C where
  meets u y G low p := by
    obtain ⟨_, ⟨i, hi, rfl⟩, h⟩ := ness_of_passes (fin u)
      (fun ⟨i, hi, t⟩ => Nat.lt_irrefl _ (low y (inj _ _ t ▸ hi)))
      (passes_persists inj N M ref u y G p)
    exact ⟨i, hi, (causes u y i (low i hi)).mp h⟩
  chain u y z hz i hi := by
    have lz := before u y z hz
    have li := before u z i hi
    exact (causes u y i (Nat.lt_trans li lz)).mp
      (((causes u z i li).mpr hi).trans ((causes u y z lz).mpr hz))

/-! ## The rules are enough: one added variable for each old one -/

/-- The new model has one added variable for each old one, directly before it. If all members
of `C u y` have their actual values, then `y` has its actual value and the added variable has
a fixed nonactual value. Otherwise the added variable has the value that the old equation of
`y` gives, and `y` copies it. -/
noncomputable def nessModel (M : Model U ι V) (C : U → ι → ι → Prop) :
    Model U (ι ⊕ ι) (Sum.elim V V) where
  rank | .inl i => 2 * M.rank i + 1 | .inr i => 2 * M.rank i
  eqn u k p := match k, p with
    | .inl y, p =>
      if ∀ i (_ : M.rank i < M.rank y), C u y i →
          p (.inl i) (show 2 * M.rank i + 1 < 2 * M.rank y + 1 by omega) = M.actual u i
      then M.actual u y
      else p (.inr y) (Nat.lt_succ_self (2 * M.rank y))
    | .inr y, p =>
      if ∀ i (_ : M.rank i < M.rank y), C u y i →
          p (.inl i) (show 2 * M.rank i + 1 < 2 * M.rank y by omega) = M.actual u i
      then other (M.actual u y)
      else M.eqn u y (fun i _ => p (.inl i) (show 2 * M.rank i + 1 < 2 * M.rank y by omega))

section

variable {M : Model U ι V} {C : U → ι → ι → Prop} {u : U} {y : ι}

/-- By rule (P), the new model is a refinement. If only old variables are set, `y` has the
value that its old equation gives. If all members of `C u y` have their actual values, this is
the actual value of `y`, because the other variables before `y` do not pass for `y`. -/
theorem nessModel_refines (rules : NessRules M C) :
    Refines (Sum.inl (α := ι)) (nessModel M C) M := by
  intro u d D hD i
  have : olds (nessModel M C) u D = M.solve u d := by
    apply Model.solve_unique
    intro y
    cases hd : d y with
    | some v => exact Model.solve_set _ ((hD.1 y).trans hd)
    | none =>
      have own := Model.solve_free (nessModel M C) (u := u) ((hD.1 y).trans hd)
      have new := Model.solve_free (nessModel M C) (u := u) (d := D) (i := .inr y)
        (hD.2 _ (fun _ q => by cases q))
      refine Eq.trans own ?_
      by_cases h : ∀ i, M.rank i < M.rank y → C u y i →
          olds (nessModel M C) u D i = M.actual u i
      · have no : ¬ Passes M u (Keeps M u y) (fun i => M.rank i < M.rank y ∧ ¬ C u y i) := by
          intro p
          obtain ⟨i, h, hi⟩ := rules.meets u y _ (fun _ h => h.1) p
          exact h.2 hi
        refine (ite_eq_left h).trans (lawful_keeps M u no fun i l hi => .inl (h i l ?_)).symm
        exact Classical.byContradiction fun n => hi ⟨l, n⟩
      · exact (ite_eq_right h).trans (new.trans (ite_eq_right h))
  exact congrFun this i

/-- The variable that is added before `y` actually has a value that is not the actual value of
`y`, if `y` has one. -/
theorem nessModel_added (rules : NessRules M C) (u : U) (y : ι) :
    (nessModel M C).actual u (.inr y) = other (M.actual u y) :=
  (actual_eqn _ u _).trans (ite_eq_left fun i _ _ => (nessModel_refines rules).actual u i)

/-- The set `C u y` suffices for `y`, and also for the variable that is added before `y`. -/
theorem nessModel_enough (rules : NessRules M C) (u : U) (y : ι) :
    Suffices (nessModel M C) u (old (C u y)) (.inl y) ∧
      Suffices (nessModel M C) u (old (C u y)) (.inr y) := by
  have act := (nessModel_refines rules).actual u
  exact ⟨fun s hs => (ite_eq_left fun i _ hi => (hs _ ⟨i, hi, rfl⟩).trans (act i)).trans
      (act y).symm,
    fun s hs => (ite_eq_left fun i _ hi => (hs _ ⟨i, hi, rfl⟩).trans (act i)).trans
      (nessModel_added rules u y).symm⟩

/-- **Every set that suffices for `y` contains `C u y`.** If a member of `C u y` has a
nonactual value and all other variables have their actual values, then `y` copies the
nonactual value of the added variable. -/
theorem nessModel_needed (rules : NessRules M C)
    (before : ∀ u y i, C u y i → M.rank i < M.rank y)
    (two : ∀ u y i, C u y i → (∃ a, a ≠ M.actual u i) ∧ ∃ b, b ≠ M.actual u y)
    {S : ι ⊕ ι → Prop} (suf : Suffices (nessModel M C) u S (.inl y)) {i : ι} (hi : C u y i) :
    S (.inl i) := by
  refine Classical.byContradiction fun out => ?_
  have act := (nessModel_refines rules).actual u
  let s : (k : ι ⊕ ι) → Sum.elim V V k := fun k =>
    if k = .inl i then other ((nessModel M C).actual u k) else (nessModel M C).actual u k
  have si : s (.inl i) = other (M.actual u i) := (ite_eq_left rfl).trans (congrArg other (act i))
  have sy : s (.inr y) = other (M.actual u y) :=
    (ite_eq_right (fun q => by cases q)).trans (nessModel_added rules u y)
  have val := suf s (fun k hk => ite_eq_right (fun q : k = .inl i => out (q ▸ hk)))
  have differs : ¬ ∀ j, M.rank j < M.rank y → C u y j → s (.inl j) = M.actual u j :=
    fun h => other_ne (two u y i hi).1 (si.symm.trans (h i (before u y i hi) hi))
  exact other_ne (two u y i hi).2
    (sy.symm.trans ((ite_eq_right differs).symm.trans (val.trans (act y))))

/-- **In the new model, the NESS causes of `y` are the members of `C u y`.** They are the
direct ones, because a set suffices for `y` exactly if it contains `C u y`. By rule (T),
chains add nothing. -/
theorem nessModel_ness (rules : NessRules M C)
    (before : ∀ u y i, C u y i → M.rank i < M.rank y)
    (two : ∀ u y i, C u y i → (∃ a, a ≠ M.actual u i) ∧ ∃ b, b ≠ M.actual u y)
    (u : U) (y : ι) (k : ι ⊕ ι) :
    Ness (nessModel M C) u k (.inl y) ↔ old (C u y) k := by
  have direct : ∀ y k, DirectNess (nessModel M C) u k (.inl y) ↔ old (C u y) k := by
    intro y k
    constructor
    · rintro ⟨S, _, suf, need⟩
      refine Classical.byContradiction fun n => need ((nessModel_enough rules u y).1.mono ?_)
      rintro _ ⟨i, hi, rfl⟩ _
      exact ⟨nessModel_needed rules before two suf hi, fun q => n ⟨i, hi, q⟩⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, ⟨i, hi, rfl⟩, (nessModel_enough rules u y).1,
        fun q => (nessModel_needed rules before two q hi).2 rfl⟩
  constructor
  · intro h
    have key : ∀ t, Relation.TransGen (DirectNess (nessModel M C) u) k t →
        ∀ y, t = .inl y → old (C u y) k := by
      intro t h
      induction h with
      | single h => rintro y rfl; exact (direct y k).mp h
      | tail _ h ih =>
        rintro y rfl
        obtain ⟨z, hz, rfl⟩ := (direct y _).mp h
        obtain ⟨i, hi, q⟩ := ih z rfl
        exact ⟨i, rules.chain u y z hz i hi, q⟩
    exact key _ h y rfl
  · exact fun h => ((direct y k).mpr h).ness

/-- Each member of `C u y` passes alone for `y` in the new model. -/
theorem nessModel_alone (rules : NessRules M C)
    (before : ∀ u y i, C u y i → M.rank i < M.rank y)
    (two : ∀ u y i, C u y i → (∃ a, a ≠ M.actual u i) ∧ ∃ b, b ≠ M.actual u y)
    {i : ι} (hi : C u y i) :
    Passes (nessModel M C) u (Keeps (nessModel M C) u (.inl y)) (fun k => k = .inl i) :=
  passes_of_not_suffices fun q => nessModel_needed rules before two q hi rfl

/-- **Every group that passes for `y` in the new model has a member in `C u y`**, in each of
the three Halpern-Pearl versions. Suppose that a group without such a member passes, and look
at its contingency. If it sets no member of `C u y` to a nonactual value, then these members
keep their actual values, and so does `y`. If it does, then `y` copies the added variable. By
condition (ii), with all further variables at their actual values, the added variable has the
actual value of `y`. This is not its own actual value, so the contingency sets it. Then `y`
has its actual value in condition (i), too. -/
theorem nessModel_passes (rules : NessRules M C)
    (before : ∀ u y i, C u y i → M.rank i < M.rank y)
    (two : ∀ u y i, C u y i → (∃ a, a ≠ M.actual u i) ∧ ∃ b, b ≠ M.actual u y)
    {v : Version} {G : ι ⊕ ι → Prop} (hy : ¬ G (.inl y))
    (p : v.Passes (nessModel M C) u G (.inl y)) : ∃ i, C u y i ∧ G (.inl i) := by
  obtain ⟨w, c⟩ := Version.to_original p
  obtain ⟨a, change⟩ := c.changes
  refine Classical.byContradiction fun out => change ?_
  have act := (nessModel_refines rules).actual u
  have out : ∀ i, C u y i → ¬ G (.inl i) := fun i hi g => out ⟨i, hi, g⟩
  have wy : w (.inl y) = none := c.others _ (.inr rfl)
  by_cases h : ∀ i, C u y i →
      w (.inl i) = none ∨ w (.inl i) = some ((nessModel M C).actual u (.inl i))
  · refine keeps_of_suffices (K := fun k => k = .inl y ∨ old (C u y) k) ?_ ?_ _ (.inl rfl)
    · rintro k (rfl | ⟨i, hi, rfl⟩)
      · exact (nessModel_enough rules u y).1.mono fun k hk _ => .inr hk
      · refine (nessModel_enough rules u i).1.mono fun k ⟨j, hj, q⟩ _ => .inr ⟨j, ?_, q⟩
        exact rules.chain u y i hi j hj
    · rintro k (rfl | ⟨i, hi, rfl⟩)
      · exact .inl ((ite_eq_right hy).trans wy)
      · exact (h i hi).imp (ite_eq_right (out i hi)).trans (ite_eq_right (out i hi)).trans
  · obtain ⟨i, h⟩ := Classical.not_forall.mp h
    obtain ⟨hi, h⟩ := Classical.not_imp.mp h
    cases wi : w (.inl i) with
    | none => exact absurd (.inl wi) h
    | some b =>
      have ne : b ≠ M.actual u i := fun q =>
        h (.inr (wi.trans (congrArg some (q.trans (act i).symm))))
      -- as long as `i` has the value `b`, the outcome copies the added variable
      have copies : ∀ D : Act (Sum.elim V V), D (.inl y) = none →
          (nessModel M C).solve u D (.inl i) = b →
          (nessModel M C).solve u D (.inl y) = (nessModel M C).solve u D (.inr y) :=
        fun D free q => (Model.solve_free _ free).trans
          (ite_eq_right fun t => ne (q.symm.trans (t i (before u y i hi) hi)))
      have kept := c.kept wi
      have two := (two u y i hi).2
      let Z : ι ⊕ ι → Prop := fun k => k ≠ .inl y
      have safe : (nessModel M C).solve u (reset (nessModel M C) u G w (fun _ => True) Z)
          (.inr y) = M.actual u y :=
        (copies _ (reset_free hy wy (fun t => t rfl)) ((kept a).2 Z)).symm.trans
          ((c.safe Z).trans (act y))
      cases wh : w (.inr y) with
      | none =>
        have : (nessModel M C).solve u (reset (nessModel M C) u G w (fun _ => True) Z)
            (.inr y) = other (M.actual u y) := by
          refine (Model.solve_set _ ?_).trans (nessModel_added rules u y)
          by_cases g : G (.inr y)
          · exact reset_group g
          · exact reset_back g wh (fun q => by cases q)
        exact absurd (this.symm.trans safe) (other_ne two)
      | some b' =>
        have q := c.kept wh
        exact (copies _ ((ite_eq_right hy).trans wy) (kept a).1).trans
          ((q a).1.trans (((q a).2 Z).symm.trans (safe.trans (act y).symm)))

end

/-- **The rules are enough.** For every context `u` and every variable `y` let `C u y` be a
set of variables before `y`, and let these sets obey the two rules. A member of `C u y` and
`y` itself must each have a value that is not their actual one. Then one refinement, with one
added variable for each old one, has the following properties in all contexts and for all old
variables `y` at once.

* The NESS causes of `y`, among old and added variables, are exactly the members of `C u y`.
* In each of the three Halpern-Pearl versions, the causes of `y` are exactly the groups that
  consist of one member of `C u y`.

The model may have infinitely many variables. If the sets `C u y` are finite, then every
variable of the refinement has a finite set that suffices for it. -/
theorem ness_realized (M : Model U ι V) (C : U → ι → ι → Prop)
    (before : ∀ u y i, C u y i → M.rank i < M.rank y)
    (two : ∀ u y i, C u y i → (∃ a, a ≠ M.actual u i) ∧ ∃ b, b ≠ M.actual u y)
    (rules : NessRules M C) :
    ∃ N : Model U (ι ⊕ ι) (Sum.elim V V), Refines (Sum.inl (α := ι)) N M ∧
      (∀ u, (∀ y, ∃ l : List ι, ∀ i, C u y i → i ∈ l) → FiniteReasons N u) ∧
      ∀ u y, (∀ k, Ness N u k (.inl y) ↔ old (C u y) k) ∧
        ∀ (v : Version) (G : ι ⊕ ι → Prop),
          v.Cause N u G (.inl y) ↔ ∃ i, C u y i ∧ G = fun k => k = .inl i := by
  refine ⟨nessModel M C, nessModel_refines rules, fun u fin => ?_, fun u y =>
    ⟨nessModel_ness rules before two u y, fun v G => ⟨fun h => ?_, ?_⟩⟩⟩
  · have list : ∀ y, ∃ l : List (ι ⊕ ι), ∀ k, old (C u y) k → k ∈ l := by
      intro y
      obtain ⟨l, hl⟩ := fin y
      exact ⟨l.map .inl, fun k ⟨i, hi, q⟩ => q ▸ List.mem_map_of_mem (hl i hi)⟩
    rintro (y | y)
    · obtain ⟨l, hl⟩ := list y
      exact ⟨l, (nessModel_enough rules u y).1.mono fun k hk _ => hl k hk⟩
    · obtain ⟨l, hl⟩ := list y
      exact ⟨l, (nessModel_enough rules u y).2.mono fun k hk _ => hl k hk⟩
  · obtain ⟨i, hi, g⟩ := nessModel_passes rules before two h.1 h.2.1
    exact ⟨i, hi, h.alone g (v.of_modified (nessModel_alone rules before two hi))⟩
  · rintro ⟨i, hi, rfl⟩
    exact (Version.single fun q => Nat.lt_irrefl _ (Sum.inl.inj q ▸ before u y i hi)).mpr
      (v.of_modified (nessModel_alone rules before two hi))

/-- A member of a group of old variables, seen among old and added variables. -/
theorem old_inl {ν : Type} {A : ι → Prop} {i : ι} : old A (Sum.inl i : ι ⊕ ν) ↔ A i :=
  ⟨fun ⟨_, h, q⟩ => Sum.inl.inj q ▸ h, fun h => ⟨i, h, rfl⟩⟩

/-- **The exact range of the NESS test.** For every context `u` and every variable `y` let
`C u y` be a finite set of variables before `y`. A member of `C u y` and `y` itself must each
have a value that is not their actual one, as every NESS cause and its effect do (`Ness.two`).

The first part is an equivalence. Some refinement with one added variable for each old one
has exactly the members of `C u y` as the old NESS causes of `y`, for all `u` and `y` at once,
if and only if the sets obey the rules (P) and (T).

The second part says that more variables do not help. If the old NESS causes before `y` are
the members of `C u y` in any refinement, with any number of added variables, then the sets
obey the two rules.

Both parts speak about refinements in which every variable has a finite set that suffices for
it. If `M` has finitely many variables, then this includes all refinements with finitely many
added variables, and the sets `C u y` are finite. -/
theorem ness_range (M : Model U ι V) (C : U → ι → ι → Prop)
    (fin : ∀ u y, ∃ l : List ι, ∀ i, C u y i → i ∈ l)
    (before : ∀ u y i, C u y i → M.rank i < M.rank y)
    (two : ∀ u y i, C u y i → (∃ a, a ≠ M.actual u i) ∧ ∃ b, b ≠ M.actual u y) :
    ((∃ N : Model U (ι ⊕ ι) (Sum.elim V V), Refines (Sum.inl (α := ι)) N M ∧
        (∀ u, FiniteReasons N u) ∧ ∀ u y i, Ness N u (.inl i) (.inl y) ↔ C u y i) ↔
      NessRules M C) ∧
    ∀ (ν : Type) (V' : ν → Type) (N : Model U (ι ⊕ ν) (Sum.elim V V')),
      Refines (Sum.inl (α := ι)) N M → (∀ u, FiniteReasons N u) →
      (∀ u y i, M.rank i < M.rank y → (Ness N u (.inl i) (.inl y) ↔ C u y i)) →
        NessRules M C := by
  have only : ∀ (ν : Type) (V' : ν → Type) (N : Model U (ι ⊕ ν) (Sum.elim V V')),
      Refines (Sum.inl (α := ι)) N M → (∀ u, FiniteReasons N u) →
      (∀ u y i, M.rank i < M.rank y → (Ness N u (.inl i) (.inl y) ↔ C u y i)) →
        NessRules M C := fun ν V' N ref reasons causes =>
    ness_rules (W := Sum.elim V V') (e := Sum.inl (α := ι)) inl_inj N M ref reasons before causes
  refine ⟨⟨?_, fun rules => ?_⟩, only⟩
  · rintro ⟨N, ref, reasons, causes⟩
    exact only ι V N ref reasons fun u y i _ => causes u y i
  · obtain ⟨N, ref, reasons, causes⟩ := ness_realized M C before two rules
    exact ⟨N, ref, fun u => reasons u (fin u), fun u y i => ((causes u y).1 _).trans old_inl⟩

/-- **What the NESS test says in one model, all four tests say in a finer model.** Let every
variable of `M` have a finite set that suffices for it, in every context. Then one refinement,
with one added variable for each old one, has the following properties in all contexts and for
all old variables `y` at once. The NESS causes of `y` are the ones in `M`. In each of the
three Halpern-Pearl versions, the causes of `y` are the same variables, each on its own. -/
theorem ness_versions_agree (M : Model U ι V) (fin : ∀ u, FiniteReasons M u) :
    ∃ N : Model U (ι ⊕ ι) (Sum.elim V V), Refines (Sum.inl (α := ι)) N M ∧
      ∀ u y, (∀ k, Ness N u k (.inl y) ↔ old (fun i => Ness M u i y) k) ∧
        ∀ (v : Version) (G : ι ⊕ ι → Prop),
          v.Cause N u G (.inl y) ↔ ∃ i, Ness M u i y ∧ G = fun k => k = .inl i := by
  have rules : NessRules M (fun u y i => Ness M u i y) :=
    ness_rules (e := id) (fun _ _ h => h) M M (refines_self M) fin (fun _ _ _ h => h.before)
      (fun _ _ _ _ => Iff.rfl)
  obtain ⟨N, ref, _, h⟩ := ness_realized M _ (fun _ _ _ h => h.before) (fun _ _ _ h => h.two) rules
  exact ⟨N, ref, h⟩

/-! ## Who can be cleared -/

/-- The variables that the group `X` is **stuck** with. This is the smallest set with the
following property. If a group of variables before `y` passes for `y` in the modified
version, and each of its members is in `X` or in the set, then `y` is in the set. -/
inductive Stuck (M : Model U ι V) (u : U) (X : ι → Prop) : ι → Prop
  | step (y : ι) (G : ι → Prop) (before : ∀ i, G i → M.rank i < M.rank y)
      (inside : ∀ i, G i → ¬ X i → Stuck M u X i)
      (passes : Passes M u (Keeps M u y) G) : Stuck M u X y

/-- **A group is never cleared of a variable that it is stuck with.** If `X` is stuck with `y`
in `M`, then some member of `X` is a NESS cause of `y`, in every refinement in which every
variable has a finite set that suffices for it. -/
theorem stuck_never_cleared {κ : Type} {W : κ → Type} {e : ι → κ}
    (inj : ∀ i j, e i = e j → i = j) (N : Model U κ W) (M : Model U ι (fun i => W (e i)))
    (ref : Refines e N M) {u : U} (fin : FiniteReasons N u) {X : ι → Prop} {y : ι}
    (h : Stuck M u X y) : ∃ i, X i ∧ Ness N u (e i) (e y) := by
  induction h with
  | step y G before inside p ih =>
    obtain ⟨_, ⟨i, hi, rfl⟩, h⟩ := ness_of_passes fin
      (fun ⟨i, hi, t⟩ => Nat.lt_irrefl _ (before y (inj _ _ t ▸ hi)))
      (passes_persists inj N M ref u y G p)
    by_cases hx : X i
    · exact ⟨i, hx, h⟩
    · obtain ⟨j, hj, h'⟩ := ih i hi hx
      exact ⟨j, hj, h'.trans h⟩

/-- **One refinement clears a group wherever it can be cleared.** For every context `u` let
`X u` be a group. One refinement, with one added variable for each old one, has the following
property for all contexts `u` and all old variables `y` at once: some member of `X u` is a
NESS cause of `y` if and only if `X u` is stuck with `y` in `M`. The model may have infinitely
many variables. If only finitely many of them come before each variable, then every variable
of the refinement has a finite set that suffices for it. -/
theorem ness_clears (M : Model U ι V) (X : U → ι → Prop) :
    ∃ N : Model U (ι ⊕ ι) (Sum.elim V V), Refines (Sum.inl (α := ι)) N M ∧
      (FiniteBefore M → ∀ u, FiniteReasons N u) ∧
      ∀ u y, (∃ i, X u i ∧ Ness N u (.inl i) (.inl y)) ↔ Stuck M u (X u) y := by
  -- blame everything that can be blamed, except where `X u` is not stuck with `y`
  let C : U → ι → ι → Prop := fun u y i => M.rank i < M.rank y ∧
    ((∃ a, a ≠ M.actual u i) ∧ ∃ b, b ≠ M.actual u y) ∧
    (¬ Stuck M u (X u) y → ¬ X u i ∧ ¬ Stuck M u (X u) i)
  -- a group that passes still does so without the members that cannot change
  have move : ∀ u y (G : ι → Prop), (∀ i, G i → M.rank i < M.rank y) →
      Passes M u (Keeps M u y) G → Passes M u (Keeps M u y) (fun i => G i ∧
        M.rank i < M.rank y ∧ (∃ a, a ≠ M.actual u i) ∧ ∃ b, b ≠ M.actual u y) := by
    rintro u y G before ⟨d, b, h⟩
    exact passes_mono M u _ (fun i hi => ⟨hi.1, hi.2.2, ⟨_, hi.2.1⟩, ⟨_, h⟩⟩)
      (passes_before M u y (fun g => Nat.lt_irrefl _ (before y g)) b h)
  have member : ∀ u y (G : ι → Prop), Passes M u (Keeps M u y) G → ∃ i, G i := by
    intro u y G p
    refine Classical.byContradiction fun n => passes_empty M u (Keeps M u y) rfl ?_
    exact passes_mono M u _ (fun i hi => n ⟨i, hi⟩) p
  have rules : NessRules M C := by
    constructor
    · intro u y G before p
      have p' := move u y G before p
      refine Classical.byContradiction fun n => ?_
      have bad : ∀ i, (G i ∧ M.rank i < M.rank y ∧ (∃ a, a ≠ M.actual u i) ∧
          ∃ b, b ≠ M.actual u y) →
          ¬ Stuck M u (X u) y ∧ (¬ X u i → Stuck M u (X u) i) := by
        intro i hi
        refine Classical.byContradiction fun q => n ⟨i, hi.1, hi.2.1, hi.2.2, fun s => ?_⟩
        exact ⟨fun x => q ⟨s, fun nx => absurd x nx⟩, fun t => q ⟨s, fun _ => t⟩⟩
      obtain ⟨i, hi⟩ := member u y _ p'
      exact (bad i hi).1 (.step y _ (fun _ h => h.2.1) (fun i h => (bad i h).2) p')
    · rintro u y z ⟨lz, ⟨_, ty⟩, hz⟩ i ⟨li, ⟨ti, _⟩, hi⟩
      exact ⟨Nat.lt_trans li lz, ⟨ti, ty⟩, fun s => hi (hz s).2⟩
  obtain ⟨N, ref, reasons, causes⟩ :=
    ness_realized M C (fun _ _ _ h => h.1) (fun _ _ _ h => h.2.1) rules
  have causes : ∀ u y i, Ness N u (.inl i) (.inl y) ↔ C u y i :=
    fun u y i => ((causes u y).1 _).trans old_inl
  refine ⟨N, ref, fun fin u => reasons u fun y => ?_, fun u y => ⟨?_, fun h => ?_⟩⟩
  · obtain ⟨l, hl⟩ := fin y
    exact ⟨l, fun i hi => hl i hi.1⟩
  · rintro ⟨i, hx, h⟩
    exact Classical.byContradiction fun s => (((causes u y i).mp h).2.2 s).1 hx
  · -- follow the definition of `Stuck` down to a member of `X u`
    suffices t : ∃ i, X u i ∧ C u y i by
      obtain ⟨i, hx, hi⟩ := t
      exact ⟨i, hx, (causes u y i).mpr hi⟩
    induction h with
    | step y G before inside p ih =>
      obtain ⟨i, hi, l, ti, ty⟩ := member u y _ (move u y G before p)
      have s : Stuck M u (X u) y := .step y G before inside p
      by_cases hx : X u i
      · exact ⟨i, hx, l, ⟨ti, ty⟩, fun n => absurd s n⟩
      · obtain ⟨j, hj, lj, ⟨tj, _⟩, _⟩ := ih i hi hx
        exact ⟨j, hj, Nat.lt_trans lj l, ⟨tj, ty⟩, fun n => absurd s n⟩

/-- **Who can be cleared under the NESS test.** Let only finitely many variables of `M` come
before each variable. Some refinement has no member of `X` as a NESS cause of `y` if and only
if `X` is not stuck with `y` in `M`. One added variable for each old one is enough. More
variables do not help, by `stuck_never_cleared`. Both statements are about refinements in
which every variable has a finite set that suffices for it. -/
theorem ness_clearable (M : Model U ι V) (fin : FiniteBefore M) (u : U) (X : ι → Prop) (y : ι) :
    (∃ N : Model U (ι ⊕ ι) (Sum.elim V V), Refines (Sum.inl (α := ι)) N M ∧
      FiniteReasons N u ∧ ∀ i, X i → ¬ Ness N u (.inl i) (.inl y)) ↔ ¬ Stuck M u X y := by
  constructor
  · rintro ⟨N, ref, reasons, clear⟩ s
    obtain ⟨i, hi, h⟩ := stuck_never_cleared (W := Sum.elim V V) (e := Sum.inl (α := ι))
      inl_inj N M ref reasons s
    exact clear i hi h
  · intro s
    obtain ⟨N, ref, reasons, h⟩ := ness_clears M (fun _ => X)
    exact ⟨N, ref, reasons fin u, fun i hi q => s ((h u y).mp ⟨i, hi, q⟩)⟩

end

/-! ## The boulder and the hiker -/

section

variable {U : Type}

/-- The fall of the boulder passes alone for the ducking. -/
theorem falls_passes_for_ducks (u : U) :
    Passes (boulder (U := U)) u (Keeps boulder u .ducks) (fun k => k = .falls) := by
  refine ⟨fun k => match k with | .falls => some false | _ => none, fun k => ?_, ?_⟩
  · cases k with
    | falls => exact .inl rfl
    | ducks => exact .inr (.inl rfl)
    | survives => exact .inr (.inl rfl)
  · show ¬ ((boulder (U := U)).solve u _ .ducks = (boulder (U := U)).actual u .ducks)
    rw [boulder_actual, Model.solve_free _ rfl]
    show ¬ ((boulder (U := U)).solve u _ .falls = true)
    rw [Model.solve_set (boulder (U := U)) (i := .falls) (v := false) rfl]
    decide

/-- The ducking passes alone for the survival. If the boulder falls and the hiker does not
duck, she does not survive. -/
theorem ducks_passes_for_survives (u : U) :
    Passes (boulder (U := U)) u (Keeps boulder u .survives) (fun k => k = .ducks) := by
  refine ⟨fun k => match k with | .ducks => some false | _ => none, fun k => ?_, ?_⟩
  · cases k with
    | falls => exact .inr (.inl rfl)
    | ducks => exact .inl rfl
    | survives => exact .inr (.inl rfl)
  · show ¬ ((boulder (U := U)).solve u _ .survives = (boulder (U := U)).actual u .survives)
    rw [boulder_actual, Model.solve_free _ rfl]
    show ¬ ((!(boulder (U := U)).solve u _ .falls || (boulder (U := U)).solve u _ .ducks) = true)
    rw [Model.solve_set (boulder (U := U)) (i := .ducks) (v := false) rfl,
      Model.solve_free (boulder (U := U)) (i := .falls) rfl]
    show ¬ ((!true || false) = true)
    decide

/-- **The falling boulder is never cleared of the survival under the NESS test.** In every
refinement of the story in which every variable has a finite set that suffices for it, the
fall is a NESS cause of the survival. But in each of the three Halpern-Pearl versions the fall
belongs to no cause of the survival, already in the story as it is told. -/
theorem boulder_never_cleared (u : U) :
    (∀ (ν : Type) (V' : ν → Type) (N : Model U (Boulder ⊕ ν) (Sum.elim (fun _ => Bool) V')),
      Refines (Sum.inl (α := Boulder)) N boulder → FiniteReasons N u →
        Ness N u (.inl .falls) (.inl .survives)) ∧
      ∀ v : Version, ¬ v.Blames (boulder (U := U)) u .falls .survives := by
  constructor
  · intro ν V' N ref fin
    have step := fun {x y : Boulder} => passing_variable_stays_ness
      (W := Sum.elim (fun _ => Bool) V') (e := Sum.inl (α := Boulder)) inl_inj N boulder ref
      fin (x := x) (y := y)
    exact (step (by decide) (falls_passes_for_ducks u)).trans
      (step (by decide) (ducks_passes_for_survives u))
  · rintro v ⟨G, h, hf⟩
    have hd : ¬ G .ducks := fun hd => by
      have := h.alone hd (v.of_modified (ducks_passes_for_survives u))
      exact absurd ((iff_of_eq (congrFun this .falls)).mp hf) (by decide)
    obtain ⟨w, c⟩ := Version.to_original h.2.1
    obtain ⟨a, ha⟩ := c.changes
    apply ha
    let D := setGroup G a w
    have free : D .survives = none := (ite_eq_right h.1).trans (c.others _ (.inr rfl))
    have set : D .falls = some (a .falls) := ite_eq_left hf
    cases q : a .falls with
    | false =>
      show (boulder (U := U)).solve u D .survives = _
      rw [boulder_actual, Model.solve_free _ free]
      show (!(boulder (U := U)).solve u D .falls || _) = true
      rw [Model.solve_set (boulder (U := U)) (i := .falls) (set.trans (congrArg some q))]
      rfl
    | true =>
      -- the group keeps its actual values, so condition (ii) applies
      rw [← c.safe (fun _ => False)]
      congr 1
      funext k
      by_cases g : G k
      · refine Eq.trans ?_ (reset_group (W := fun _ => Bool) g).symm
        cases k with
        | falls => rw [boulder_actual]; exact set.trans (congrArg some q)
        | ducks => exact absurd g hd
        | survives => exact absurd g h.1
      · refine (show setGroup G a w k = w k from ite_eq_right g).trans ?_
        cases hw : w k with
        | some b => exact (reset_set g hw trivial).symm
        | none => exact (reset_free g hw id).symm

end

/-! ## The finiteness condition is needed -/

/-- The value that all but finitely many members of a sequence have, if there is one, and `a`
if not. -/
noncomputable def eventual {α : Type} (a : α) (f : Nat → α) : α :=
  if h : ∃ b m, ∀ n, m ≤ n → f n = b then h.choose else a

/-- If all members from some point on have the value `b`, then `eventual` is `b`. -/
theorem eventual_eq {α : Type} {a b : α} {f : Nat → α} (h : ∃ m, ∀ n, m ≤ n → f n = b) :
    eventual a f = b := by
  have ex : ∃ b m, ∀ n, m ≤ n → f n = b := ⟨b, h⟩
  obtain ⟨m, h⟩ := h
  obtain ⟨m', h'⟩ := ex.choose_spec
  rw [show eventual a f = ex.choose from dite_eq_left ex, ← h' (m + m') (Nat.le_add_left _ _)]
  exact h _ (Nat.le_add_right _ _)

/-- Changing finitely many members makes no difference. -/
theorem eventual_congr {α : Type} {a : α} {f g : Nat → α} (h : ∃ m, ∀ n, m ≤ n → f n = g n) :
    eventual a f = eventual a g := by
  obtain ⟨m, h⟩ := h
  by_cases ex : ∃ b m, ∀ n, m ≤ n → g n = b
  · obtain ⟨b, m', h'⟩ := ex
    rw [eventual_eq ⟨m', h'⟩]
    exact eventual_eq ⟨m + m', fun n l => (h n (by omega)).trans (h' n (by omega))⟩
  · have ex' : ¬ ∃ b m, ∀ n, m ≤ n → f n = b := fun ⟨b, m', h'⟩ =>
      ex ⟨b, m + m', fun n l => (h n (by omega)).symm.trans (h' n (by omega))⟩
    rw [show eventual a f = a from dite_eq_right ex', show eventual a g = a from dite_eq_right ex]

section

variable {U ι : Type} {V : ι → Type}

/-- Every old variable has infinitely many copies. Where an old equation reads a variable `i`,
the new one reads the value that all but finitely many copies of `i` have. -/
noncomputable def diluted (M : Model U ι V) :
    Model U (ι ⊕ ι × Nat) (Sum.elim V (fun p => V p.1)) where
  rank | .inl i => 2 * M.rank i | .inr p => 2 * M.rank p.1 + 1
  eqn u k p := match k, p with
    | .inl y, p => M.eqn u y (fun i _ => eventual (M.actual u i) (fun n =>
        p (.inr (i, n)) (show 2 * M.rank i + 1 < 2 * M.rank y by omega)))
    | .inr q, p => p (.inl q.1) (Nat.lt_succ_self (2 * M.rank q.1))

/-- If only old variables are set, all copies agree with their variable. So the new model is a
refinement. -/
theorem diluted_refines (M : Model U ι V) : Refines (Sum.inl (α := ι)) (diluted M) M := by
  intro u d D hD i
  have : olds (diluted M) u D = M.solve u d := by
    apply Model.solve_unique
    intro y
    cases hd : d y with
    | some v => exact Model.solve_set _ ((hD.1 y).trans hd)
    | none =>
      refine (Model.solve_free (diluted M) ((hD.1 y).trans hd)).trans ?_
      show M.eqn u y _ = M.eqn u y _
      congr 1; funext i _
      exact eventual_eq ⟨0, fun n _ => Model.solve_free (diluted M) (i := .inr (i, n))
        (hD.2 _ (fun _ q => by cases q))⟩
  exact congrFun this i

/-- **The finiteness condition is needed.** Every model has a refinement with infinitely many
added variables in which no variable, old or added, is a NESS cause of any old variable. So
even but-for causes are not NESS causes there, although they are still but-for causes. A set
that suffices for an old variable still does so without any one of its members. -/
theorem ness_needs_finite (M : Model U ι V) :
    ∃ N : Model U (ι ⊕ ι × Nat) (Sum.elim V (fun p => V p.1)),
      Refines (Sum.inl (α := ι)) N M ∧ (∀ u k y, ¬ Ness N u k (.inl y)) ∧
        ∀ u x y, CanChange N u (fun k => k = .inl x) (.inl y) ↔
          CanChange M u (fun k => k = x) y := by
  have ref := diluted_refines M
  refine ⟨diluted M, ref, fun u k y h => ?_, fun u x y => ?_⟩
  · have direct : ∀ k, ¬ DirectNess (diluted M) u k (.inl y) := by
      rintro k ⟨S, _, suf, need⟩
      refine need fun s hs => ?_
      -- give `k` its actual value as well
      let t : (j : ι ⊕ ι × Nat) → Sum.elim V (fun p => V p.1) j := fun j =>
        if j = k then (diluted M).actual u j else s j
      refine Eq.trans ?_ (suf t fun j hj => ?_)
      · show M.eqn u y _ = M.eqn u y _
        congr 1; funext i _
        refine eventual_congr ⟨match k with | .inl _ => 0 | .inr q => q.2 + 1, fun n l => ?_⟩
        refine (ite_eq_right fun q => ?_).symm
        subst q
        exact Nat.not_succ_le_self _ l
      · by_cases q : j = k
        · exact ite_eq_left q
        · exact (ite_eq_right q).trans (hs j ⟨hj, q⟩)
    replace h : Relation.TransGen (DirectNess (diluted M) u) k (.inl y) := h
    cases h with
    | single h => exact direct _ h
    | tail _ h => exact direct _ h
  · have same := canChange_stable (U := U) ι _ (Sum.elim V (fun p : ι × Nat => V p.1))
      (Sum.inl (α := ι)) inl_inj (diluted M) M ref u (fun k => k = x) y
    rw [image_single] at same
    exact iff_of_eq same

end

end WhichStep.Structural
