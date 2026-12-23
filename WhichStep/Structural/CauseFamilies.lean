module

public import WhichStep.Structural.UpdatedRange

/-! # Families of causes in the three versions, and two examples

Take an original model with distinct ranks whose variables have at least two values. For
every context `u` and every variable `y`, choose a family `𝒜 u y` of nonempty groups of
variables before `y`, none inside another. When does some refinement have, for all `u` and
`y` at once, exactly the groups in `𝒜 u y` as those causes of `y` that contain an old
variable? The answer depends on the version. In this list, a passing group is a group of
variables before `y` that passes for `y` in the original model in the modified version.

* *Modified version.* Every passing group contains a group in `𝒜 u y` (`modified_range_iff`,
  for finitely many variables).
* *Updated version.* Every passing group contains a group in `𝒜 u y` with only one member
  (`updated_range_iff` in `UpdatedRange.lean`).
* *Original version.* The same as for the updated version, and moreover every group in
  `𝒜 u y` has only one member (`original_range_iff`). In this version, every cause has
  exactly one member (`original_cause_single`).

Two examples show the difference between the modified and the updated version. For the lamp
with two switches, the modified version blames both switches together, but neither alone. No
refinement gives this verdict in the updated version (`lamp_both`). In another model, a pair
is a cause in the updated version, and does not pass in the modified version (`bell_pair`).
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-! ## The original version -/

section

variable {U κ : Type} {W : κ → Type}

/-- **Eiter and Lukasiewicz 2002.** In the original version, every cause has exactly one
member. Take a member `x` of a cause, and a contingency for the cause. Give the other members
their new values as well. If this is a contingency for `x`, then `x` passes alone. If not,
then `y` changes although `x` has its actual value, and the other members pass without `x`. -/
theorem original_cause_single {N : Model U κ W} {u : U} {C : κ → Prop} {y : κ}
    (h : Version.original.Cause N u C y) : ∃ x, C = fun k => k = x := by
  obtain ⟨hy, ⟨w, hw⟩, least⟩ := h
  obtain ⟨x, hx, _⟩ := Version.member (v := .original) ⟨w, hw⟩ hy
  obtain ⟨c, hc⟩ := hw.changes
  have xy : x ≠ y := fun q => hy (q ▸ hx)
  let w₁ : Act W := fun k => if k = x then none else if C k then some (c k) else w k
  have in₁ : ∀ k, k ≠ x → C k → w₁ k = some (c k) := fun k n g =>
    (ite_eq_right n).trans (ite_eq_left g)
  have out₁ : ∀ k, ¬ C k → w₁ k = w k := fun k g =>
    (ite_eq_right (fun q : k = x => g (q ▸ hx))).trans (ite_eq_right g)
  have y₁ : w₁ y = none := (out₁ y hy).trans (hw.others _ (.inr rfl))
  let D := fun Z => reset N u (fun k => k = x) w₁ (fun _ => True) Z
  have set₁ : ∀ Z k, k ≠ x → ∀ v, w₁ k = some v → D Z k = some v := fun Z k n v h =>
    reset_set (C := fun k => k = x) n h trivial
  have back₁ : ∀ Z k, k ≠ x → w₁ k = none → Z k → D Z k = some (N.actual u k) :=
    fun Z k n h z => reset_back (C := fun k => k = x) n h z
  have free₁ : ∀ Z k, k ≠ x → w₁ k = none → ¬ Z k → D Z k = none :=
    fun Z k n h z => reset_free (C := fun k => k = x) n h z
  by_cases safe : ∀ Z, N.solve u (D Z) y = N.actual u y
  · refine ⟨x, Version.Cause.alone (v := .original) ⟨hy, ⟨w, hw⟩, least⟩ hx
      ⟨w₁, ?_, ⟨c, ?_⟩, safe⟩⟩
    · rintro k (rfl | rfl)
      · exact ite_eq_left rfl
      · exact y₁
    · have e : setGroup (fun k => k = x) c w₁ = setGroup C c w := by
        funext k
        by_cases kx : k = x
        · exact (ite_eq_left kx).trans (ite_eq_left (kx ▸ hx)).symm
        · exact (ite_eq_right kx).trans (ite_eq_right kx)
      rw [e]; exact hc
  · -- the other members pass without `x`
    exfalso
    obtain ⟨Z, hZ⟩ := Classical.not_forall.mp safe
    have yZ : ¬ Z y := fun z => hZ (N.solve_set (back₁ Z y (Ne.symm xy) y₁ z))
    let w₂ : Act W := fun k => if C k ∧ k ≠ x then none else D Z k
    have out₂ : ∀ k, ¬ (C k ∧ k ≠ x) → w₂ k = D Z k := fun k g => ite_eq_right g
    refine (least (fun k => C k ∧ k ≠ x) (fun _ t => t.1) ⟨w₂, ?_, ⟨c, ?_⟩, fun Z' => ?_⟩ x hx).2
      rfl
    · rintro k (g | q)
      · exact ite_eq_left g
      · obtain rfl : y = k := q.symm
        exact (out₂ _ (fun g => hy g.1)).trans (free₁ Z y (Ne.symm xy) y₁ yZ)
    · have e : setGroup (fun k => C k ∧ k ≠ x) c w₂ = D Z := by
        funext k
        by_cases g : C k ∧ k ≠ x
        · exact (ite_eq_left g).trans (set₁ Z k g.2 _ (in₁ k g.2 g.1)).symm
        · exact (ite_eq_right g).trans (out₂ k g)
      rw [e]; exact hZ
    · have e : reset N u (fun k => C k ∧ k ≠ x) w₂ (fun _ => True) Z' =
          reset N u C w (fun _ => True) (fun k => Z k ∨ Z' k) := by
        funext k
        by_cases g : C k
        · refine Eq.trans ?_ (reset_group g).symm
          by_cases kx : k = x
          · have n : ¬ (C k ∧ k ≠ x) := fun t => t.2 kx
            exact reset_set (C := fun k => C k ∧ k ≠ x) n
              ((out₂ k n).trans (reset_group kx)) trivial
          · exact reset_group (C := fun k => C k ∧ k ≠ x) ⟨g, kx⟩
        · have n : ¬ (C k ∧ k ≠ x) := fun t => g t.1
          have kx : ¬ k = x := fun q => g (q ▸ hx)
          cases hk : w k with
          | some v =>
            refine Eq.trans ?_ (reset_set g hk trivial).symm
            exact reset_set (C := fun k => C k ∧ k ≠ x) n
              ((out₂ k n).trans (set₁ Z k kx v ((out₁ k g).trans hk))) trivial
          | none =>
            have e₁ := (out₁ k g).trans hk
            by_cases z : Z k
            · refine Eq.trans ?_ (reset_back g hk (.inl z)).symm
              exact reset_set (C := fun k => C k ∧ k ≠ x) n
                ((out₂ k n).trans (back₁ Z k kx e₁ z)) trivial
            · have e₂ := (out₂ k n).trans (free₁ Z k kx e₁ z)
              by_cases z' : Z' k
              · exact (reset_back (C := fun k => C k ∧ k ≠ x) n e₂ z').trans
                  (reset_back g hk (.inr z')).symm
              · exact (reset_free (C := fun k => C k ∧ k ≠ x) n e₂ z').trans
                  (reset_free g hk (fun t => t.elim z z')).symm
      rw [e]; exact hw.safe _

end

section

variable {U ι : Type} {V : ι → Type}

/-- **The range of the original version, with groups.** Take a model with distinct ranks
whose variables have at least two values. For every context `u` and every variable `y`, let
`𝒜 u y` be a family of nonempty groups of variables before `y`, none inside another. Some
refinement has, for all `u` and `y` at once, exactly the groups in `𝒜 u y` as those causes of
`y` in the original version that contain an old variable, if and only if two conditions hold.
Every group in a family `𝒜 u y` has exactly one member. Every group of variables before `y`
that passes for `y` in the original model in the modified version has a member `i` such that
the group with the only member `i` is in `𝒜 u y`. -/
theorem original_range_iff (M : Model U ι V) (total : ∀ i j, M.rank i = M.rank j → i = j)
    (two : ∀ i (a : V i), ∃ b, b ≠ a) (𝒜 : U → ι → (ι → Prop) → Prop)
    (ch : CauseChoice M 𝒜) :
    (∃ (ν : Type) (V' : ν → Type) (N : Model U (ι ⊕ ν) (Sum.elim V V')),
      Refines (Sum.inl (α := ι)) N M ∧
        ∀ u y (G : ι ⊕ ν → Prop), (∃ i, G (.inl i)) →
          (Version.original.Cause N u G (.inl y) ↔ ∃ C, 𝒜 u y C ∧ G = old C)) ↔
      (∀ u y C, 𝒜 u y C → ∃ i, C = fun k => k = i) ∧
      ∀ u y (C : ι → Prop), (∀ i, C i → M.rank i < M.rank y) →
        Passes M u (Keeps M u y) C → ∃ i, C i ∧ 𝒜 u y (fun k => k = i) := by
  constructor
  · rintro ⟨ν, V', N, ref, h⟩
    -- a cause with an old member has no other member
    have one : ∀ u y (G : ι ⊕ ν → Prop) i, G (.inl i) → Version.original.Cause N u G (.inl y) →
        G = fun k => k = .inl i := by
      intro u y G i hi c
      obtain ⟨x, rfl⟩ := original_cause_single c
      rw [show x = .inl i from hi.symm]
    refine ⟨fun u y C hC => ?_, fun u y C before p => ?_⟩
    · obtain ⟨i, hi⟩ := ch.nonempty u y C hC
      exact ⟨i, old_single.mp (one u y (old C) i ⟨i, hi, rfl⟩
        ((h u y _ ⟨i, i, hi, rfl⟩).mpr ⟨C, hC, rfl⟩))⟩
    · obtain ⟨i, hi, G, c, g⟩ := someone_blamed (W := Sum.elim V V') (e := Sum.inl (α := ι))
        inl_inj N M ref total .original u (fun c => Nat.lt_irrefl _ (before y c)) p
      obtain ⟨C', hC', e⟩ := (h u y G ⟨i, g⟩).mp c
      exact ⟨i, hi, old_single.mp (e.symm.trans (one u y G i g c)) ▸ hC'⟩
  · rintro ⟨single, meets⟩
    obtain ⟨N, ref, h⟩ := one_range M (fun u y i => 𝒜 u y (fun k => k = i))
      (fun u y i s => ch.before u y _ s i rfl) (fun u y i _ => ⟨two i _, two y _⟩) meets
    refine ⟨_, _, N, ref, fun u y G ⟨i, hi⟩ => ⟨fun c => ?_, ?_⟩⟩
    · have s := ((h .original u y).1 i).mp ⟨G, c, hi⟩
      exact ⟨_, s, (c.alone hi ((h .original u y).2.1 i s).2.1).trans (old_single.mpr rfl).symm⟩
    · rintro ⟨C, hC, rfl⟩
      obtain ⟨j, rfl⟩ := single u y C hC
      rw [old_single.mpr rfl]
      exact (h .original u y).2.1 j hC

/-! ## The modified version -/

/-- **The range of the modified version, with groups.** Take a model with finitely many
variables, distinct ranks, and at least two values for each variable. For every context `u`
and every variable `y`, let `𝒜 u y` be a family of nonempty groups of variables before `y`,
none inside another. Some refinement has, for all `u` and `y` at once, exactly the groups in
`𝒜 u y` as those causes of `y` in the modified version that contain an old variable, if and
only if every group of variables before `y` that passes for `y` in the original model in the
modified version contains a group in `𝒜 u y`. -/
theorem modified_range_iff (M : Model U ι V) (total : ∀ i j, M.rank i = M.rank j → i = j)
    {m : Nat} (bound : ∀ i, M.rank i < m) (two : ∀ i (a : V i), ∃ b, b ≠ a)
    (𝒜 : U → ι → (ι → Prop) → Prop) (ch : CauseChoice M 𝒜) :
    (∃ (ν : Type) (V' : ν → Type) (N : Model U (ι ⊕ ν) (Sum.elim V V')),
      Refines (Sum.inl (α := ι)) N M ∧
        ∀ u y (G : ι ⊕ ν → Prop), (∃ i, G (.inl i)) →
          (Version.modified.Cause N u G (.inl y) ↔ ∃ C, 𝒜 u y C ∧ G = old C)) ↔
      ∀ u y (C : ι → Prop), (∀ i, C i → M.rank i < M.rank y) →
        Passes M u (Keeps M u y) C → ∃ D, 𝒜 u y D ∧ ∀ i, D i → C i := by
  constructor
  · rintro ⟨ν, V', N, ref, h⟩ u y C before p
    obtain ⟨D, sub, c⟩ := minimal_inside (W := Sum.elim V V') (e := Sum.inl (α := ι))
      N M.rank total bound u (Keeps N u (.inl y)) rfl C
      (passes_persists (W := Sum.elim V V') (e := Sum.inl (α := ι)) inl_inj N M ref u y C p)
    have hy : ¬ old D (.inl y : ι ⊕ ν) := fun ⟨i, hi, q⟩ =>
      Nat.lt_irrefl _ (before y (sub y (Sum.inl.inj q ▸ hi)))
    have c := (modified_cause_iff N u _ _).mpr ⟨hy, c⟩
    obtain ⟨_, ⟨i, hi, _⟩, _⟩ := Version.member c.2.1 hy
    obtain ⟨D', hD', e⟩ := (h u y _ ⟨i, i, hi, rfl⟩).mp c
    refine ⟨D', hD', fun j hj => ?_⟩
    obtain ⟨k, hk, q⟩ := (iff_of_eq (congrFun e (.inl j))).mpr ⟨j, hj, rfl⟩
    exact Sum.inl.inj q ▸ sub k hk
  · intro meets
    -- let exactly those groups pass that contain a group of the family
    obtain ⟨ν, V', N, ref, h⟩ := freedom M total bound two
      (fun u y C => ∃ D, 𝒜 u y D ∧ ∀ i, D i → C i)
      { keep := fun u y C hy ⟨d, b, p⟩ => by
          obtain ⟨D, hD, sub⟩ := meets u y _ (fun _ t => t.2.2) (passes_before M u y hy b p)
          exact ⟨D, hD, fun i hi => (sub i hi).1⟩
        up := fun _ _ _ _ le ⟨D, hD, sub⟩ => ⟨D, hD, fun i hi => le i (sub i hi)⟩
        before := fun u y _ ⟨D, hD, sub⟩ =>
          ⟨D, hD, fun i hi => ⟨sub i hi, ch.before u y D hD i hi⟩⟩
        empty := fun u y ⟨D, hD, sub⟩ => (ch.nonempty u y D hD).elim sub }
    refine ⟨ν, V', N, ref, fun u y G _ => ?_⟩
    have mem : ∀ {D : ι → Prop} {i}, old D (.inl i : ι ⊕ ν) → D i :=
      fun ⟨_, d, q⟩ => Sum.inl.inj q ▸ d
    have hy : ∀ D, 𝒜 u y D → ¬ old D (.inl y : ι ⊕ ν) := fun D hD t =>
      Nat.lt_irrefl _ (ch.before u y D hD y (mem t))
    have pass : ∀ D, 𝒜 u y D → Version.modified.Passes N u (old D) (.inl y) := fun D hD =>
      (h u y _ (hy D hD)).mpr ⟨D, hD, fun i hi => ⟨i, hi, rfl⟩⟩
    constructor
    · intro c
      obtain ⟨D, hD, sub⟩ := (h u y G c.1).mp c.2.1
      have sub' : ∀ k, old D k → G k := fun k ⟨i, hi, q⟩ => q ▸ sub i hi
      exact ⟨D, hD, funext fun k => propext ⟨c.2.2 _ sub' (pass D hD) k, sub' k⟩⟩
    · rintro ⟨C, hC, rfl⟩
      refine ⟨hy C hC, pass C hC, fun D sub p => ?_⟩
      obtain ⟨C', hC', sub'⟩ := (h u y D (fun t => hy C hC (sub _ t))).mp p
      rintro k ⟨i, hi, rfl⟩
      exact sub' i (ch.apart u y C' C hC' hC (fun j hj => mem (sub _ (sub' j hj))) i hi)

end

/-! ## Examples -/

section

variable {U : Type}

/-- A group of switches passes for the light in the modified version exactly if it contains
both switches. -/
theorem lamp_passes (u : U) {G : Lamp → Prop} (hy : ¬ G .lit) :
    Passes (lamp (U := U)) u (Keeps lamp u .lit) G ↔ G .a ∧ G .b := by
  have on := lamp_actual u
  constructor
  · rintro ⟨d, b, h⟩
    have h : (lamp (U := U)).solve u d .lit ≠ true := fun q => h (q.trans (on _).symm)
    have held : ∀ k, ¬ G k → d k = none ∨ (lamp (U := U)).solve u d k = true := fun k hk =>
      ((b k).resolve_left hk).imp id (fun q => (Model.solve_set _ q).trans (on k))
    rw [lamp_lit u ((held .lit hy).resolve_right h)] at h
    constructor
    · refine Classical.byContradiction fun g => h ?_
      rw [(held .a g).elim (fun q => Model.solve_free _ q) id]; rfl
    · refine Classical.byContradiction fun g => h ?_
      rw [(held .b g).elim (fun q => Model.solve_free _ q) id]; exact Bool.or_true _
  · rintro ⟨ga, gb⟩
    let D : Act (fun _ : Lamp => Bool) := fun k => match k with
      | .lit => none | _ => some false
    refine ⟨D, fun k => ?_, fun q => ?_⟩
    · cases k with
      | a => exact .inl ga
      | b => exact .inl gb
      | lit => exact .inr (.inl rfl)
    · have q : (lamp (U := U)).solve u D .lit = true := q.trans (on _)
      rw [lamp_lit u (show D .lit = none from rfl), Model.solve_set _ (show D .a = _ from rfl),
        Model.solve_set _ (show D .b = _ from rfl)] at q
      exact Bool.noConfusion q

/-- **Both together, but neither alone.** For the lamp with two switches, the only cause of the
light in the modified version is the pair of both switches. In the updated version the pair is
not a cause in any refinement, and in every refinement one of the switches is a cause on its
own. -/
theorem lamp_both (u : U) :
    (∀ G, Version.modified.Cause (lamp (U := U)) u G .lit ↔ G = fun k => k ≠ .lit) ∧
    ∀ (ν : Type) (V' : ν → Type) (N : Model U (Lamp ⊕ ν) (Sum.elim (fun _ => Bool) V')),
      Refines (Sum.inl (α := Lamp)) N lamp →
        ¬ Version.updated.Cause N u (old fun k => k ≠ .lit) (.inl .lit) ∧
        ∃ s, s ≠ .lit ∧ Version.updated.Cause N u (fun k => k = .inl s) (.inl .lit) := by
  have total : ∀ i j, (lamp (U := U)).rank i = (lamp (U := U)).rank j → i = j := by
    intro i j h
    cases i <;> cases j <;> first | rfl | exact absurd h (by simp [lamp])
  have pair : Passes (lamp (U := U)) u (Keeps lamp u .lit) (fun k => k ≠ .lit) :=
    (lamp_passes u (fun h => h rfl)).mpr ⟨by decide, by decide⟩
  constructor
  · intro G
    constructor
    · rintro ⟨hy, p, _⟩
      obtain ⟨ga, gb⟩ := (lamp_passes u hy).mp p
      funext k
      cases k with
      | a => exact propext ⟨fun _ => by decide, fun _ => ga⟩
      | b => exact propext ⟨fun _ => by decide, fun _ => gb⟩
      | lit => exact propext ⟨fun g => absurd g hy, fun n => absurd rfl n⟩
    · rintro rfl
      refine ⟨fun h => h rfl, pair, fun D sub p k hk => ?_⟩
      obtain ⟨da, db⟩ := (lamp_passes u (fun h => sub _ h rfl)).mp p
      cases k with
      | a => exact da
      | b => exact db
      | lit => exact absurd rfl hk
  · intro ν V' N ref
    refine ⟨fun h => ?_, updated_single_blamed (W := Sum.elim (fun _ => Bool) V')
      (e := Sum.inl (α := Lamp)) inl_inj N lamp ref total u (fun h => h rfl) pair⟩
    obtain ⟨i, e⟩ := updated_cause_of_passing (W := Sum.elim (fun _ => Bool) V')
      (e := Sum.inl (α := Lamp)) inl_inj N lamp ref total u pair h
    have a := (iff_of_eq (congrFun e .a)).mp (by decide)
    have b := (iff_of_eq (congrFun e .b)).mp (by decide)
    cases a.trans b.symm

/-- The variables of the bell: a button, two lights, and the bell. -/
inductive Bell | button | light₁ | light₂ | rings

/-- Pressing the button turns on two lights. The bell rings if the button is pressed and at
least one light is on. Nobody presses the button. -/
def bell : Model U Bell (fun _ => Bool) where
  rank | .button => 0 | .light₁ => 1 | .light₂ => 2 | .rings => 3
  eqn _ i x := match i with
    | .button => false
    | .light₁ => x .button (by decide)
    | .light₂ => x .button (by decide)
    | .rings => x .button (by decide) && (x .light₁ (by decide) || x .light₂ (by decide))

/-- The equation of the bell, if it is not set. -/
theorem bell_rings (u : U) {d : Act (fun _ : Bell => Bool)} (h : d .rings = none) :
    (bell (U := U)).solve u d .rings = ((bell (U := U)).solve u d .button &&
      ((bell (U := U)).solve u d .light₁ || (bell (U := U)).solve u d .light₂)) := by
  rw [Model.solve_free _ h]; rfl

/-- The equation of a light, if it is not set. -/
theorem bell_light (u : U) {d : Act (fun _ : Bell => Bool)} {k : Bell}
    (hk : k = .light₁ ∨ k = .light₂) (h : d k = none) :
    (bell (U := U)).solve u d k = (bell (U := U)).solve u d .button := by
  rcases hk with rfl | rfl <;> (rw [Model.solve_free _ h]; rfl)

/-- Everything is actually off. -/
theorem bell_actual (u : U) (k : Bell) : (bell (U := U)).actual u k = false := by
  have button : (bell (U := U)).actual u .button = false := Model.solve_free _ rfl
  cases k with
  | button => exact button
  | light₁ => exact (bell_light u (.inl rfl) rfl).trans button
  | light₂ => exact (bell_light u (.inr rfl) rfl).trans button
  | rings =>
    refine (bell_rings u rfl).trans ?_
    rw [show (bell (U := U)).solve u _ .button = false from button]; rfl

/-- **A cause with two members in the updated version.** The two lights together are a cause of
the silence of the bell in the updated version. In the contingency the button is pressed. In
the modified version the two lights do not pass. -/
theorem bell_pair (u : U) :
    Version.updated.Cause (bell (U := U)) u (fun k => k = .light₁ ∨ k = .light₂) .rings ∧
    ¬ Version.modified.Passes (bell (U := U)) u (fun k => k = .light₁ ∨ k = .light₂) .rings := by
  have off := bell_actual u
  have cause : Version.updated.Cause (bell (U := U)) u
      (fun k => k = .light₁ ∨ k = .light₂) .rings := by
    refine ⟨fun h => h.elim (fun q => by cases q) (fun q => by cases q), ?_, ?_⟩
    · let w : Act (fun _ : Bell => Bool) := fun k => match k with
        | .button => some true | _ => none
      have safe : ∀ P Z : Bell → Prop, (bell (U := U)).solve u
          (reset bell u (fun k => k = .light₁ ∨ k = .light₂) w P Z) .rings =
            (bell (U := U)).actual u .rings := by
        intro P Z
        let D := reset (bell (U := U)) u (fun k => k = .light₁ ∨ k = .light₂) w P Z
        show (bell (U := U)).solve u D .rings = _
        have l₁ : (bell (U := U)).solve u D .light₁ = false :=
          (Model.solve_set _ (show D .light₁ = _ from reset_group (.inl rfl))).trans (off _)
        have l₂ : (bell (U := U)).solve u D .light₂ = false :=
          (Model.solve_set _ (show D .light₂ = _ from reset_group (.inr rfl))).trans (off _)
        rcases reset_none (N := bell (U := U)) (u := u)
          (C := fun k => k = .light₁ ∨ k = .light₂) (P := P) (Z := Z)
          (show w .rings = none from rfl) with e | e
        · rw [bell_rings u (show D .rings = none from e), l₁, l₂, off]
          exact Bool.and_false _
        · exact Model.solve_set _ e
      refine ⟨w, ⟨?_, ⟨fun _ => true, fun q => ?_⟩, safe _⟩, safe⟩
      · rintro k ((rfl | rfl) | rfl) <;> rfl
      · let D := setGroup (fun k => k = Bell.light₁ ∨ k = .light₂) (fun _ => true) w
        have q : (bell (U := U)).solve u D .rings = false := q.trans (off _)
        rw [bell_rings u (show D .rings = none from ite_eq_right (by simp)),
          Model.solve_set _ (show D .button = some true from ite_eq_right (by simp)),
          Model.solve_set _ (show D .light₁ = some true from ite_eq_left (.inl rfl))] at q
        exact Bool.noConfusion q
    · -- a passing part contains both lights
      rintro G sub ⟨w, h, part⟩ k hk
      refine Classical.byContradiction fun gk => ?_
      have gr : ¬ G .rings := fun g => (sub _ g).elim (fun q => by cases q) (fun q => by cases q)
      have gb : ¬ G .button := fun g => (sub _ g).elim (fun q => by cases q) (fun q => by cases q)
      have wr : w .rings = none := h.others _ (.inr rfl)
      obtain ⟨c, hc⟩ := h.changes
      -- the button is pressed in the contingency
      let D₁ := setGroup G c w
      have hc : (bell (U := U)).solve u D₁ .rings ≠ false := fun q => hc (q.trans (off _).symm)
      rw [bell_rings u (show D₁ .rings = none from (ite_eq_right gr).trans wr)] at hc
      have wb : w .button = some true := by
        have e : D₁ .button = w .button := ite_eq_right gb
        cases hw : w .button with
        | none =>
          rw [show (bell (U := U)).solve u D₁ .button = false from
            Model.solve_free _ (e.trans hw)] at hc
          exact absurd rfl hc
        | some t =>
          cases t with
          | true => rfl
          | false =>
            rw [Model.solve_set _ (e.trans hw)] at hc
            exact absurd rfl hc
      -- press only the button
      let D₂ := reset (bell (U := U)) u G w (fun k => k = .button) (fun _ => False)
      have vb : (bell (U := U)).solve u D₂ .button = true :=
        Model.solve_set _ (show D₂ .button = _ from reset_set gb wb rfl)
      have vk : (bell (U := U)).solve u D₂ k = true := by
        refine (bell_light u hk ?_).trans vb
        cases hw : w k with
        | none => exact reset_free gk hw id
        | some _ => exact reset_unset gk hw (fun q => by rw [q] at hk; simp at hk)
      have t : (bell (U := U)).solve u D₂ .rings = _ := part _ _
      rw [bell_rings u (show D₂ .rings = none from reset_free gr wr id), vb, off] at t
      rcases hk with rfl | rfl
      · rw [vk] at t; exact Bool.noConfusion t
      · rw [vk, Bool.or_true] at t; exact Bool.noConfusion t
  refine ⟨cause, fun p => ?_⟩
  obtain ⟨i, e⟩ := updated_cause_of_passing (e := id) (fun _ _ h => h) bell bell
    (refines_self _) (by
      intro i j h
      cases i <;> cases j <;> first | rfl | exact absurd h (by simp [bell])) u p
    (by simpa using cause)
  have a := (iff_of_eq (congrFun e .light₁)).mp (.inl rfl)
  have b := (iff_of_eq (congrFun e .light₂)).mp (.inr rfl)
  cases a.trans b.symm

end

end WhichStep.Structural
