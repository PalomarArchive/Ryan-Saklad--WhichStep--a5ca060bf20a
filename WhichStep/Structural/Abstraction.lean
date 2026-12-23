module

public import WhichStep.Structural.Older

/-! # Abstraction: a block of variables in the place of one

In a refinement every old variable is still there. In this file, a whole block of variables of a
detailed model may take the place of one old variable and determine its value (`Abstracts`). The
two models have to agree whenever whole blocks are set or left alone. Other variables of the
detailed model belong to no block.

The counterpart of a group of old variables consists of all variables in their blocks. It passes
for `y` if some setting of its members, with other variables held at their actual values, changes
the old value of `y`.

* Passing groups keep passing (`Abstracts.passes`). This also holds for every event about the old
  variables (`Abstracts.passes_event`).
* The theorem on total freedom stays true (`freedom_in_blocks`). A choice of families of groups
  before the outcome occurs in some detailed model with blocks if and only if it occurs in some
  refinement, and if and only if it obeys three rules (`FamilyRules`).
* Causes persist in the modified version (`Abstracts.cause`). If a group is a cause in the old
  model, then some part of its counterpart is a cause in the detailed one.
* For the original and the updated version this fails (`older_causes_vanish`).
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-! ## Blocks -/

section

variable {U ι κ : Type} {V : ι → Type} {W : κ → Type}

/-- The intervention `D` on the detailed model **sets whole blocks as `d` sets the old
variables**. If `d` leaves the old variable `i` alone, then `D` leaves its block alone. Otherwise
`D` sets the whole block to the values of some state in which `i` has the value that `d` gives
it. Variables outside the blocks are left alone. -/
structure SetsBlocks (S : ι → κ → Prop) (value : (i : ι) → ((k : κ) → W k) → V i)
    (d : Act V) (D : Act W) : Prop where
  /-- Each block is left alone, or set to a state with the right value. -/
  block : ∀ i, (d i = none ∧ ∀ k, S i k → D k = none) ∨
    ∃ s, d i = some (value i s) ∧ ∀ k, S i k → D k = some (s k)
  /-- Nothing outside the blocks is set. -/
  outside : ∀ k, (∀ i, ¬ S i k) → D k = none

/-- `N` is a **detailed model** of `M`, and `M` an abstraction of `N`. The variables `k` with
`S i k` form the block of the old variable `i`, and `value i s` is the value of `i` in the state
`s` of the detailed model. -/
structure Abstracts (N : Model U κ W) (M : Model U ι V) (S : ι → κ → Prop)
    (value : (i : ι) → ((k : κ) → W k) → V i) : Prop where
  /-- No variable is in two blocks. -/
  apart : ∀ i j k, S i k → S j k → i = j
  /-- The value of `i` depends only on its block. -/
  reads : ∀ i (s t : (k : κ) → W k), (∀ k, S i k → s k = t k) → value i s = value i t
  /-- Every value of `i` occurs. -/
  onto : ∀ i v, ∃ s, value i s = v
  /-- Setting whole blocks does what setting the old variables does. -/
  same : ∀ u d D, SetsBlocks S value d D → ∀ i, value i (N.solve u D) = M.solve u d i

/-- The **counterpart** of a group of old variables consists of the variables in their blocks. -/
abbrev counterpart (S : ι → κ → Prop) (C : ι → Prop) : κ → Prop := fun k => ∃ i, C i ∧ S i k

variable {N : Model U κ W} {M : Model U ι V} {S : ι → κ → Prop}
  {value : (i : ι) → ((k : κ) → W k) → V i}

/-- Without interventions the detailed model gives the old variables their actual values. -/
theorem Abstracts.actual (h : Abstracts N M S value) (u : U) (i : ι) :
    value i (N.actual u) = M.actual u i :=
  h.same u (fun _ => none) (fun _ => none) ⟨fun _ => .inl ⟨rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩ i

/-- **Passing groups keep passing.** Suppose that a group of old variables passes for an event
about the old variables. Then its counterpart passes for this event in the detailed model. Held
variables are replaced by whole blocks at their actual values. -/
theorem Abstracts.passes_event (h : Abstracts N M S value) (u : U)
    (E : ((i : ι) → V i) → Prop) (C : ι → Prop) (p : Passes M u E C) :
    Passes N u (fun s => E fun i => value i s) (counterpart S C) := by
  obtain ⟨d, b, ne⟩ := p
  -- a state for each old variable that is set, the actual one if it is held
  have states : ∀ i, ∃ s : (k : κ) → W k,
      (∀ v, d i = some v → value i s = v) ∧ (¬ C i → s = N.actual u) := by
    intro i
    by_cases c : C i
    · cases q : d i with
      | none => exact ⟨N.actual u, nofun, fun _ => rfl⟩
      | some v =>
        obtain ⟨s, hs⟩ := h.onto i v
        exact ⟨s, fun w r => hs.trans (Option.some.inj r), fun n => absurd c n⟩
    · refine ⟨N.actual u, fun v q => ?_, fun _ => rfl⟩
      rcases (b i).resolve_left c with r | r
      · exact nomatch r.symm.trans q
      · exact (h.actual u i).trans (Option.some.inj (r.symm.trans q))
  let s := fun i => (states i).choose
  let D : Act W := fun k =>
    if t : ∃ i, S i k ∧ d i ≠ none then some (s t.choose k) else none
  have inside : ∀ {i k}, S i k → d i ≠ none → D k = some (s i k) := by
    intro i k hk hd
    have t : ∃ i, S i k ∧ d i ≠ none := ⟨i, hk, hd⟩
    have q : t.choose = i := h.apart _ _ k t.choose_spec.1 hk
    exact (dite_eq_left t).trans (by rw [q])
  have unset : ∀ {k}, (∀ i, S i k → d i = none) → D k = none := fun n =>
    dite_eq_right fun ⟨i, hk, hd⟩ => hd (n i hk)
  have sets : SetsBlocks S value d D := by
    refine ⟨fun i => ?_, fun k hk => unset fun i hi => absurd hi (hk i)⟩
    cases q : d i with
    | none => exact .inl ⟨rfl, fun k hk => unset fun j hj => h.apart i j k hk hj ▸ q⟩
    | some v =>
      exact .inr ⟨s i, congrArg some ((states i).choose_spec.1 v q).symm,
        fun k hk => inside hk fun r => nomatch q.symm.trans r⟩
  refine ⟨D, fun k => ?_, ?_⟩
  · by_cases t : ∃ i, S i k ∧ d i ≠ none
    · obtain ⟨i, hk, hd⟩ := t
      by_cases c : C i
      · exact .inl ⟨i, c, hk⟩
      · refine .inr (.inr ?_)
        rw [inside hk hd, show s i = N.actual u from (states i).choose_spec.2 c]
    · exact .inr (.inl (unset fun i hk => Classical.byContradiction fun r => t ⟨i, hk, r⟩))
  · show ¬ E fun i => value i (N.solve u D)
    rwa [show (fun i => value i (N.solve u D)) = M.solve u d from funext (h.same u d D sets)]

/-- **Passing groups keep passing.** If a group of old variables passes for `y`, then its
counterpart can change the old value of `y` in the detailed model. -/
theorem Abstracts.passes (h : Abstracts N M S value) (u : U) (C : ι → Prop) (y : ι)
    (p : Passes M u (Keeps M u y) C) :
    Passes N u (fun s => value y s = M.actual u y) (counterpart S C) :=
  h.passes_event u (Keeps M u y) C p

/-! ## Causes persist in the modified version -/

/-- The members of a list can be numbered. -/
theorem exists_numbering (l : List κ) :
    ∃ r : κ → Nat, (∀ i j, i ∈ l → j ∈ l → r i = r j → i = j) ∧ ∀ i, i ∈ l → r i < l.length := by
  refine ⟨fun i => l.idxOf i, fun i j hi hj q => ?_, fun i hi => List.idxOf_lt_length_of_mem hi⟩
  have h₁ := List.getElem_idxOf (List.idxOf_lt_length_of_mem hi)
  have h₂ := List.getElem_idxOf (List.idxOf_lt_length_of_mem hj)
  rw [← h₁, ← h₂]
  congr 1

/-- **Causes persist in the modified version.** Let the group `C` be a cause of an event about
the old variables, and let its counterpart be finite. Then some part of the counterpart is a
cause of this event in the detailed model. -/
theorem Abstracts.cause (h : Abstracts N M S value) {C : ι → Prop}
    (fin : ∃ l : List κ, ∀ k, counterpart S C k → k ∈ l) {u : U} {E : ((i : ι) → V i) → Prop}
    (c : HPCause M u E C) :
    ∃ G : κ → Prop, (∀ k, G k → counterpart S C k) ∧
      HPCause N u (fun s => E fun i => value i s) G := by
  obtain ⟨l, all⟩ := fin
  obtain ⟨r, inj, bound⟩ := exists_numbering l
  have actual : (fun i => value i (N.actual u)) = M.actual u := funext (h.actual u)
  have p := h.passes_event u E C ((ac2_iff_passes M u E C).mp c.2.1)
  obtain ⟨A, sub, cause⟩ := minimal_inside (ι := { k // k ∈ l }) (e := Subtype.val) N
    (fun k => r k.1) (fun i j q => Subtype.ext (inj _ _ i.2 j.2 q)) (m := l.length)
    (fun i => bound _ i.2) u (fun s => E fun i => value i s) (by rw [actual]; exact c.1)
    (fun k => counterpart S C k.1)
    (passes_mono N u _ (fun k hk => ⟨⟨k, all k hk⟩, hk, rfl⟩) p)
  exact ⟨_, fun k ⟨i, hi, q⟩ => q ▸ sub i hi, cause⟩

/-! ## Refinements are the case of blocks with one variable -/

/-- **Refinements are abstractions with one variable in each block.** There is at least one
context. -/
theorem refines_iff_abstracts {e : ι → κ} (inj : ∀ i j, e i = e j → i = j)
    {N : Model U κ W} {M : Model U ι (fun i => W (e i))} (context : Nonempty U) :
    Refines e N M ↔ Abstracts N M (fun i k => e i = k) (fun i s => s (e i)) := by
  constructor
  · intro ref
    refine ⟨fun i j k hi hj => inj i j (hi.trans hj.symm), fun i s t q => q _ rfl,
      fun i v => ?_, fun u d D sets => ref u d D ⟨fun i => ?_, sets.outside⟩⟩
    · obtain ⟨u⟩ := context
      exact ⟨fun k => if q : e i = k then q ▸ v else N.actual u k, dite_eq_left rfl⟩
    · rcases sets.block i with ⟨q, h⟩ | ⟨s, q, h⟩
      · exact (h _ rfl).trans q.symm
      · exact (h _ rfl).trans q.symm
  · intro h u d D lift
    refine h.same u d D ⟨fun i => ?_, lift.2⟩
    cases q : d i with
    | none => exact .inl ⟨rfl, fun k r => r ▸ (lift.1 i).trans q⟩
    | some v =>
      obtain ⟨s, hs⟩ := h.onto i v
      refine .inr ⟨s, congrArg some hs.symm, fun k r => ?_⟩
      subst r
      exact ((lift.1 i).trans q).trans (congrArg some hs.symm)

end

/-! ## Total freedom -/

section

variable {U ι : Type} {V : ι → Type}

/-- The group `C` contains only variables before `y`. -/
abbrev AllBefore (M : Model U ι V) (C : ι → Prop) (y : ι) : Prop :=
  ∀ i, C i → M.rank i < M.rank y

/-- The three rules of the theorem on total freedom. `F u y` is a family of groups of variables
before `y`. -/
structure FamilyRules (M : Model U ι V) (F : U → ι → (ι → Prop) → Prop) : Prop where
  /-- Every group before `y` that passes in the original model is in the family. -/
  keep : ∀ u y C, AllBefore M C y → Passes M u (Keeps M u y) C → F u y C
  /-- With a group, every larger group before `y` is in the family. -/
  up : ∀ u y C C', AllBefore M C' y → (∀ i, C i → C' i) → F u y C → F u y C'
  /-- The empty group is not in the family. -/
  empty : ∀ u y, ¬ F u y fun _ => False

/-- **Total freedom with blocks.** Let `M` have finitely many variables with at least two values
each, and no ties in the order. For every context and every outcome `y`, choose a family of
groups of variables before `y`. The following three statements are equivalent.
* The choice obeys the three rules.
* In some refinement, exactly the groups in the families pass.
* In some detailed model with blocks, exactly the counterparts of the groups in the families
  pass, which means that they can change the old value of `y`. -/
theorem freedom_in_blocks (context : Nonempty U) (M : Model U ι V)
    (total : ∀ i j, M.rank i = M.rank j → i = j) {m : Nat} (bound : ∀ i, M.rank i < m)
    (two : ∀ i (v : V i), ∃ w, w ≠ v) (F : U → ι → (ι → Prop) → Prop) :
    (FamilyRules M F ↔ ∃ (ν : Type) (V' : ν → Type) (N : Model U (ι ⊕ ν) (Sum.elim V V')),
      Refines (Sum.inl (α := ι)) N M ∧ ∀ u y C, AllBefore M C y →
        (Passes N u (Keeps N u (.inl y)) (old C) ↔ F u y C)) ∧
    (FamilyRules M F ↔ ∃ (κ : Type) (W : κ → Type) (N : Model U κ W) (S : ι → κ → Prop)
      (value : (i : ι) → ((k : κ) → W k) → V i), Abstracts N M S value ∧
        ∀ u y C, AllBefore M C y →
          (Passes N u (fun s => value y s = M.actual u y) (counterpart S C) ↔ F u y C)) := by
  -- the rules give a refinement
  have build : FamilyRules M F → ∃ (ν : Type) (V' : ν → Type)
      (N : Model U (ι ⊕ ν) (Sum.elim V V')), Refines (Sum.inl (α := ι)) N M ∧
        ∀ u y C, AllBefore M C y →
          (Passes N u (Keeps N u (.inl y)) (old C) ↔ F u y C) := by
    intro rules
    have low : ∀ (C : ι → Prop) y, AllBefore M (fun i => C i ∧ M.rank i < M.rank y) y :=
      fun C y i hi => hi.2
    obtain ⟨ν, V', N, ref, h⟩ := freedom M total bound two
      (fun u y C => F u y fun i => C i ∧ M.rank i < M.rank y)
      { keep := fun u y C hy p => by
          obtain ⟨d, b, ne⟩ := p
          exact rules.keep u y _ (low C y) (passes_mono M u _ (fun i hi => ⟨hi.1, hi.2.2⟩)
            (passes_before M u y hy b ne))
        up := fun u y C C' sub => rules.up u y _ _ (low C' y) fun i hi => ⟨sub i hi.1, hi.2⟩
        before := fun u y C => rules.up u y _ _ (low _ y) fun i hi => ⟨hi, hi.2⟩
        empty := fun u y f => rules.empty u y (rules.up u y _ _ nofun (fun i hi => hi.1) f) }
    refine ⟨ν, V', N, ref, fun u y C hC => ?_⟩
    have hy : ¬ old (ν := ν) C (.inl y) := fun ⟨i, hi, q⟩ =>
      Nat.lt_irrefl _ (Sum.inl.inj q ▸ hC i hi)
    refine (h u y (old C) hy).trans ⟨?_, ?_⟩
    · exact rules.up u y _ _ hC fun i ⟨⟨j, hj, q⟩, _⟩ => Sum.inl.inj q ▸ hj
    · exact rules.up u y _ _ (low _ y) fun i hi => ⟨⟨i, hi, rfl⟩, hC i hi⟩
  -- a refinement is a detailed model with blocks
  have blocks : ∀ {ν : Type} {V' : ν → Type} {N : Model U (ι ⊕ ν) (Sum.elim V V')},
      Refines (Sum.inl (α := ι)) N M → (∀ u y C, AllBefore M C y →
        (Passes N u (Keeps N u (.inl y)) (old C) ↔ F u y C)) →
      ∃ (κ : Type) (W : κ → Type) (N : Model U κ W) (S : ι → κ → Prop)
        (value : (i : ι) → ((k : κ) → W k) → V i), Abstracts N M S value ∧
        ∀ u y C, AllBefore M C y →
          (Passes N u (fun s => value y s = M.actual u y) (counterpart S C) ↔ F u y C) := by
    intro ν V' N ref h
    refine ⟨ι ⊕ ν, Sum.elim V V', N, fun i k => .inl i = k, fun i s => s (.inl i),
      (refines_iff_abstracts (W := Sum.elim V V') inl_inj context).mp ref, fun u y C hC => ?_⟩
    refine Iff.trans ⟨fun ⟨d, b, ne⟩ => ⟨d, b, fun q => ne (q.trans (ref.actual u y))⟩,
      fun ⟨d, b, ne⟩ => ⟨d, b, fun q => ne (q.trans (ref.actual u y).symm)⟩⟩ (h u y C hC)
  -- a detailed model with blocks obeys the rules
  have obey : (∃ (κ : Type) (W : κ → Type) (N : Model U κ W) (S : ι → κ → Prop)
      (value : (i : ι) → ((k : κ) → W k) → V i), Abstracts N M S value ∧
        ∀ u y C, AllBefore M C y →
          (Passes N u (fun s => value y s = M.actual u y) (counterpart S C) ↔ F u y C)) →
      FamilyRules M F := by
    rintro ⟨κ, W, N, S, value, abs, h⟩
    refine ⟨fun u y C hC p => (h u y C hC).mp (abs.passes u C y p), fun u y C C' hC sub f => ?_,
      fun u y f => ?_⟩
    · exact (h u y C' hC).mp (passes_mono N u _ (fun k ⟨i, hi, hk⟩ => ⟨i, sub i hi, hk⟩)
        ((h u y C fun i hi => hC i (sub i hi)).mpr f))
    · exact passes_empty N u _ (abs.actual u y) (passes_mono N u _ (fun k ⟨_, hi, _⟩ => hi)
        ((h u y _ nofun).mpr f))
  exact ⟨⟨build, fun ⟨_, _, _, ref, h⟩ => obey (blocks ref h)⟩,
    fun rules => (build rules).elim fun _ ⟨_, _, ref, h⟩ => blocks ref h, obey⟩

end

/-! ## Causes can vanish in the older versions -/

/-- **In the older versions causes can vanish.** In the lamp with two switches, the switch `a` is
a cause of the light in the original and in the updated version. One added variable refines
the lamp, and then no part of the counterpart of `a` is a cause of the light in any version. -/
theorem older_causes_vanish {U : Type} :
    ∃ N : Model U (Lamp ⊕ Unit) (Sum.elim (fun _ => Bool) fun _ => Bool),
      Refines (Sum.inl (α := Lamp)) N lamp ∧ ∀ u,
        Version.original.Cause (lamp (U := U)) u (fun k => k = .a) .lit ∧
        Version.updated.Cause (lamp (U := U)) u (fun k => k = .a) .lit ∧
        ∀ (v : Version) (G : Lamp ⊕ Unit → Prop),
          (∀ k, G k → counterpart (fun i k => Sum.inl i = k) (fun i => i = Lamp.a) k) →
          ¬ v.Cause N u G (.inl .lit) := by
  obtain ⟨N, ref, h⟩ := one_variable_clears (lamp (U := U)) (x := .a) (y := .lit) (by decide)
  refine ⟨N, ref, fun u => ?_⟩
  obtain ⟨yes, no⟩ := lamp_verdicts u
  have single := fun v : Version => Version.single (v := v) (N := lamp (U := U)) (u := u)
    (show Lamp.a ≠ .lit by decide)
  refine ⟨(single .original).mpr (original_of_updated yes.2.1), yes, fun v G part c => ?_⟩
  have only : ∀ k, G k → k = .inl .a := fun k hk => by
    obtain ⟨i, rfl, q⟩ := part k hk
    exact q.symm
  obtain ⟨k, hk, _⟩ := Version.member c.2.1 c.1
  have : G = fun k => k = .inl .a := by
    funext j
    exact propext ⟨only j, fun q => (q.trans (only k hk).symm) ▸ hk⟩
  rw [this] at c
  exact no ((single .modified).mpr ((h v u).mp c))

end WhichStep.Structural
