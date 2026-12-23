module

public import WhichStep.Structural.CauseFamilies
public import WhichStep.Structural.Ness
public import WhichStep.Structural.ProductiveSharp
public import WhichStep.Structural.SameVerdict

/-! # Examples on the range of verdicts

* `third_switch`: a switch that is connected to nothing becomes a cause of the light.
* `four_families`: the two switches of the lamp have four possible families of passing groups.
* `older_causes_lost`: a cause under one of the two older versions can be lost.
* `loader_later_versions`: in the loader story, the two later versions blame the third soldier
  only.
* `one_backup`: a cause with one backup, and the same story without the backup.
* `many_copies`: with infinitely many copies, a but-for cause is no NESS cause.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

section

variable {U : Type}

/-! ## The third switch -/

/-- The variables of the lamp with three switches and the added variable `held`. -/
inductive SwitchesHeld | a | b | idle | held | lit
  deriving DecidableEq

/-- The added variable `held` is on if the third switch is off. The lamp is lit if `a` or `b` is
on, and also the third switch or `held`. -/
def threeSwitchesHeld : Model U SwitchesHeld (fun _ => Bool) where
  rank | .a => 0 | .b => 0 | .idle => 0 | .held => 1 | .lit => 2
  eqn _ i x := match i with
    | .a => true
    | .b => true
    | .idle => true
    | .held => !(x .idle (by decide))
    | .lit => (x .a (by decide) || x .b (by decide)) &&
        (x .idle (by decide) || x .held (by decide))

/-- Every variable keeps its name. -/
def Switches.inHeld : Switches → SwitchesHeld
  | .a => .a | .b => .b | .idle => .idle | .lit => .lit

/-- **The third switch.** The third switch is connected to nothing. It is a bystander for the
light, and none of the three versions blames it. The model with the added variable `held` is a
refinement. In it, the third switch alone is a cause of the light in all three versions: keep
`held` off and turn the switch off. -/
theorem third_switch (u : U) :
    Bystander (threeSwitches (U := U)) u .idle .lit ∧
    (∀ v : Version, ¬ v.Blames (threeSwitches (U := U)) u .idle .lit) ∧
    Refines (W := fun _ => Bool) Switches.inHeld (threeSwitchesHeld (U := U)) threeSwitches ∧
    ∀ v : Version, v.Cause (threeSwitchesHeld (U := U)) u (fun k => k = .idle) .lit := by
  have idle : Bystander (threeSwitches (U := U)) u .idle .lit := by
    intro d d' same
    have a : (threeSwitches (U := U)).solve u d .a = (threeSwitches (U := U)).solve u d' .a := by
      rw [Model.solve, Model.solve, same .a (by decide)]
      rfl
    have b : (threeSwitches (U := U)).solve u d .b = (threeSwitches (U := U)).solve u d' .b := by
      rw [Model.solve, Model.solve, same .b (by decide)]
      rfl
    cases h : d' .lit with
    | some v => rw [Model.solve_set _ ((same .lit (by decide)).trans h), Model.solve_set _ h]
    | none =>
      rw [threeSwitches_lit u d ((same .lit (by decide)).trans h), threeSwitches_lit u d' h, a, b]
  refine ⟨idle, fun v => Version.spares idle, ?_, fun v => ?_⟩
  · refine refines_of_equations (fun u D new i free => (Model.solve_free _ free).trans ?_)
    have h : D .held = none := new _ (by intro i; cases i <;> exact nofun)
    cases i with
    | lit =>
      show (((threeSwitchesHeld (U := U)).solve u D .a ||
          (threeSwitchesHeld (U := U)).solve u D .b) &&
        ((threeSwitchesHeld (U := U)).solve u D .idle ||
          (threeSwitchesHeld (U := U)).solve u D .held)) =
        ((threeSwitchesHeld (U := U)).solve u D .a || (threeSwitchesHeld (U := U)).solve u D .b)
      rw [Model.solve_free _ h]
      show (_ && ((threeSwitchesHeld (U := U)).solve u D .idle ||
        !(threeSwitchesHeld (U := U)).solve u D .idle)) = _
      rw [Bool.or_not_self, Bool.and_true]
    | _ => rfl
  · exact cause_of_states (by decide)
      (fun | .idle => some false | .held => some false | _ => none)
      (fun | .a => true | .b => true | _ => false) (fun | .held => false | _ => true)
      (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
      (by intro i; cases i <;> simp) (by decide) v

/-! ## Four families for the lamp -/

/-- The passing groups of two switches `a` and `b` for the outcome `y`. The two pass together, and
the empty group does not pass. The switch `a` passes alone exactly if `p` holds, and `b` passes
alone exactly if `q` holds. -/
structure TwoSwitches {κ : Type} {W : κ → Type} (N : Model U κ W) (u : U) (a b y : κ)
    (p q : Prop) : Prop where
  /-- The two switches pass together. -/
  both : Passes N u (Keeps N u y) (fun k => k = a ∨ k = b)
  /-- The empty group does not pass. -/
  nobody : ¬ Passes N u (Keeps N u y) (fun _ => False)
  /-- When `a` passes alone. -/
  first : Passes N u (Keeps N u y) (fun k => k = a) ↔ p
  /-- When `b` passes alone. -/
  second : Passes N u (Keeps N u y) (fun k => k = b) ↔ q

/-- If one of the two switches passes alone, then the two pass together. -/
theorem TwoSwitches.of_one {κ : Type} {W : κ → Type} {N : Model U κ W} {u : U} {a b y : κ}
    {p q : Prop} (first : Passes N u (Keeps N u y) (fun k => k = a) ↔ p)
    (second : Passes N u (Keeps N u y) (fun k => k = b) ↔ q) (one : p ∨ q) :
    TwoSwitches N u a b y p q where
  both := one.elim (fun h => passes_mono N u _ (fun _ => .inl) (first.mpr h))
    (fun h => passes_mono N u _ (fun _ => .inr) (second.mpr h))
  nobody := passes_empty N u _ rfl
  first := first
  second := second

/-- **Four families for the lamp.** In the lamp with two switches, only the two together pass for
the light. In the first description `a` also passes alone, in the second one `b` does, and in the
full log both do. Every refinement of the lamp has one of these four families of passing groups
of switches. -/
theorem four_families (u : U) :
    TwoSwitches (lamp (U := U)) u .a .b .lit False False ∧
    TwoSwitches (lampFirst (U := U)) u .a .b .lit True False ∧
    TwoSwitches (lampSecond (U := U)) u .a .b .lit False True ∧
    TwoSwitches (lampThree (U := U)) u .a .b .lit True True ∧
    ∀ (ν : Type) (V' : ν → Type) (N : Model U (Lamp ⊕ ν) (Sum.elim (fun _ => Bool) V')),
      Refines (Sum.inl (α := Lamp)) N lamp →
        ∃ p q : Prop, TwoSwitches N u (.inl .a) (.inl .b) (.inl .lit) p q := by
  obtain ⟨⟨a₁, b₁⟩, ⟨b₂, a₂⟩, ⟨a₃, b₃⟩, _⟩ := lamp_textbook .modified u
  have pair : Passes (lamp (U := U)) u (Keeps lamp u .lit) (fun k => k = .a ∨ k = .b) :=
    (lamp_passes u (by decide)).mpr ⟨.inl rfl, .inr rfl⟩
  refine ⟨⟨pair, passes_empty _ u _ rfl, iff_false_intro fun p => ?_, iff_false_intro fun p => ?_⟩,
    .of_one (iff_true_intro a₁.2.1) (iff_false_intro fun p => ?_) (.inl trivial),
    .of_one (iff_false_intro fun p => ?_) (iff_true_intro b₂.2.1) (.inr trivial),
    .of_one (iff_true_intro a₃.2.1) (iff_true_intro b₃.2.1) (.inl trivial),
    fun ν V' N ref => ⟨_, _, ?_, passes_empty N u _ rfl, Iff.rfl, Iff.rfl⟩⟩
  · exact absurd ((lamp_passes u (by decide)).mp p).2 (by decide)
  · exact absurd ((lamp_passes u (by decide)).mp p).1 (by decide)
  · exact b₁ ⟨_, (Version.single (by decide)).mpr p, rfl⟩
  · exact a₂ ⟨_, (Version.single (by decide)).mpr p, rfl⟩
  · refine passes_mono N u _ ?_ (passes_persists (W := Sum.elim (fun _ => Bool) V')
      (e := Sum.inl (α := Lamp)) inl_inj N lamp ref u .lit _ pair)
    rintro k ⟨i, h, rfl⟩
    exact h.imp (congrArg _) (congrArg _)

/-! ## Causes under the older versions can be lost -/

/-- **A cause under an older version can be lost.** In the original and in the updated version,
each switch alone is a cause of the light in the lamp with two switches. This lemma says so for
`a`. After one variable is added, no part of the group `{a}` is a cause. -/
theorem older_causes_lost (u : U) {v : Version} (later : v ≠ .modified) :
    v.Cause (lamp (U := U)) u (fun k => k = .a) .lit ∧
    ∃ N : Model U (Lamp ⊕ Unit) (Sum.elim (fun _ => Bool) (fun _ => Bool)),
      Refines (Sum.inl (α := Lamp)) N lamp ∧
        ∀ C : Lamp ⊕ Unit → Prop, (∀ k, C k → k = .inl .a) → ¬ v.Cause N u C (.inl .lit) := by
  obtain ⟨updated, modified⟩ := lamp_verdicts (U := U) u
  constructor
  · cases v with
    | original => exact (Version.single (by decide)).mpr (original_of_updated updated.2.1)
    | updated => exact updated
    | modified => exact absurd rfl later
  · obtain ⟨N, ref, h⟩ := one_variable_clears (lamp (U := U)) (x := .a) (y := .lit) (by decide)
    refine ⟨N, ref, fun C sub c => modified ((Version.single (by decide)).mpr ((h v u).mp ?_))⟩
    obtain ⟨k, hk, _⟩ := Version.member c.2.1 c.1
    have : C = fun k => k = .inl .a := by
      funext j
      exact propext ⟨sub j, fun q => by rw [q, ← sub k hk]; exact hk⟩
    exact this ▸ c

/-! ## The loader -/

/-- **The two later versions blame the third soldier only.** -/
theorem loader_later_versions (u : U) {v : Version} (later : v ≠ .original) (i : Loader) :
    v.Blames (loader (U := U)) u i .d ↔ i = .c := by
  constructor
  · rintro ⟨G, g, hi⟩
    have p : Version.updated.Passes (loader (U := U)) u G .d := by
      cases v with
      | original => exact absurd rfl later
      | updated => exact g.2.1
      | modified => exact updated_of_modified g.2.1
    have hc : G .c := Classical.byContradiction fun hc => loader_needs_c u hc g.1 p
    rw [g.alone hc (loader_c v u)] at hi
    exact hi
  · rintro rfl
    exact ⟨_, (Version.single (by decide)).mpr (loader_c v u), rfl⟩

/-! ## A cause with one backup -/

/-- The variables of a story with one backup. -/
inductive OneBackup | s | b | y
  deriving DecidableEq

/-- `s` is on. The backup `b` is on if `s` is off. `y` is on if `s` or `b` is on. -/
def oneBackup : Model U OneBackup (fun _ => Bool) where
  rank | .s => 0 | .b => 1 | .y => 2
  eqn _ i x := match i with
    | .s => true
    | .b => !(x .s (by decide))
    | .y => x .s (by decide) || x .b (by decide)

/-- **A cause with one backup, and its projection.** In all three versions `s` is a cause of `y`.
The full story refines the model with only `s` and `y`. Every rule that spares bystanders gives
`s` the verdict of a bystander there. So if it blames `s` in the full story, its verdict
changes. -/
theorem one_backup (u : U) :
    (∀ v : Version, v.Cause (oneBackup (U := U)) u (fun k => k = .s) .y) ∧
    Refines Subtype.val (oneBackup (U := U)) (pairModel oneBackup .s .y) ∧
    ∀ {β : Type} {zero : β} (Δ : Rule U β), SparesBystanders zero Δ →
      Δ _ _ (pairModel oneBackup .s .y) u (fun k => k = ⟨.s, .inl rfl⟩) ⟨.y, .inr rfl⟩ = zero := by
  refine ⟨fun v => ?_, pair_refines _ _ _, fun Δ sp =>
    (verdict_flips Δ sp oneBackup u (by decide) ?_).2⟩
  · exact cause_of_states (by decide)
      (fun | .s => some false | .b => some false | _ => none) (fun _ => false)
      (fun | .b => false | _ => true) (by intro i; cases i <;> rfl)
      (by intro i; cases i <;> rfl) (by intro i; cases i <;> simp) (by decide) v
  · -- whatever is done to `s`, `y` stays on
    have on : ∀ d : Act (fun _ : OneBackup => Bool), d .b = none → d .y = none →
        (oneBackup (U := U)).solve u d .y = true := by
      intro d hb hy
      rw [Model.solve_free _ hy]
      show ((oneBackup (U := U)).solve u d .s || (oneBackup (U := U)).solve u d .b) = true
      rw [Model.solve_free _ hb]
      exact Bool.or_not_self _
    rintro ⟨d, off, ne⟩
    exact ne ((on d (off _ (by decide)) (off _ (by decide))).trans (on _ rfl rfl).symm)

end

/-! ## Infinitely many copies -/

/-- `x` is off, and `y` reads it through infinitely many copies. `y` is off exactly if infinitely
many copies are off. -/
noncomputable def manyCopies : Model Unit (Pair ⊕ Nat) (fun _ => Bool) where
  rank | .inl .x => 0 | .inr _ => 1 | .inl .y => 2
  eqn _ i s := match i with
    | .inl .x => false
    | .inr _ => s (.inl .x) Nat.zero_lt_one
    | .inl .y => decide (¬ ∀ m, ∃ n, m ≤ n ∧ s (.inr n) (Nat.lt_succ_self 1) = false)

/-- The equation of `y`. -/
theorem manyCopies_y (s : Pair ⊕ Nat → Bool) :
    manyCopies.eqn () (.inl .y) (fun k _ => s k) = false ↔
      ∀ m, ∃ n, m ≤ n ∧ s (.inr n) = false := by
  show decide (¬ ∀ m, ∃ n, m ≤ n ∧ s (.inr n) = false) = false ↔ _
  rw [decide_eq_false_iff_not, Classical.not_not]

/-- In the actual state everything is off. -/
theorem manyCopies_actual (k : Pair ⊕ Nat) : manyCopies.actual () k = false := by
  have x : manyCopies.actual () (.inl .x) = false := manyCopies.solve_free rfl
  have copies : ∀ n, manyCopies.actual () (.inr n) = false := fun n =>
    (manyCopies.solve_free rfl).trans x
  rcases k with (_ | _) | n
  · exact x
  · exact (manyCopies.solve_free rfl).trans
      ((manyCopies_y _).mpr fun m => ⟨m, Nat.le_refl _, copies m⟩)
  · exact copies n

/-- As long as only `x` and `y` are set, all copies agree with `x`. So `y` copies `x`. -/
theorem manyCopies_refines :
    Refines (W := fun _ => Bool) (Sum.inl (α := Pair)) manyCopies copyPair := by
  refine refines_of_equations (fun _ D new i free => (Model.solve_free _ free).trans ?_)
  cases i with
  | x => rfl
  | y =>
    show manyCopies.eqn () (.inl .y) (fun k _ => manyCopies.solve () D k) =
      manyCopies.solve () D (.inl .x)
    have copies : ∀ n, manyCopies.solve () D (.inr n) = manyCopies.solve () D (.inl .x) :=
      fun n => manyCopies.solve_free (new _ (fun _ => inl_ne_inr))
    cases h : manyCopies.solve () D (.inl .x) with
    | false => exact (manyCopies_y _).mpr fun m => ⟨m, Nat.le_refl _, (copies m).trans h⟩
    | true =>
      refine (Bool.eq_false_or_eq_true _).resolve_right (fun q => ?_)
      obtain ⟨n, _, hn⟩ := (manyCopies_y _).mp q 0
      exact nomatch h.symm.trans ((copies n).symm.trans hn)

/-- **A set suffices for `y` exactly if it contains infinitely many copies.** -/
theorem manyCopies_suffices (S : Pair ⊕ Nat → Prop) :
    Suffices manyCopies () S (.inl .y) ↔ ∀ m, ∃ n, m ≤ n ∧ S (.inr n) := by
  constructor
  · intro suf m
    refine Classical.byContradiction fun nobody => ?_
    -- switch on all copies from number `m` on
    let s : Pair ⊕ Nat → Bool := fun k => match k with
      | .inl _ => false
      | .inr n => decide (m ≤ n)
    have q : manyCopies.eqn () (.inl .y) (fun k _ => s k) = false := by
      refine (suf s fun k hk => ?_).trans (manyCopies_actual _)
      rw [manyCopies_actual]
      rcases k with i | n
      · rfl
      · exact decide_eq_false (fun l => nobody ⟨n, l, hk⟩)
    obtain ⟨n, l, hn⟩ := (manyCopies_y s).mp q m
    exact of_decide_eq_false hn l
  · intro many s hs
    rw [manyCopies_actual]
    refine (manyCopies_y s).mpr fun m => ?_
    obtain ⟨n, l, hn⟩ := many m
    exact ⟨n, l, (hs _ hn).trans (manyCopies_actual _)⟩

/-- **A but-for cause that is no NESS cause.** The model with infinitely many copies refines
`copyPair`, in which `y` copies `x`. A set suffices for `y` exactly if it contains infinitely many
copies. Changing `x` alone changes `y`. But `y` has no NESS cause at all, since a set that
suffices for `y` still does so without any one of its members. -/
theorem many_copies :
    Refines (W := fun _ => Bool) (Sum.inl (α := Pair)) manyCopies copyPair ∧
    (∀ S : Pair ⊕ Nat → Prop,
      Suffices manyCopies () S (.inl .y) ↔ ∀ m, ∃ n, m ≤ n ∧ S (.inr n)) ∧
    CanChange manyCopies () (fun k => k = .inl .x) (.inl .y) ∧
    ∀ k, ¬ Ness manyCopies () k (.inl .y) := by
  refine ⟨manyCopies_refines, manyCopies_suffices, ⟨setOne (.inl .x) true, fun k hk =>
    also_other _ _ hk, fun q => ?_⟩, fun k h => ?_⟩
  · have on : manyCopies.solve () (setOne (.inl .x) true) (.inl .y) = true :=
      (manyCopies_refines.setOne inl_inj () .x true .y).trans copyPair_on
    exact nomatch on.symm.trans (q.trans (manyCopies_actual _))
  · have direct : ∀ k, ¬ DirectNess manyCopies () k (.inl .y) := by
      rintro k ⟨S, _, suf, need⟩
      refine need ((manyCopies_suffices _).mpr fun m => ?_)
      by_cases copy : ∃ n, k = .inr n
      · obtain ⟨n₀, rfl⟩ := copy
        obtain ⟨n, l, hn⟩ := (manyCopies_suffices S).mp suf (m + n₀ + 1)
        exact ⟨n, by omega, hn, fun q => by have := Sum.inr.inj q; omega⟩
      · obtain ⟨n, l, hn⟩ := (manyCopies_suffices S).mp suf m
        exact ⟨n, l, hn, fun q => copy ⟨n, q.symm⟩⟩
    replace h : Relation.TransGen (DirectNess manyCopies ()) k (.inl .y) := h
    cases h with
    | single h => exact direct _ h
    | tail _ h => exact direct _ h

end WhichStep.Structural
