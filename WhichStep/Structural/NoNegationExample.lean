module

public import WhichStep.Structural.NoNegationRange

/-! # Models without negation: the examples

This file proves `BystanderIsBlamed`, `LampWithoutNegation`, `LoaderWithoutNegation` and
`ThreeValuesClear`. The lamp and the loader use the results about all models without negation.
The other examples are computed.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-- An inequality between two ranks of an example can be checked by computing them. -/
theorem rank_lt {m n : Nat} (h : Nat.ble (m + 1) n = true := by rfl) : m < n :=
  Nat.le_of_ble_eq_true h

/-! ## A bystander is blamed -/

section

variable {U : Type} {u : U}

/-- The equation of the added variable `g`. -/
theorem twoWires_g {d : Act (fun _ : Lamp ⊕ Unit => Bool)} (h : d (.inr ()) = none) :
    (twoWires (U := U)).solve u d (.inr ()) = (twoWires (U := U)).solve u d (.inl .a) :=
  Model.solve_free _ h

/-- The equation of the light. -/
theorem twoWires_lit {d : Act (fun _ : Lamp ⊕ Unit => Bool)} (h : d (.inl .lit) = none) :
    (twoWires (U := U)).solve u d (.inl .lit) = ((twoWires (U := U)).solve u d (.inr ()) ||
      ((twoWires (U := U)).solve u d (.inl .a) && (twoWires (U := U)).solve u d (.inl .b))) :=
  Model.solve_free _ h

/-- Everything is on. -/
theorem twoWires_actual (u : U) :
    (twoWires (U := U)).actual u (.inl .a) = true ∧ (twoWires (U := U)).actual u (.inl .b) = true ∧
      (twoWires (U := U)).actual u (.inr ()) = true ∧
        (twoWires (U := U)).actual u (.inl .lit) = true := by
  have a : (twoWires (U := U)).actual u (.inl .a) = true := Model.solve_free _ rfl
  have b : (twoWires (U := U)).actual u (.inl .b) = true := Model.solve_free _ rfl
  have g : (twoWires (U := U)).actual u (.inr ()) = true := (twoWires_g rfl).trans a
  refine ⟨a, b, g, (twoWires_lit rfl).trans ?_⟩
  rw [show (twoWires (U := U)).solve u (fun _ => none) (.inr ()) = true from g]
  rfl

/-- The model of the lamp in which only `a` works is without negation. -/
theorem oneWire_noNegation : NoNegation (oneWire (U := U)) := by
  refine ⟨⟨[.a, .b, .lit], fun k => by cases k <;> decide⟩, fun u k a b le => ?_⟩
  cases k with
  | a => exact fun _ => rfl
  | b => exact fun _ => rfl
  | lit => exact le .a rank_lt

/-- An OR of two values, the second of which is an AND, is increasing. -/
theorem or_and_mono : ∀ x y z x' y' z' : Bool, (x = true → x' = true) → (y = true → y' = true) →
    (z = true → z' = true) → (x || (y && z)) = true → (x' || (y' && z')) = true := by decide

/-- The model with the added variable `g` is without negation. -/
theorem twoWires_noNegation : NoNegation (twoWires (U := U)) := by
  refine ⟨⟨[.inl .a, .inl .b, .inr (), .inl .lit], fun k => by
    rcases k with k | k <;> cases k <;> decide⟩, fun u k a b le => ?_⟩
  match k with
  | .inl .a => exact fun _ => rfl
  | .inl .b => exact fun _ => rfl
  | .inr () => exact le (.inl .a) rank_lt
  | .inl .lit =>
    exact or_and_mono _ _ _ _ _ _ (le (.inr ()) rank_lt) (le (.inl .a) rank_lt)
      (le (.inl .b) rank_lt)

/-- The model with the added variable `g` is a refinement. -/
theorem twoWires_refines :
    Refines (W := fun _ => Bool) Sum.inl twoWires (oneWire (U := U)) := by
  have absorb : ∀ a b : Bool, (a || (a && b)) = a := by decide
  refine refines_of_equations (W := fun _ => Bool) fun u D new i free => ?_
  cases i with
  | a => exact Model.solve_free _ free
  | b => exact Model.solve_free _ free
  | lit =>
    rw [twoWires_lit free, twoWires_g (new (.inr ()) fun _ => nofun)]
    exact absorb _ _

/-- If `g` is off, then the light depends on `b`. -/
theorem twoWires_b (u : U) :
    Decides (twoWires (U := U)) u (fun k => k = .inr ()) (.inl .b) (.inl .lit) := by
  obtain ⟨_, _, _, lit⟩ := twoWires_actual u
  refine ⟨nofun, nofun, nofun, ?_, ?_⟩
  · rw [lit, twoWires_lit (allTo_out (G := fun k => k = .inr ()) nofun),
      show (twoWires (U := U)).solve u _ (.inl .a) = true from
        Model.solve_free _ (allTo_out (G := fun k => k = .inr ()) nofun),
      show (twoWires (U := U)).solve u _ (.inl .b) = true from
        Model.solve_free _ (allTo_out (G := fun k => k = .inr ()) nofun)]
    exact Bool.or_true _
  · let G : Lamp ⊕ Unit → Prop := fun k => k = .inr () ∨ k = .inl .b
    show (twoWires (U := U)).solve u (allTo G _) _ ≠ _
    rw [lit, twoWires_lit (allTo_out (G := G) (by simp [G])),
      Model.solve_set _ (allTo_in (G := G) (k := .inr ()) (.inl rfl)),
      Model.solve_set _ (allTo_in (G := G) (k := .inl .b) (.inr rfl))]
    simp

/-- If `b` is off, then the light depends on `g`. -/
theorem twoWires_other (u : U) :
    Decides (twoWires (U := U)) u (fun k => k = .inl .b) (.inr ()) (.inl .lit) := by
  obtain ⟨_, _, _, lit⟩ := twoWires_actual u
  refine ⟨nofun, by simp, nofun, ?_, ?_⟩
  · let G : Lamp ⊕ Unit → Prop := fun k => k = .inl .b
    show (twoWires (U := U)).solve u (allTo G _) _ = _
    rw [lit, twoWires_lit (allTo_out (G := G) (by simp [G])),
      twoWires_g (allTo_out (G := G) (by simp [G])),
      show (twoWires (U := U)).solve u _ (.inl .a) = true from
        Model.solve_free _ (allTo_out (G := G) (by simp [G]))]
    rfl
  · let G : Lamp ⊕ Unit → Prop := fun k => k = .inl .b ∨ k = .inr ()
    show (twoWires (U := U)).solve u (allTo G _) _ ≠ _
    rw [lit, twoWires_lit (allTo_out (G := G) (by simp [G])),
      Model.solve_set _ (allTo_in (G := G) (k := .inr ()) (.inr rfl)),
      Model.solve_set _ (allTo_in (G := G) (k := .inl .b) (.inl rfl))]
    simp

end

/-- **A cause with two members.** Suppose that `x` decides about `y` when `g` is out of the
way, and that `g` does when `x` is out of the way. Then `x` and `g` together are a cause of `y`
in the modified version. -/
theorem pair_cause {U κ : Type} {N : Model U κ (fun _ => Bool)} {u : U} {x g y : κ}
    (inc : Increasing N) (h : Decides N u (fun k => k = g) x y)
    (h' : Decides N u (fun k => k = x) g y) :
    Version.modified.Cause N u (fun k => k = x ∨ k = g) y := by
  refine ⟨fun q => q.elim (fun q => h.ne q.symm) (fun q => h'.ne q.symm), ?_, ?_⟩
  · refine ⟨_, fun k => ?_, h'.changes⟩
    by_cases q : k = x ∨ k = g
    · exact .inl q
    · exact .inr (.inl (allTo_out (G := fun k => k = x ∨ k = g) q))
  · intro D sub pass k hk
    refine Classical.byContradiction fun no => inc.all_other pass ?_
    rcases hk with q | q
    · exact inc.allTo_mono (fun j hj => (sub j hj).resolve_left fun r => no (q ▸ r ▸ hj)) h.keeps
    · exact inc.allTo_mono (fun j hj => (sub j hj).resolve_right fun r => no (q ▸ r ▸ hj)) h'.keeps

/-- **A bystander is blamed.** -/
theorem bystander_is_blamed : BystanderIsBlamed := by
  intro U u
  have unread : ∀ k, ¬ Reads (oneWire (U := U)) u k .b := by
    rintro k ⟨a, a', same, ne⟩
    cases k with
    | a => exact ne rfl
    | b => exact ne rfl
    | lit => exact ne (same .a rank_lt (by decide))
  refine ⟨⟨oneWire_noNegation, twoWires_noNegation, twoWires_refines⟩, ⟨unread, fun t => ?_⟩,
    fun v older => ?_, pair_cause twoWires_noNegation.increasing (twoWires_b u) (twoWires_other u),
    (twoWires_b u).ness twoWires_noNegation⟩
  · cases t with
    | ness =>
      intro h
      obtain ⟨v, first, _⟩ := Ness.first h
      exact unread v first.reads
    | version v =>
      refine Version.spares fun d d' same => ?_
      cases h : d .lit with
      | some b => rw [Model.solve_set _ h, Model.solve_set _ ((same _ (by decide)).symm.trans h)]
      | none =>
        rw [Model.solve_free _ h, Model.solve_free _ ((same _ (by decide)).symm.trans h)]
        show (oneWire (U := U)).solve u d .a = (oneWire (U := U)).solve u d' .a
        rw [Model.solve, Model.solve, same .a (by decide)]
        rfl
  · have ne : (Sum.inl .b : Lamp ⊕ Unit) ≠ .inl .lit := nofun
    exact (Version.single ne).mpr
      (v.passes_iff.mpr ⟨_, (twoWires_b u).accepts twoWires_noNegation.increasing older⟩)

/-! ## The lamp -/

section

variable {U : Type} {u : U}

/-- The model of the lamp is without negation. -/
theorem lamp_noNegation : NoNegation (lamp (U := U)) := by
  have mono : ∀ x y x' y' : Bool, (x = true → x' = true) → (y = true → y' = true) →
      (x || y) = true → (x' || y') = true := by decide
  refine ⟨⟨[.a, .b, .lit], fun k => by cases k <;> decide⟩, fun u k a b le => ?_⟩
  cases k with
  | a => exact fun _ => rfl
  | b => exact fun _ => rfl
  | lit => exact mono _ _ _ _ (le .a rank_lt) (le .b rank_lt)

/-- The switches are inputs. -/
theorem lamp_inputs : OnlyInputs (lamp (U := U)) .lit := by
  rintro u i hi j ⟨a, a', _, ne⟩
  cases i with
  | a => exact ne rfl
  | b => exact ne rfl
  | lit => exact hi rfl

/-- Each switch alone is just enough for the light. -/
theorem lamp_just (u : U) {s : Lamp} (hs : s ≠ .lit) :
    JustEnough (lamp (U := U)) u .lit (fun i => i = s) := by
  refine ⟨fun i _ => by rw [lamp_actual, lamp_actual], fun t ht => ?_, fun i hi =>
    ⟨fun _ => false, fun j hj ne => absurd (hj.trans hi.symm) ne, ?_⟩⟩
  · have on : t s = true := (ht s rfl).trans (lamp_actual u s)
    rw [lamp_actual]
    show (t .a || t .b) = true
    cases s with
    | a => rw [on]; rfl
    | b => rw [on]; exact Bool.or_true _
    | lit => exact absurd rfl hs
  · rw [lamp_actual]
    exact Bool.noConfusion

/-- **The lamp.** -/
theorem lamp_without_negation : LampWithoutNegation := fun _ _ u _ neg ref t _ hs =>
  ness_cause_blamed lamp_noNegation lamp_inputs neg inl_inj ref ((lamp_just u hs).direct rfl).ness t

end

/-! ## The loader -/

section

variable {U : Type} {u : U}

/-- The model of the loader story is without negation. -/
theorem loader_noNegation : NoNegation (loader (U := U)) := by
  have mono : ∀ x y z x' y' z' : Bool, (x = true → x' = true) → (y = true → y' = true) →
      (z = true → z' = true) → (x && y || z) = true → (x' && y' || z') = true := by decide
  refine ⟨⟨[.a, .b, .c, .d], fun k => by cases k <;> decide⟩, fun u k a b le => ?_⟩
  cases k with
  | a => exact fun _ => rfl
  | b => exact fun q => q
  | c => exact fun _ => rfl
  | d => exact mono _ _ _ _ _ _ (le .a rank_lt) (le .b rank_lt) (le .c rank_lt)

/-- The soldiers are inputs. -/
theorem loader_inputs : OnlyInputs (loader (U := U)) .d := by
  rintro u i hi j ⟨a, a', _, ne⟩
  cases i with
  | a => exact ne rfl
  | b => exact ne rfl
  | c => exact ne rfl
  | d => exact hi rfl

/-- The third soldier alone is just enough for the death. -/
theorem loader_just (u : U) : JustEnough (loader (U := U)) u .d (fun i => i = .c) := by
  obtain ⟨_, _, c, d⟩ := loader_actual u
  refine ⟨fun i hi => by rw [hi, c, d], fun t ht => ?_, fun i hi =>
    ⟨fun _ => false, fun j hj ne => absurd (hj.trans hi.symm) ne, ?_⟩⟩
  · rw [d]
    show (t .a && t .b || t .c) = true
    rw [show t .c = true from (ht .c rfl).trans c]
    exact Bool.or_true _
  · rw [d]
    exact Bool.noConfusion

/-- The model with the pair is without negation. -/
theorem loaderPair_noNegation : NoNegation (loaderPair (U := U)) := by
  have and : ∀ x y x' y' : Bool, (x = true → x' = true) → (y = true → y' = true) →
      (x && y) = true → (x' && y') = true := by decide
  have or : ∀ x y x' y' : Bool, (x = true → x' = true) → (y = true → y' = true) →
      (x || y) = true → (x' || y') = true := by decide
  refine ⟨⟨[.inl .a, .inl .b, .inl .c, .inr (), .inl .d], fun k => by
    rcases k with k | k <;> cases k <;> decide⟩, fun u k a b le => ?_⟩
  match k with
  | .inl .a => exact fun _ => rfl
  | .inl .b => exact fun q => q
  | .inl .c => exact fun _ => rfl
  | .inr () => exact and _ _ _ _ (le (.inl .a) rank_lt) (le (.inl .b) rank_lt)
  | .inl .d => exact or _ _ _ _ (le (.inl .c) rank_lt) (le (.inr ()) rank_lt)

/-- The equation of the pair. -/
theorem loaderPair_u {d : Act (fun _ : Loader ⊕ Unit => Bool)} (h : d (.inr ()) = none) :
    (loaderPair (U := U)).solve u d (.inr ()) = ((loaderPair (U := U)).solve u d (.inl .a) &&
      (loaderPair (U := U)).solve u d (.inl .b)) := Model.solve_free _ h

/-- The equation of the death. -/
theorem loaderPair_d {d : Act (fun _ : Loader ⊕ Unit => Bool)} (h : d (.inl .d) = none) :
    (loaderPair (U := U)).solve u d (.inl .d) = ((loaderPair (U := U)).solve u d (.inl .c) ||
      (loaderPair (U := U)).solve u d (.inr ())) := Model.solve_free _ h

/-- The model with the pair is a refinement. -/
theorem loaderPair_refines :
    Refines (W := fun _ => Bool) Sum.inl loaderPair (loader (U := U)) := by
  refine refines_of_equations (W := fun _ => Bool) fun u D new i free => ?_
  cases i with
  | a => exact Model.solve_free _ free
  | b => exact Model.solve_free _ free
  | c => exact Model.solve_free _ free
  | d =>
    rw [loaderPair_d free, loaderPair_u (new (.inr ()) fun _ => nofun)]
    exact Bool.or_comm _ _

/-- The pair hides the first soldier. -/
theorem loaderPair_screens (u : U) :
    Screens (loaderPair (U := U)) u (.inr ()) (.inl .a) (.inl .d) := by
  have d : (loaderPair (U := U)).actual u (.inl .d) = true :=
    (loaderPair_refines.actual u .d).trans (loader_actual u).2.2.2
  have a : (loaderPair (U := U)).actual u (.inl .a) = true := Model.solve_free _ rfl
  have free_a : ∀ d : Act (fun _ : Loader ⊕ Unit => Bool), d (.inl .a) = none →
      (loaderPair (U := U)).solve u d (.inl .a) = true := fun _ h => Model.solve_free _ h
  refine ⟨nofun, fun d h => (free_a d h).trans a.symm, ?_, ?_, fun d' free q => ?_⟩
  · rintro k ⟨a, a', same, ne⟩
    match k with
    | .inl .a => exact absurd rfl ne
    | .inl .b => exact absurd rfl ne
    | .inl .c => exact absurd rfl ne
    | .inr () => rfl
    | .inl .d =>
      refine absurd ?_ ne
      show (a (.inl .c) _ || a (.inr ()) _) = (a' (.inl .c) _ || a' (.inr ()) _)
      rw [same (.inl .c) rank_lt (by decide), same (.inr ()) rank_lt (by decide)]
  · rw [d, show (loaderPair (U := U)).actual u (.inr ()) = _ from loaderPair_u rfl,
      show (loaderPair (U := U)).solve u _ (.inl .b) = false from Model.solve_free _ rfl,
      Bool.and_false]
    decide
  · rw [d] at q ⊢
    rw [loaderPair_d free, q]
    exact Bool.or_true _

/-- The model with three added variables is without negation. -/
theorem loaderGates_noNegation : NoNegation (loaderGates (U := U)) := by
  have and : ∀ x y x' y' : Bool, (x = true → x' = true) → (y = true → y' = true) →
      (x && y) = true → (x' && y') = true := by decide
  have or : ∀ x y z x' y' z' : Bool, (x = true → x' = true) → (y = true → y' = true) →
      (z = true → z' = true) → (x || y || z) = true → (x' || y' || z') = true := by decide
  refine ⟨⟨[.inl .a, .inl .b, .inl .c, .inr 0, .inr 1, .inr 2, .inl .d], fun k => ?_⟩,
    fun u k a b le => ?_⟩
  · match k with
    | .inl .a | .inl .b | .inl .c | .inl .d | .inr 0 | .inr 1 | .inr 2 => simp
  · match k with
    | .inl .a => exact fun _ => rfl
    | .inl .b => exact fun q => q
    | .inl .c => exact fun _ => rfl
    | .inr 0 => exact le (.inl .c) rank_lt
    | .inr 1 => exact and _ _ _ _ (le (.inl .a) rank_lt) (le (.inl .b) rank_lt)
    | .inr 2 => exact and _ _ _ _ (le (.inl .a) rank_lt) (le (.inl .c) rank_lt)
    | .inl .d =>
      exact or _ _ _ _ _ _ (le (.inr 0) rank_lt) (le (.inr 1) rank_lt) (le (.inr 2) rank_lt)

/-- The equation of the death. -/
theorem loaderGates_d {d : Act (fun _ : Loader ⊕ Fin 3 => Bool)} (h : d (.inl .d) = none) :
    (loaderGates (U := U)).solve u d (.inl .d) = ((loaderGates (U := U)).solve u d (.inr 0) ||
      (loaderGates (U := U)).solve u d (.inr 1) || (loaderGates (U := U)).solve u d (.inr 2)) :=
  Model.solve_free _ h

/-- The equation of the variable `K`. -/
theorem loaderGates_k {d : Act (fun _ : Loader ⊕ Fin 3 => Bool)} (h : d (.inr 2) = none) :
    (loaderGates (U := U)).solve u d (.inr 2) = ((loaderGates (U := U)).solve u d (.inl .a) &&
      (loaderGates (U := U)).solve u d (.inl .c)) := Model.solve_free _ h

/-- The model with three added variables is a refinement. -/
theorem loaderGates_refines :
    Refines (W := fun _ => Bool) Sum.inl loaderGates (loader (U := U)) := by
  have gates : ∀ a b c : Bool, (c || (a && b) || (a && c)) = (a && b || c) := by decide
  refine refines_of_equations (W := fun _ => Bool) fun u D new i free => ?_
  cases i with
  | a => exact Model.solve_free _ free
  | b => exact Model.solve_free _ free
  | c => exact Model.solve_free _ free
  | d =>
    rw [loaderGates_d free, loaderGates_k (new (.inr 2) fun _ => nofun),
      Model.solve_free _ (new (.inr 0) fun _ => nofun),
      Model.solve_free _ (new (.inr 1) fun _ => nofun)]
    exact gates _ _ _

/-- If `T` and `U` are off, then the death depends on the first soldier. -/
theorem loaderGates_decides (u : U) :
    Decides (loaderGates (U := U)) u (fun k => k = .inr 0 ∨ k = .inr 1) (.inl .a) (.inl .d) := by
  have d : (loaderGates (U := U)).actual u (.inl .d) = true :=
    (loaderGates_refines.actual u .d).trans (loader_actual u).2.2.2
  refine ⟨by simp, by simp, nofun, ?_, ?_⟩
  · let G : Loader ⊕ Fin 3 → Prop := fun k => k = .inr 0 ∨ k = .inr 1
    show (loaderGates (U := U)).solve u (allTo G _) _ = _
    rw [d, loaderGates_d (allTo_out (G := G) (by simp [G])),
      loaderGates_k (allTo_out (G := G) (by simp [G])),
      show (loaderGates (U := U)).solve u _ (.inl .a) = true from
        Model.solve_free _ (allTo_out (G := G) (by simp [G])),
      show (loaderGates (U := U)).solve u _ (.inl .c) = true from
        Model.solve_free _ (allTo_out (G := G) (by simp [G]))]
    exact Bool.or_true _
  · let G : Loader ⊕ Fin 3 → Prop := fun k => (k = .inr 0 ∨ k = .inr 1) ∨ k = .inl .a
    show (loaderGates (U := U)).solve u (allTo G _) _ ≠ _
    rw [d, loaderGates_d (allTo_out (G := G) (by simp [G])),
      loaderGates_k (allTo_out (G := G) (by simp [G])),
      Model.solve_set _ (allTo_in (G := G) (k := .inr 0) (.inl (.inl rfl))),
      Model.solve_set _ (allTo_in (G := G) (k := .inr 1) (.inl (.inr rfl))),
      Model.solve_set _ (allTo_in (G := G) (k := .inl .a) (.inr rfl))]
    simp

/-- **The loader.** -/
theorem loader_without_negation : LoaderWithoutNegation := by
  intro U u
  refine ⟨fun ν N neg ref t => ⟨?_, ?_⟩, ⟨loaderPair_noNegation, loaderPair_refines,
    (loaderPair_screens u).clears loaderPair_noNegation.increasing⟩, loaderGates_noNegation,
    loaderGates_refines, (loaderGates_decides u).blames loaderGates_noNegation⟩
  · exact ness_cause_blamed loader_noNegation loader_inputs neg inl_inj ref
      ((loader_just u).direct rfl).ness t
  · obtain ⟨_, b, _, d⟩ := loader_actual u
    exact never_blamed neg ref (by rw [b, d]; decide) t

end

/-! ## Three values -/

/-- **Two values are needed.** If `b` is on, then `V = 2`, whatever `a` is. If `b` is off, then
`V` is less than `2`. So `a` is no direct NESS cause of `V`, and no other equation reads it. -/
theorem three_values_clear : ThreeValuesClear := by
  intro U u
  have mono : ∀ b a b' a' : Bool, (b = true → b' = true) → (a = true → a' = true) →
      level b a ≤ level b' a' := by decide
  have lit : ∀ v v' : Fin 3, v ≤ v' → atLeastOne v = true → atLeastOne v' = true := by decide
  have or : ∀ b a : Bool, atLeastOne (level b a) = (a || b) := by decide
  have va : (threeValued (U := U)).actual u (.inl .a) = true := Model.solve_free _ rfl
  have vb : (threeValued (U := U)).actual u (.inl .b) = true := Model.solve_free _ rfl
  have vv : (threeValued (U := U)).actual u (.inr ()) = (2 : Fin 3) := by
    refine (Model.solve_free _ rfl).trans ?_
    show level ((threeValued (U := U)).actual u (.inl .b))
      ((threeValued (U := U)).actual u (.inl .a)) = 2
    rw [va, vb]
    rfl
  refine ⟨fun u k a b le => ?_, ?_, ((lamp_just u (s := .a) (by decide)).direct rfl).ness,
    fun h => ?_⟩
  · match k with
    | .inl .a => exact fun _ => rfl
    | .inl .b => exact fun _ => rfl
    | .inr () => exact mono _ _ _ _ (le (.inl .b) rank_lt) (le (.inl .a) rank_lt)
    | .inl .lit => exact lit _ _ (le (.inr ()) rank_lt)
  · refine refines_of_equations (W := OneOfThree) fun u D new i free => ?_
    cases i with
    | a => exact Model.solve_free _ free
    | b => exact Model.solve_free _ free
    | lit =>
      refine (Model.solve_free _ free).trans ?_
      show atLeastOne ((threeValued (U := U)).solve u D (.inr ())) = _
      rw [Model.solve_free _ (new (.inr ()) fun _ => nofun)]
      exact or _ _
  · obtain ⟨v, first, _⟩ := Ness.first h
    obtain ⟨a, a', same, ne⟩ := first.reads
    match v with
    | .inl .a => exact ne rfl
    | .inl .b => exact ne rfl
    | .inl .lit =>
      refine ne ?_
      show atLeastOne (a (.inr ()) _) = atLeastOne (a' (.inr ()) _)
      rw [same (.inr ()) rank_lt (by decide)]
    | .inr () =>
      obtain ⟨S, _, suf, need⟩ := first
      by_cases hb : S (.inl .b)
      · refine need fun s hs => ?_
        have b : s (.inl .b) = true := (hs _ ⟨hb, by decide⟩).trans vb
        rw [vv]
        show level (s (.inl .b)) (s (.inl .a)) = 2
        rw [b]
        rfl
      · let s : (k : Lamp ⊕ Unit) → OneOfThree k := fun
          | .inl .b => false
          | k => (threeValued (U := U)).actual u k
        have := suf s fun k hk => by
          match k with
          | .inl .b => exact absurd hk hb
          | .inl .a | .inl .lit | .inr () => rfl
        rw [vv] at this
        replace this : level false ((threeValued (U := U)).actual u (.inl .a)) = 2 := this
        rw [va] at this
        exact absurd this (by decide)

end WhichStep.Structural
