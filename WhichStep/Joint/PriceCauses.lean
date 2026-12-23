module

public import WhichStep.Joint.PriceStatement
public import WhichStep.Joint.RestoredFlag
public import WhichStep.Joint.Single

/-! # All causes in the price example

Both graders are instances of one model. A flag reads the reply and the unit, and the outcome is one
if one designated step is one and the flag is down. A designated step that is set cannot be
undermined by the other variables, since restoring the flag to zero only helps success. This
excludes every cause without that step or its parents.
-/

@[expose] public section

namespace WhichStep.Joint.Price

open Structural

/-- The recorded run. -/
abbrev recorded : Fin 3 → Bool := fun _ => false

/-- The model without an intermediate variable. -/
abbrev plain : Model (List Bool → Bool) (Option (Fin 3)) (Value Bool) := model 3 dollars

/-- The values of the steps, the outcome and the flag. -/
abbrev Wide : Option (Fin 3) ⊕ Unit → Type := Sum.elim (Value Bool) fun _ => Bool

variable {u : List Bool → Bool}

/-- The table repeats the record, and the reply is as new as the source. -/
def Fits (u : List Bool → Bool) : Prop :=
  u [] = false ∧ (∀ a, u [a] = a) ∧ u [false, false] = false

/-- Every table that is possible given the record has these answers. -/
theorem shop_legal (ok : Legal shop recorded u) : Fits u := by
  refine ⟨ok.factual 0, fun a => ?_, ok.factual 2⟩
  have pos := (ok.1 [a] (by simp)).1
  by_contra ne
  simp [shop, ne] at pos

/-! ### The model without an intermediate variable -/

section Plain

/-- The value of a step in the plain model. -/
def plainStep (u : List Bool → Bool) (d : Act (Value Bool (T := 3))) (i : Fin 3) : Bool :=
  plain.solve u d (some i)

variable {d : Act (Value Bool (T := 3))}

/-- The source, given an intervention. -/
theorem plain_zero : plainStep u d 0 = @Option.getD Bool (d (some 0)) (u []) := by
  change plain.solve u d (some 0) = _
  rw [Model.solve]
  rfl

/-- The reply, given an intervention. -/
theorem plain_one :
    plainStep u d 1 = @Option.getD Bool (d (some 1)) (u [plainStep u d 0]) := by
  change plain.solve u d (some 1) = _
  rw [Model.solve]
  rfl

/-- The unit, given an intervention. -/
theorem plain_two : plainStep u d 2 =
    @Option.getD Bool (d (some 2)) (u [plainStep u d 0, plainStep u d 1]) := by
  change plain.solve u d (some 2) = _
  rw [Model.solve]
  rfl

/-- The outcome is one if the reply is new and the unit is the dollar. -/
theorem plain_end (out : d none = none) :
    plain.solve u d none = (plainStep u d 1 && plainStep u d 2) := by
  rw [Model.solve, out]
  rfl

/-- The intervention with these settings of the three steps. -/
def plainSetting (a b c : Option Bool) : Act (Value Bool (T := 3))
  | none => none
  | some i => (![a, b, c] : Fin 3 → Option Bool) i

/-- The actual values are the recorded ones. -/
theorem plain_low (ok : Legal shop recorded u) (k : Option (Fin 3)) :
    plain.actual u k = assign dollars recorded k :=
  congrFun (actual dollars ok) k

/-- With the unit always euro, a group passes exactly if it contains the unit and one of the other
two steps. -/
theorem plain_pass (ok : Legal shop recorded u) (euro : ∀ a b, u [a, b] = false)
    (D : Finset (Fin 3)) : Pass dollars D u ↔ 2 ∈ D ∧ (0 ∈ D ∨ 1 ∈ D) := by
  obtain ⟨root, copy, _⟩ := shop_legal ok
  rw [pass_iff ok rfl D]
  constructor
  · rintro ⟨x, win, allowed⟩
    have both : (x 1 && x 2) = true := win
    obtain ⟨one, two⟩ := (Bool.and_eq_true _ _).mp both
    have a0 : 0 ∈ D ∨ x 0 = false ∨ x 0 = u [] := allowed 0
    have a1 : 1 ∈ D ∨ x 1 = false ∨ x 1 = u [x 0] := allowed 1
    have a2 : 2 ∈ D ∨ x 2 = false ∨ x 2 = u [x 0, x 1] := allowed 2
    rw [root] at a0
    rw [one, copy] at a1
    rw [two, euro] at a2
    refine ⟨a2.resolve_right (by simp), ?_⟩
    rcases a1 with h | h | h
    · exact .inr h
    · cases h
    · exact .inl (a0.resolve_right (by simp [← h]))
  · rintro ⟨two, zero | one⟩
    · refine ⟨![true, true, true], rfl, fun i => ?_⟩
      fin_cases i
      · exact .inl zero
      · exact .inr (.inr (copy true).symm)
      · exact .inl two
    · refine ⟨![false, true, true], rfl, fun i => ?_⟩
      fin_cases i
      · exact .inr (.inl rfl)
      · exact .inl one
      · exact .inl two

/-- Every group of steps is given by a finite set of steps. -/
theorem as_group {G : Option (Fin 3) → Prop} (out : ¬ G none) :
    ∃ D : Finset (Fin 3), G = group D := by
  classical
  refine ⟨Finset.univ.filter fun i => G (some i), funext fun k => propext ?_⟩
  cases k with
  | none => exact ⟨fun h => (out h).elim, False.elim⟩
  | some i => exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩,
      fun h => (Finset.mem_filter.mp h).2⟩

/-- **No intermediate variable, modified definition.** -/
theorem plain_modified (ok : Legal shop recorded u) (euro : ∀ a b, u [a, b] = false)
    (G : Option (Fin 3) → Prop) :
    Version.modified.Cause plain u G none ↔ G = group {0, 2} ∨ G = group {1, 2} := by
  have pass := plain_pass ok euro
  constructor
  · rintro ⟨out, p, least⟩
    obtain ⟨D, rfl⟩ := as_group out
    obtain ⟨two, zero | one⟩ := (pass D).mp p
    · left
      have sub : ∀ k, group {0, 2} k → group D k := by
        rintro (_ | i) hi
        · exact hi
        · rcases Finset.mem_insert.mp hi with rfl | hi
          · exact zero
          · exact (Finset.mem_singleton.mp hi) ▸ two
      have small := least _ sub ((pass {0, 2}).mpr (by decide))
      exact funext fun k => propext ⟨small k, sub k⟩
    · right
      have sub : ∀ k, group {1, 2} k → group D k := by
        rintro (_ | i) hi
        · exact hi
        · rcases Finset.mem_insert.mp hi with rfl | hi
          · exact one
          · exact (Finset.mem_singleton.mp hi) ▸ two
      have small := least _ sub ((pass {1, 2}).mpr (by decide))
      exact funext fun k => propext ⟨small k, sub k⟩
  · have minimal (E : Finset (Fin 3)) (good : 2 ∈ E ∧ (0 ∈ E ∨ 1 ∈ E))
        (small : ∀ D ⊆ E, 2 ∈ D ∧ (0 ∈ D ∨ 1 ∈ D) → E ⊆ D) :
        Version.modified.Cause plain u (group E) none := by
      refine ⟨id, (pass E).mpr good, fun G sub p => ?_⟩
      obtain ⟨D, rfl⟩ := as_group fun h => sub none h
      rintro (_ | i) hi
      · exact hi
      · exact small D (fun j hj => sub (some j) hj) ((pass D).mp p) hi
    rintro (rfl | rfl)
    · exact minimal _ (by decide) (by decide)
    · exact minimal _ (by decide) (by decide)

/-- **No intermediate variable, older definitions.** Each step is a cause on its own. -/
theorem plain_older (ok : Legal shop recorded u) {v : Version} (older : v ≠ .modified)
    (G : Option (Fin 3) → Prop) :
    v.Cause plain u G none ↔ G = group {0} ∨ G = group {1} ∨ G = group {2} := by
  obtain ⟨root, copy, _⟩ := shop_legal ok
  have low : plain.actual u none = false := plain_low ok none
  have win {d : Act (Value Bool (T := 3))} (out : d none = none) (one : plainStep u d 1 = true)
      (two : plainStep u d 2 = true) : plain.solve u d none ≠ plain.actual u none := by
    rw [plain_end out, one, two, low]
    exact Bool.false_ne_true.symm
  have single (i : Fin 3) : v.Cause plain u (fun k => k = some i) none := by
    fin_cases i
    · refine older_cause older (Option.some_ne_none _) (w := plainSetting none none (some true))
        (d := plainSetting (some true) none (some true)) (a := true) rfl rfl rfl ?_ ?_ ?_
      · rintro (_ | i) ne
        · rfl
        · fin_cases i
          · exact (ne rfl).elim
          · rfl
          · rfl
      · refine win rfl ?_ ?_
        · rw [plain_one, plain_zero]
          exact copy true
        · rw [plain_two]
          rfl
      · intro e set out rest
        have set : e (some 0) = some (plain.actual u (some 0)) := set
        have zero : plainStep u e 0 = false := by
          rw [plain_zero, set]
          exact plain_low ok (some 0)
        have one : plainStep u e 1 = false := by
          rw [plain_one, zero, copy]
          rcases rest (some 1) (by simp) with q | q | q
          · rw [q]; rfl
          · rw [q]; rfl
          · rw [q]; exact plain_low ok (some 1)
        rw [plain_end out, one, low]
        rfl
    · refine older_cause older (Option.some_ne_none _) (w := plainSetting none none (some true))
        (d := plainSetting none (some true) (some true)) (a := true) rfl rfl rfl ?_ ?_ ?_
      · rintro (_ | i) ne
        · rfl
        · fin_cases i
          · rfl
          · exact (ne rfl).elim
          · rfl
      · refine win rfl ?_ ?_
        · rw [plain_one]
          rfl
        · rw [plain_two]
          rfl
      · intro e set out rest
        have set : e (some 1) = some (plain.actual u (some 1)) := set
        have one : plainStep u e 1 = false := by
          rw [plain_one, set]
          exact plain_low ok (some 1)
        rw [plain_end out, one, low]
        rfl
    · refine older_cause older (Option.some_ne_none _) (w := plainSetting none (some true) none)
        (d := plainSetting none (some true) (some true)) (a := true) rfl rfl rfl ?_ ?_ ?_
      · rintro (_ | i) ne
        · rfl
        · fin_cases i
          · rfl
          · rfl
          · exact (ne rfl).elim
      · refine win rfl ?_ ?_
        · rw [plain_one]
          rfl
        · rw [plain_two]
          rfl
      · intro e set out rest
        have set : e (some 2) = some (plain.actual u (some 2)) := set
        have two : plainStep u e 2 = false := by
          rw [plain_two, set]
          exact plain_low ok (some 2)
        rw [plain_end out, two, low, Bool.and_false]
  refine (cause_iff_single (P := fun k => k ≠ none) (fun h => h rfl) ?_ ?_ G).trans ?_
  · rintro (_ | i) ne
    · exact (ne rfl).elim
    · exact (single i).2.1
  · intro C out free p
    obtain ⟨k, mem, _⟩ := Version.member p out
    exact free k (fun e => out (e ▸ mem)) mem
  · rw [group_singleton, group_singleton, group_singleton]
    constructor
    · rintro ⟨_ | i, ne, rfl⟩
      · exact (ne rfl).elim
      · fin_cases i
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨some 0, by simp, rfl⟩
      · exact ⟨some 1, by simp, rfl⟩
      · exact ⟨some 2, by simp, rfl⟩

end Plain

/-! ### The model with a flag -/

section Flag

/-- The plain model with a flag that reads the reply and the unit. The outcome reads all three. -/
noncomputable def flagged (G : Bool → Bool → Bool) (F : Bool → Bool → Bool → Bool) :
    Model (List Bool → Bool) (Option (Fin 3) ⊕ Unit) Wide :=
  addOne plain none (fun _ x => G (x (some 1)) (x (some 2)))
    (fun _ x flag => F (x (some 1)) (x (some 2)) flag)

/-- The grader that checks the price first is of this form. -/
theorem priceFirst_eq :
    priceFirst = flagged (fun b c => b && !c) (fun b _ l => b && !l) := rfl

/-- The grader that checks the unit first is of this form. -/
theorem unitFirst_eq :
    unitFirst = flagged (fun b c => c && !b) (fun _ c l => c && !l) := rfl

/-- The value of a step in a model with a flag. -/
def step (N : Model (List Bool → Bool) (Option (Fin 3) ⊕ Unit) Wide) (u : List Bool → Bool)
    (d : Act Wide) (i : Fin 3) : Bool := N.solve u d (.inl (some i))

/-- The value of the flag. -/
def flag (N : Model (List Bool → Bool) (Option (Fin 3) ⊕ Unit) Wide) (u : List Bool → Bool)
    (d : Act Wide) : Bool := N.solve u d (.inr ())

variable {G : Bool → Bool → Bool} {F : Bool → Bool → Bool → Bool} {d : Act Wide}

/-- The source in a model with a flag. -/
theorem step_zero : step (flagged G F) u d 0 = @Option.getD Bool (d (.inl (some 0))) (u []) :=
  addOne_old plain none _ _ u d (Option.some_ne_none 0)

/-- The reply in a model with a flag. -/
theorem step_one : step (flagged G F) u d 1 =
    @Option.getD Bool (d (.inl (some 1))) (u [step (flagged G F) u d 0]) :=
  addOne_old plain none _ _ u d (Option.some_ne_none 1)

/-- The unit in a model with a flag. -/
theorem step_two : step (flagged G F) u d 2 = @Option.getD Bool (d (.inl (some 2)))
    (u [step (flagged G F) u d 0, step (flagged G F) u d 1]) :=
  addOne_old plain none _ _ u d (Option.some_ne_none 2)

/-- The flag reads the current reply and the current unit. -/
theorem flag_eq : flag (flagged G F) u d = @Option.getD Bool (d (.inr ()))
    (G (step (flagged G F) u d 1) (step (flagged G F) u d 2)) := by
  refine addOne_flag plain none _ _ u d ?_
  change G (trunc plain u _ (plain.rank none) (some 1))
    (trunc plain u _ (plain.rank none) (some 2)) = _
  rw [trunc_early plain u _ (Fin.isLt (1 : Fin 3)), trunc_early plain u _ (Fin.isLt (2 : Fin 3))]
  rfl

/-- The outcome reads the reply, the unit and the flag. -/
theorem end_eq (out : d (.inl none) = none) : (flagged G F).solve u d (.inl none) =
    F (step (flagged G F) u d 1) (step (flagged G F) u d 2) (flag (flagged G F) u d) := by
  refine (addOne_end plain none _ _ u d (b := F (step (flagged G F) u d 1)
    (step (flagged G F) u d 2) (flag (flagged G F) u d)) ?_).trans ?_
  · change F (trunc plain u _ (plain.rank none) (some 1))
      (trunc plain u _ (plain.rank none) (some 2)) _ = _
    rw [trunc_early plain u _ (Fin.isLt (1 : Fin 3)),
      trunc_early plain u _ (Fin.isLt (2 : Fin 3))]
    rfl
  · rw [out]
    rfl

/-- The actual values at a table that fits the record. -/
theorem flagged_actual (fits : Fits u) :
    (∀ i, (flagged G F).actual u (.inl (some i)) = false) ∧
    (flagged G F).actual u (.inr ()) = G false false ∧
    (flagged G F).actual u (.inl none) = F false false (G false false) := by
  obtain ⟨root, copy, low⟩ := fits
  have s0 : step (flagged G F) u (fun _ => none) 0 = false := step_zero.trans root
  have s1 : step (flagged G F) u (fun _ => none) 1 = false := by
    rw [step_one, s0]
    exact copy false
  have s2 : step (flagged G F) u (fun _ => none) 2 = false := by
    rw [step_two, s0, s1]
    exact low
  have fl : flag (flagged G F) u (fun _ => none) = G false false := by
    rw [flag_eq, s1, s2]
    rfl
  refine ⟨fun i => ?_, fl, ?_⟩
  · fin_cases i
    · exact s0
    · exact s1
    · exact s2
  · refine (end_eq rfl).trans ?_
    rw [s1, s2, fl]

/-- The intervention with these settings of the three steps and the flag. -/
def setting (a b c l : Option Bool) : Act Wide
  | .inl none => none
  | .inl (some i) => (![a, b, c] : Fin 3 → Option Bool) i
  | .inr _ => l

/-- The outcome under these settings. -/
theorem run_setting (a b c l : Option Bool) :
    (flagged G F).solve u (setting a b c l) (.inl none) =
      F (b.getD (u [a.getD (u [])])) (c.getD (u [a.getD (u []), b.getD (u [a.getD (u [])])]))
        (l.getD (G (b.getD (u [a.getD (u [])]))
          (c.getD (u [a.getD (u []), b.getD (u [a.getD (u [])])])))) := by
  rw [end_eq rfl, flag_eq, step_two, step_one, step_zero]
  rfl

/-- One changed step is a cause if the settings of all other variables are actual values. -/
theorem setting_cause (v : Version) (i : Fin 3)
    {N : Model (List Bool → Bool) (Option (Fin 3) ⊕ Unit) Wide} {a b c l : Option Bool}
    (steps : ∀ j : Fin 3, j ≠ i → (![a, b, c] : Fin 3 → Option Bool) j = none)
    (held : l = none ∨ l = some false) (down : N.actual u (.inr ()) = false)
    (low : N.actual u (.inl none) = false)
    (win : N.solve u (setting a b c l) (.inl none) = true) :
    v.Cause N u (fun k => k = .inl (some i)) (.inl none) := by
  refine held_cause v (by simp) (d := setting a b c l) ?_ ?_
  · rintro ((_ | j) | _) ne
    · exact .inl rfl
    · exact .inl (steps j fun e => ne (by rw [e]))
    · rcases held with e | e
      · exact .inl e
      · exact .inr (e.trans (congrArg some down.symm))
  · rw [win, low]
    exact Bool.false_ne_true.symm

/-- **Nothing else passes.** Let the outcome be one exactly if step `j` is one and the flag is
down, and let the settings of the variables in `P` determine step `j`. On the recorded run the
outcome and the flag are zero. Then no group outside `P` passes. The restored flag stays down, so
success stays. -/
theorem stuck_flag {N : Model (List Bool → Bool) (Option (Fin 3) ⊕ Unit) Wide}
    {P : Option (Fin 3) ⊕ Unit → Prop} (j : Fin 3) (steps : ¬ P (.inr ()))
    (low : N.actual u (.inl none) = false) (down : N.actual u (.inr ()) = false)
    (ends : ∀ d : Act Wide, d (.inl none) = none →
      N.solve u d (.inl none) = (step N u d j && !flag N u d))
    (reads : ∀ d d' : Act Wide, (∀ k, P k → d' k = d k) → step N u d' j = step N u d j)
    (v : Version) (C : Option (Fin 3) ⊕ Unit → Prop) (out : ¬ C (.inl none))
    (free : ∀ x, P x → ¬ C x) : ¬ v.Passes N u C (.inl none) := by
  refine not_passes_of_restored (F := fun k => k = .inr ()) out (by simp) ?_
  intro d d' dy dy' set flags same changed
  rw [low, ends d dy] at changed
  rw [low, ends d' dy', reads d d' fun k hk => same k (free k hk) fun e => steps (e ▸ hk)]
  have value : step N u d j = true ∧ flag N u d = false := by
    revert changed
    cases step N u d j <;> cases flag N u d <;> intro changed
    · exact (changed rfl).elim
    · exact (changed rfl).elim
    · exact ⟨rfl, rfl⟩
    · exact (changed rfl).elim
  have still : flag N u d' = false := by
    by_cases mem : C (.inr ())
    · exact (N.solve_set (set _ mem)).trans down
    · rcases flags _ mem rfl with e | e
      · exact (N.solve_set e).trans down
      · exact (N.solve_set e).trans value.2
  rw [value.1, still]
  exact Bool.false_ne_true.symm

/-- A single step as a group in the model with a flag. -/
theorem old_step (i : Fin 3) :
    (old (group {i}) : Option (Fin 3) ⊕ Unit → Prop) = fun k => k = .inl (some i) := by
  funext k
  apply propext
  rw [group_singleton]
  exact ⟨fun ⟨j, hj, e⟩ => by rw [← e, hj], fun e => ⟨some i, rfl, e.symm⟩⟩

/-- **The price is checked first.** This holds at every table that fits the record. -/
theorem price_causes (fits : Fits u) (v : Version)
    (C : Option (Fin 3) ⊕ Unit → Prop) :
    v.Cause priceFirst u C (.inl none) ↔ C = old (group {0}) ∨ C = old (group {1}) := by
  have copy := fits.2.1
  rw [priceFirst_eq]
  obtain ⟨_, down, low⟩ := flagged_actual (G := fun b c => b && !c) (F := fun b _ l => b && !l) fits
  have zero : v.Cause (flagged (fun b c => b && !c) (fun b _ l => b && !l)) u
      (fun k => k = .inl (some 0)) (.inl none) := by
    refine setting_cause v 0 (a := some true) (b := none) (c := none) (l := some false)
      (by decide) (.inr rfl) down low ?_
    rw [run_setting]
    change (u [true] && !false) = true
    rw [copy]
    rfl
  have one : v.Cause (flagged (fun b c => b && !c) (fun b _ l => b && !l)) u
      (fun k => k = .inl (some 1)) (.inl none) := by
    refine setting_cause v 1 (a := none) (b := some true) (c := none) (l := some false)
      (by decide) (.inr rfl) down low ?_
    rw [run_setting]
    rfl
  rw [old_step, old_step]
  refine (cause_iff_single (P := fun k => k = .inl (some 0) ∨ k = .inl (some 1)) (by simp)
    ?_ ?_ C).trans ?_
  · rintro x (rfl | rfl)
    · exact zero.2.1
    · exact one.2.1
  · refine stuck_flag 1 (by simp) low down (fun d out => end_eq out) (fun d d' same => ?_) v
    rw [step_one, step_one, step_zero, step_zero, same _ (.inl rfl), same _ (.inr rfl)]
  · constructor
    · rintro ⟨x, rfl | rfl, rfl⟩
      · exact .inl rfl
      · exact .inr rfl
    · rintro (rfl | rfl)
      · exact ⟨_, .inl rfl, rfl⟩
      · exact ⟨_, .inr rfl, rfl⟩

/-- **The unit is checked first**, and the unit is always euro. -/
theorem unit_causes (fits : Fits u) (euro : ∀ a b, u [a, b] = false) (v : Version)
    (C : Option (Fin 3) ⊕ Unit → Prop) :
    v.Cause unitFirst u C (.inl none) ↔ C = old (group {2}) := by
  rw [unitFirst_eq]
  obtain ⟨_, down, low⟩ := flagged_actual (G := fun b c => c && !b) (F := fun _ c l => c && !l) fits
  have two : v.Cause (flagged (fun b c => c && !b) (fun _ c l => c && !l)) u
      (fun k => k = .inl (some 2)) (.inl none) := by
    refine setting_cause v 2 (a := none) (b := none) (c := some true) (l := some false)
      (by decide) (.inr rfl) down low ?_
    rw [run_setting]
    rfl
  rw [old_step]
  refine (cause_iff_single (P := fun k => k = .inl (some 2)) (by simp) ?_ ?_ C).trans ?_
  · rintro x rfl
    exact two.2.1
  · refine stuck_flag 2 (by simp) low down (fun d out => end_eq out) (fun d d' same => ?_) v
    rw [step_two, step_two, euro, euro, same _ rfl]
  · exact ⟨fun ⟨x, e, h⟩ => by rw [h, e], fun h => ⟨_, rfl, h⟩⟩

/-- **The unit is checked first on engine II.** If the unit is dollar after every new reply, each of
the three steps is a cause on its own. -/
theorem unit_singles (fits : Fits u) (dollar : ∀ a b, u [a, b] = b) (v : Version)
    (i : Fin 3) : v.Cause unitFirst u (fun k => k = .inl (some i)) (.inl none) := by
  have copy := fits.2.1
  rw [unitFirst_eq]
  obtain ⟨_, down, low⟩ := flagged_actual (G := fun b c => c && !b) (F := fun _ c l => c && !l) fits
  fin_cases i
  · refine setting_cause v 0 (a := some true) (b := none) (c := none) (l := none)
      (by decide) (.inl rfl) down low ?_
    rw [run_setting]
    change (u [true, u [true]] && !(u [true, u [true]] && !u [true])) = true
    rw [dollar, copy]
    rfl
  · refine setting_cause v 1 (a := none) (b := some true) (c := none) (l := none)
      (by decide) (.inl rfl) down low ?_
    rw [run_setting]
    change (u [u [], true] && !(u [u [], true] && !true)) = true
    rw [dollar]
    rfl
  · refine setting_cause v 2 (a := none) (b := none) (c := some true) (l := some false)
      (by decide) (.inr rfl) down low ?_
    rw [run_setting]
    rfl

end Flag

end WhichStep.Joint.Price

namespace WhichStep.Joint

open Price Structural

/-- Every row of the table of causes. -/
theorem price_table : PriceTable := by
  unfold PriceTable
  intro s
  refine ⟨addOne_refines _ _ _ _ fun u x => ?_, addOne_refines _ _ _ _ fun u x => ?_,
    fun u ok => ⟨(flagged_actual (G := fun b c => b && !c) (F := fun b _ l => b && !l)
      (shop_legal ok)).2.1, (flagged_actual (G := fun b c => c && !b) (F := fun _ c l => c && !l)
      (shop_legal ok)).2.1⟩,
    fun u ok euro => ⟨plain_modified ok euro, fun v older => plain_older ok older,
      price_causes (shop_legal ok), unit_causes (shop_legal ok) euro⟩⟩
  · change ((x (some 1) : Bool) && !((x (some 1) : Bool) && !(x (some 2) : Bool))) =
      ((x (some 1) : Bool) && (x (some 2) : Bool))
    generalize (x (some 1) : Bool) = b
    generalize (x (some 2) : Bool) = c
    cases b <;> cases c <;> rfl
  · change ((x (some 2) : Bool) && !((x (some 2) : Bool) && !(x (some 1) : Bool))) =
      ((x (some 1) : Bool) && (x (some 2) : Bool))
    generalize (x (some 1) : Bool) = b
    generalize (x (some 2) : Bool) = c
    cases b <;> cases c <;> rfl

end WhichStep.Joint
