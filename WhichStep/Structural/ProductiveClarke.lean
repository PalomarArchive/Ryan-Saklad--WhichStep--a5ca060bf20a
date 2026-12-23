module

public import WhichStep.Structural.ProductiveExample

/-! # Clarke's three cases

Clarke (2023) compares two short stories and a longer one.

* In the first story a mint triggers both a threat to the outcome and the antidote.
* In the second story a pill preempts a second pill.
* The model of the third story has all these variables. It refines the models of both.

All three versions of the Halpern-Pearl definition say in each story that the mint or the pill is a
cause of the outcome. Productive actual causation gives other verdicts (`clarke_cases`). By the
algorithms the answers are no, yes and yes. By the printed text they are no in each story.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

section

variable {U : Type}

/-! ## The three models -/

/-- The variables of the first story. The mint is `x`. -/
inductive MintCase | x | threat | first | attack | y
  deriving DecidableEq

/-- The variables of the second story. The first pill is `x`. -/
inductive PillCase | x | second | first | backup | y
  deriving DecidableEq

/-- The variables of the third story. -/
inductive ThirdCase | x | second | threat | first | backup | attack | y
  deriving DecidableEq

/-- **The mint.** It triggers a threat and also works itself (`first`), which is the antidote. The
threat leads to an attack if there is no antidote. The outcome `y` holds if there is no attack. -/
def mintCase : Model U MintCase (fun _ => Bool) where
  rank | .x => 0 | .threat => 1 | .first => 1 | .attack => 2 | .y => 3
  eqn _ i s := match i with
    | .x => true
    | .threat => s .x (by decide)
    | .first => s .x (by decide)
    | .attack => s .threat (by decide) && !s .first (by decide)
    | .y => !s .attack (by decide)

/-- **The two pills.** The first pill works (`first`) if it is taken. The second pill works
(`backup`) only if the first one is not taken. The outcome `y` holds if one of them works. -/
def pillCase : Model U PillCase (fun _ => Bool) where
  rank | .x => 0 | .second => 0 | .first => 1 | .backup => 1 | .y => 2
  eqn _ i s := match i with
    | .x => true
    | .second => true
    | .first => s .x (by decide)
    | .backup => s .second (by decide) && !s .x (by decide)
    | .y => s .first (by decide) || s .backup (by decide)

/-- **The third story.** The pill `x` works itself (`first`), and it triggers a threat to the second
pill. The second pill works (`backup`) if there is no threat. There is an attack if neither pill
works. The outcome `y` holds if there is no attack. -/
def thirdCase : Model U ThirdCase (fun _ => Bool) where
  rank | .x => 0 | .second => 0 | .threat => 1 | .first => 1 | .backup => 2 | .attack => 3 | .y => 4
  eqn _ i s := match i with
    | .x => true
    | .second => true
    | .threat => s .x (by decide)
    | .first => s .x (by decide)
    | .backup => s .second (by decide) && !s .threat (by decide)
    | .attack => !s .first (by decide) && !s .backup (by decide)
    | .y => !s .attack (by decide)

/-- The values in the first story under an intervention. -/
theorem mintCase_values (u : U) (d : Act (fun _ : MintCase => Bool)) :
    (mintCase (U := U)).solve u d .x = (d .x).getD true ∧
    (mintCase (U := U)).solve u d .threat = (d .threat).getD ((mintCase (U := U)).solve u d .x) ∧
    (mintCase (U := U)).solve u d .first = (d .first).getD ((mintCase (U := U)).solve u d .x) ∧
    (mintCase (U := U)).solve u d .attack = (d .attack).getD
      ((mintCase (U := U)).solve u d .threat && !(mintCase (U := U)).solve u d .first) ∧
    (mintCase (U := U)).solve u d .y = (d .y).getD (!(mintCase (U := U)).solve u d .attack) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [Model.solve]; rfl)

/-- The values in the second story under an intervention. -/
theorem pillCase_values (u : U) (d : Act (fun _ : PillCase => Bool)) :
    (pillCase (U := U)).solve u d .x = (d .x).getD true ∧
    (pillCase (U := U)).solve u d .second = (d .second).getD true ∧
    (pillCase (U := U)).solve u d .first = (d .first).getD ((pillCase (U := U)).solve u d .x) ∧
    (pillCase (U := U)).solve u d .backup = (d .backup).getD
      ((pillCase (U := U)).solve u d .second && !(pillCase (U := U)).solve u d .x) ∧
    (pillCase (U := U)).solve u d .y = (d .y).getD
      ((pillCase (U := U)).solve u d .first || (pillCase (U := U)).solve u d .backup) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [Model.solve]; rfl)

/-- The values in the third story under an intervention. -/
theorem thirdCase_values (u : U) (d : Act (fun _ : ThirdCase => Bool)) :
    (thirdCase (U := U)).solve u d .x = (d .x).getD true ∧
    (thirdCase (U := U)).solve u d .second = (d .second).getD true ∧
    (thirdCase (U := U)).solve u d .threat = (d .threat).getD
      ((thirdCase (U := U)).solve u d .x) ∧
    (thirdCase (U := U)).solve u d .first = (d .first).getD ((thirdCase (U := U)).solve u d .x) ∧
    (thirdCase (U := U)).solve u d .backup = (d .backup).getD
      ((thirdCase (U := U)).solve u d .second && !(thirdCase (U := U)).solve u d .threat) ∧
    (thirdCase (U := U)).solve u d .attack = (d .attack).getD
      (!(thirdCase (U := U)).solve u d .first && !(thirdCase (U := U)).solve u d .backup) ∧
    (thirdCase (U := U)).solve u d .y = (d .y).getD
      (!(thirdCase (U := U)).solve u d .attack) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [Model.solve]; rfl)

/-! ## The third model refines the other two -/

/-- The variables of the first story keep their names. -/
def MintCase.inThird : MintCase → ThirdCase
  | .x => .x | .threat => .threat | .first => .first | .attack => .attack | .y => .y

/-- The variables of the second story keep their names. -/
def PillCase.inThird : PillCase → ThirdCase
  | .x => .x | .second => .second | .first => .first | .backup => .backup | .y => .y

/-- The model of the third story refines the models of the other two. -/
theorem thirdCase_refines :
    Refines MintCase.inThird (thirdCase (U := U)) mintCase ∧
      Refines PillCase.inThird (thirdCase (U := U)) pillCase := by
  constructor
  · refine refines_of_equations (fun u D new i free => (Model.solve_free _ free).trans ?_)
    have h₁ : D .second = none := new _ (by intro i; cases i <;> exact nofun)
    have h₂ : D .backup = none := new _ (by intro i; cases i <;> exact nofun)
    cases i with
    | attack =>
      show (!(thirdCase (U := U)).solve u D .first && !(thirdCase (U := U)).solve u D .backup) =
        ((thirdCase (U := U)).solve u D .threat && !(thirdCase (U := U)).solve u D .first)
      rw [(thirdCase_values u D).2.2.2.2.1, (thirdCase_values u D).2.1, h₁, h₂]
      generalize (thirdCase (U := U)).solve u D .first = p
      generalize (thirdCase (U := U)).solve u D .threat = q
      cases p <;> cases q <;> rfl
    | _ => rfl
  · refine refines_of_equations (fun u D new i free => (Model.solve_free _ free).trans ?_)
    have h₁ : D .threat = none := new _ (by intro i; cases i <;> exact nofun)
    have h₂ : D .attack = none := new _ (by intro i; cases i <;> exact nofun)
    cases i with
    | backup =>
      show ((thirdCase (U := U)).solve u D .second && !(thirdCase (U := U)).solve u D .threat) =
        ((thirdCase (U := U)).solve u D .second && !(thirdCase (U := U)).solve u D .x)
      rw [(thirdCase_values u D).2.2.1, h₁]
      rfl
    | y =>
      show (!(thirdCase (U := U)).solve u D .attack) =
        ((thirdCase (U := U)).solve u D .first || (thirdCase (U := U)).solve u D .backup)
      rw [(thirdCase_values u D).2.2.2.2.2.1, h₂]
      generalize (thirdCase (U := U)).solve u D .first = p
      generalize (thirdCase (U := U)).solve u D .backup = q
      cases p <;> cases q <;> rfl
    | _ => rfl

/-! ## The Halpern-Pearl definition -/

/-- In all three stories and in all three versions of the Halpern-Pearl definition, `x` alone is a
cause of the outcome. Keep the threat, or keep the second pill from working. -/
theorem clarke_versions (v : Version) (u : U) :
    v.Cause (mintCase (U := U)) u (fun k => k = .x) .y ∧
    v.Cause (pillCase (U := U)) u (fun k => k = .x) .y ∧
    v.Cause (thirdCase (U := U)) u (fun k => k = .x) .y := by
  refine ⟨?_, ?_, ?_⟩
  · exact cause_of_states (by decide)
      (fun | .x => some false | .threat => some true | _ => none)
      (fun | .threat => true | .attack => true | _ => false) (fun | .attack => false | _ => true)
      (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
      (by intro i; cases i <;> simp) (by decide) v
  · exact cause_of_states (by decide)
      (fun | .x => some false | .backup => some false | _ => none)
      (fun | .second => true | _ => false) (fun | .backup => false | _ => true)
      (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
      (by intro i; cases i <;> simp) (by decide) v
  · exact cause_of_states (by decide)
      (fun | .x => some false | .threat => some true | _ => none)
      (fun | .second => true | .threat => true | .attack => true | _ => false)
      (fun | .backup => false | .attack => false | _ => true)
      (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
      (by intro i; cases i <;> simp) (by decide) v

/-! ## Productive actual causes -/

/-- **The mint is no productive actual cause**, in both readings. The threat and the antidote both
change without the mint, so neither can be held. Then only an attack could change the outcome, and
it does so without any change of the mint. -/
theorem mint_spared (r : Reading) (u : U) : ¬ Productive r (mintCase (U := U)) u .x .y := by
  rintro ⟨x', w, works, -⟩
  have dep := (works_iff.mp works).1
  obtain ⟨-, hy⟩ := dep.outside
  obtain rfl : x' = false := dep.off (by simp [Model.actual, mintCase_values])
  have h₁ : w .threat = none := Classical.byContradiction fun n => by
    have := dep.keeps .threat n
    simp [Model.actual, mintCase_values, setOne, also_ite] at this
  have h₂ : w .first = none := Classical.byContradiction fun n => by
    have := dep.keeps .first n
    simp [Model.actual, mintCase_values, setOne, also_ite] at this
  have h₃ : w .attack ≠ none := fun h =>
    dep.changes (by simp [Model.actual, mintCase_values, also_ite, h₁, h₂, h, hy])
  have := dep.least (setOne .attack true)
    (fun k hk => .inr (by rw [setOne_support hk]; exact h₃)) (.inl (also_other _ _ (by decide)))
    ⟨.x, .inl rfl, also_other _ _ (by decide)⟩
  simp [Model.actual, mintCase_values, setOne, also_ite] at this

/-- The outcome of the second story reads only the two facts that a pill works. -/
theorem pillCase_reads {u : U} {p : PillCase} (reads : Reads (pillCase (U := U)) u .y p) :
    p = .first ∨ p = .backup := by
  refine Classical.byContradiction fun n => ?_
  obtain ⟨c, c', same, ne⟩ := reads
  exact ne (by
    show (c .first _ || c .backup _) = (c' .first _ || c' .backup _)
    exact congr (congrArg or (same .first _ fun q => n (.inl q.symm)))
      (same .backup _ fun q => n (.inr q.symm)))

/-- The outcome of the third story reads only the attack. -/
theorem thirdCase_reads {u : U} {p : ThirdCase} (reads : Reads (thirdCase (U := U)) u .y p) :
    p = .attack := by
  refine Classical.byContradiction fun n => ?_
  obtain ⟨c, c', same, ne⟩ := reads
  exact ne (by
    show (!c .attack _) = !c' .attack _
    exact congrArg not (same .attack _ fun q => n q.symm))

/-- By the algorithms, the first pill is a productive actual cause in the second story. Leave out
the second pill as well. -/
theorem pill_blamed (u : U) : Productive .algorithms (pillCase (U := U)) u .x .y := by
  have last : Reads (pillCase (U := U)) u .y .first :=
    reads_of_switch (fun _ => false) (show false ≠ true by decide)
  have start : Reads (pillCase (U := U)) u .first .x :=
    reads_of_switch (fun _ => false) (show false ≠ true by decide)
  refine ⟨false, setOne .second false, works_iff.mpr ⟨.pair (by decide) (by decide) ?_ ?_ ?_ ?_ ?_,
    .step start (onPath_algorithms (p' := false) (also_other _ _ (by decide)) ?_ ?_
      (.direct last)) (.direct last)⟩, ?_⟩
  · simp [Model.actual, pillCase_values]
  · simp [Model.actual, pillCase_values, setOne, also_ite]
  · simp [Model.actual, pillCase_values, setOne, also_ite]
  · simp [Model.actual, pillCase_values, setOne, also_ite]
  · intro v
    simp [Model.actual, pillCase_values, setOne, also_ite]
  · simp [Model.actual, pillCase_values, setOne, also_ite]
  · simp [Model.actual, pillCase_values, setOne, also_ite]
  · -- without the first pill, taking it does not change the outcome
    rintro ⟨x'', w, -, works⟩
    obtain ⟨other, ⟨-, hy⟩, keeps, changes, -⟩ := (works_iff.mp works).1.of_fix
    obtain rfl : x'' = true := (Bool.eq_false_or_eq_true x'').resolve_right other
    have h₁ : w .first = none := Classical.byContradiction fun n => by
      have := keeps .first n
      simp [pillCase_values, setOne, also_ite] at this
    exact changes (by simp [Model.actual, pillCase_values, also_ite, h₁, hy])

/-- In the printed reading, the first pill is no productive actual cause in the second story. The
witness has to leave out the second pill. But `first` changes the outcome without any witness. -/
theorem pill_spared (u : U) : ¬ Productive .printed (pillCase (U := U)) u .x .y := by
  rintro ⟨x', w, works, -⟩
  obtain ⟨dep, path⟩ := works_iff.mp works
  obtain ⟨-, hy⟩ := dep.outside
  obtain rfl : x' = false := dep.off (by simp [Model.actual, pillCase_values])
  obtain ⟨p, reads, hp⟩ := path.last
  rcases pillCase_reads reads with rfl | rfl
  · obtain ⟨-, o⟩ := hp.resolve_left (by decide)
    have v : (pillCase (U := U)).solve u (also w .x false) .first = false := by
      simp [pillCase_values, also_ite, o.1]
    obtain rfl := o.empty (by
      rw [v]
      simp [Model.actual, pillCase_values, setOne, also_ite])
    exact dep.changes (by simp [Model.actual, pillCase_values, also_ite])
  · obtain ⟨-, -, moves, -⟩ := hp.resolve_left (by decide)
    have off : (pillCase (U := U)).actual u .backup = false := by
      simp [Model.actual, pillCase_values]
    rw [off] at moves
    have on := (Bool.eq_false_or_eq_true _).resolve_right moves
    refine dep.changes ((pillCase_values u _).2.2.2.2.trans ?_)
    rw [on, also_other _ _ (show PillCase.y ≠ PillCase.x by decide), hy, Bool.or_true]
    simp [Model.actual, pillCase_values]

/-- By the algorithms, the first pill is a productive actual cause in the third story. Leave out
the second pill as well. -/
theorem third_blamed (u : U) : Productive .algorithms (thirdCase (U := U)) u .x .y := by
  have last : Reads (thirdCase (U := U)) u .y .attack :=
    reads_of_switch (fun _ => false) (show true ≠ false by decide)
  have middle : Reads (thirdCase (U := U)) u .attack .first :=
    reads_of_switch (fun _ => false) (show true ≠ false by decide)
  have start : Reads (thirdCase (U := U)) u .first .x :=
    reads_of_switch (fun _ => false) (show false ≠ true by decide)
  refine ⟨false, setOne .second false, works_iff.mpr ⟨.pair (by decide) (by decide) ?_ ?_ ?_ ?_ ?_,
    .step start (onPath_algorithms (p' := false) (also_other _ _ (by decide)) ?_ ?_
      (.step middle (onPath_algorithms (p' := true) rfl ?_ ?_ (.direct last)) (.direct last)))
      (.step middle (onPath_algorithms (p' := true) (also_other _ _ (by decide)) ?_ ?_
        (.direct last)) (.direct last))⟩, ?_⟩
  · simp [Model.actual, thirdCase_values]
  · simp [Model.actual, thirdCase_values, setOne, also_ite]
  · simp [Model.actual, thirdCase_values, setOne, also_ite]
  · simp [Model.actual, thirdCase_values, setOne, also_ite]
  · intro v
    simp [Model.actual, thirdCase_values, setOne, also_ite]
  · simp [Model.actual, thirdCase_values, setOne, also_ite]
  · simp [Model.actual, thirdCase_values, setOne, also_ite]
  · simp [Model.actual, thirdCase_values, also_ite]
  · simp [Model.actual, thirdCase_values, setOne, also_ite]
  · simp [Model.actual, thirdCase_values, setOne, also_ite]
  · simp [Model.actual, thirdCase_values, setOne, also_ite]
  · -- without the first pill, only an attack could change the outcome, and it does so alone
    rintro ⟨x'', w, -, works⟩
    obtain ⟨other, ⟨-, hy⟩, keeps, changes, least⟩ := (works_iff.mp works).1.of_fix
    obtain rfl : x'' = true := (Bool.eq_false_or_eq_true x'').resolve_right other
    have h₁ : w .first = none := Classical.byContradiction fun n => by
      have := keeps .first n
      simp [thirdCase_values, setOne, also_ite] at this
    have h₂ : w .attack ≠ none := fun h =>
      changes (by simp [Model.actual, thirdCase_values, also_ite, h₁, h, hy])
    have := least (setOne .attack true) (also_other _ _ (by decide))
      (fun k hk => by rw [setOne_support hk]; exact h₂)
    simp [Model.actual, thirdCase_values, setOne, also_ite] at this

/-- In the printed reading, the first pill is no productive actual cause in the third story. Every
path ends with the attack, which needs no witness. But the pill needs one. -/
theorem third_spared (u : U) : ¬ Productive .printed (thirdCase (U := U)) u .x .y := by
  rintro ⟨x', w, works, -⟩
  obtain ⟨dep, path⟩ := works_iff.mp works
  obtain rfl : x' = false := dep.off (by simp [Model.actual, thirdCase_values])
  obtain ⟨p, reads, hp⟩ := path.last
  obtain rfl := thirdCase_reads reads
  obtain ⟨-, o⟩ := hp.resolve_left (by decide)
  have off : (thirdCase (U := U)).actual u .attack = false := by
    simp [Model.actual, thirdCase_values]
  have moves := o.2.1
  rw [off] at moves
  have on := (Bool.eq_false_or_eq_true _).resolve_right moves
  obtain rfl := o.empty (by
    rw [on]
    simp [Model.actual, thirdCase_values, setOne, also_ite])
  exact dep.changes (by simp [Model.actual, thirdCase_values, also_ite])

/-- **Clarke's three cases.** The third model refines the other two. All three versions of the
Halpern-Pearl definition say in each of the three models that `x` alone is a cause of the outcome.
For productive actual causation, the algorithms say no, yes and yes. The printed text says no in
all three. -/
theorem clarke_cases (u : U) :
    (Refines MintCase.inThird (thirdCase (U := U)) mintCase ∧
      Refines PillCase.inThird (thirdCase (U := U)) pillCase) ∧
    (∀ v : Version, v.Cause (mintCase (U := U)) u (fun k => k = .x) .y ∧
      v.Cause (pillCase (U := U)) u (fun k => k = .x) .y ∧
      v.Cause (thirdCase (U := U)) u (fun k => k = .x) .y) ∧
    (¬ Productive .algorithms (mintCase (U := U)) u .x .y ∧
      Productive .algorithms (pillCase (U := U)) u .x .y ∧
      Productive .algorithms (thirdCase (U := U)) u .x .y) ∧
    (¬ Productive .printed (mintCase (U := U)) u .x .y ∧
      ¬ Productive .printed (pillCase (U := U)) u .x .y ∧
      ¬ Productive .printed (thirdCase (U := U)) u .x .y) :=
  ⟨thirdCase_refines, fun v => clarke_versions v u,
    ⟨mint_spared _ u, pill_blamed u, third_blamed u⟩, mint_spared _ u, pill_spared u,
    third_spared u⟩

end

end WhichStep.Structural
