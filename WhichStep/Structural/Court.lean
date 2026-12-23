module

public import WhichStep.Structural.TwoLamps

/-! # A car with bad brakes that nobody pressed

A company rents out a car with bad brakes, and the driver hits someone without pressing them. The
victim is safe only if the brakes are good and the driver presses them. This is the lamp with two
switches: `company` says that the brakes are bad, `driver` says that he does not press them, and
each of the two is enough for the harm.

Two true variables can be added. One says that the brakes fail when pressed, the other that good
brakes stay unused. In the first model, all three versions of the Halpern-Pearl definition blame
the driver alone, and in the second they blame the company alone (`court_case`). The reason is
that in `lampVia` the direct switch is the only cause (`via_only_cause_in_all`).
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

variable {U : Type}

/-! ## The only cause -/

/-- In all three versions, the variable between the backup switch and the light belongs to no
cause of the light. -/
theorem via_not_blamed (v : Version) (u : U) :
    ¬ v.Blames (lampVia (U := U)) u .via .lit := by
  rintro ⟨C, c, hv⟩
  -- a cause with `via` does not contain the direct switch
  have hd : ¬ C .direct := fun h => absurd ((iff_of_eq (congrFun
    (c.alone h (via_verdicts v u).1.2.1) .via)).mp hv) (by decide)
  obtain ⟨w, h⟩ := Version.to_original c.2.1
  obtain ⟨x, hx⟩ := h.changes
  have wl : w .lit = none := h.others _ (.inr rfl)
  rw [lampVia_actual, lampVia_lit u _ ((ite_eq_right c.1).trans wl)] at hx
  -- so the contingency turns the direct switch off
  have off := (Bool.or_eq_false_iff.mp ((Bool.not_eq_true _).mp hx)).1
  have wd : w .direct = some false := by
    have e : setGroup C x w .direct = w .direct := ite_eq_right hd
    cases q : w .direct with
    | none => exact absurd ((lampVia_direct u _ (e.trans q)).symm.trans off) (by decide)
    | some b => exact congrArg some ((Model.solve_set _ (e.trans q)).symm.trans off)
  -- but then the lamp is dark while `via` is off
  have safe := h.safe (fun _ => False)
  rw [lampVia_actual, lampVia_lit u _ (reset_free c.1 wl id),
    Model.solve_set _ (reset_set hd wd trivial), Model.solve_set _ (reset_group hv),
    lampVia_actual] at safe
  exact absurd safe (by decide)

/-- **The direct switch is the only cause.** In all three versions, it alone is a cause of the
light, and there is no other cause. -/
theorem via_only_cause_in_all (v : Version) (u : U) (C : Via → Prop) :
    v.Cause (lampVia (U := U)) u C .lit ↔ C = fun k => k = .direct := by
  obtain ⟨cause, backup⟩ := via_verdicts (U := U) v u
  refine ⟨fun c => ?_, fun q => q ▸ cause⟩
  obtain ⟨k, hk, _⟩ := Version.member c.2.1 c.1
  refine c.alone ?_ cause.2.1
  cases k with
  | direct => exact hk
  | backup => exact absurd ⟨C, c, hk⟩ backup
  | via => exact absurd ⟨C, c, hk⟩ (via_not_blamed v u)
  | lit => exact absurd hk c.1

/-- The same holds for `lampVia` with new names. -/
theorem NewNames.only_cause {κ : Type} {f : Via → κ} {N : Model U κ (fun _ => Bool)}
    (h : NewNames f N lampVia) (v : Version) (u : U) (C : κ → Prop) :
    v.Cause N u C (f .lit) ↔ C = fun k => k = f .direct := by
  refine (h.cause v u C .lit).trans ((via_only_cause_in_all v u _).trans ⟨fun q => ?_, fun q => ?_⟩)
  · funext k
    obtain ⟨i, rfl⟩ := h.onto k
    exact (congrFun q i).trans (propext ⟨congrArg f, h.inj _ _⟩)
  · funext i
    exact (congrFun q (f i)).trans (propext ⟨h.inj _ _, congrArg f⟩)

/-! ## The court case -/

/-- The company, the driver, the brakes that fail when pressed, and the harm. -/
inductive CourtBrakes | company | driver | brakesFail | harm
  deriving DecidableEq

/-- The company, the driver, the good brakes that stay unused, and the harm. -/
inductive CourtUnused | company | driver | goodUnused | harm
  deriving DecidableEq

/-- **The brakes fail when pressed.** The company provides bad brakes, and the driver does not
press them. The brakes fail if they are bad and the driver presses them. The harm occurs if the
driver does not press them or if they fail. -/
def courtBrakes : Model U CourtBrakes (fun _ => Bool) where
  rank | .driver => 0 | .company => 1 | .brakesFail => 2 | .harm => 3
  eqn _ i a := match i with
    | .company => true
    | .driver => true
    | .brakesFail => a .company (by decide) && !a .driver (by decide)
    | .harm => a .driver (by decide) || a .brakesFail (by decide)

/-- **Good brakes stay unused.** The company provides bad brakes, and the driver does not press
them. Good brakes stay unused if the driver does not press them and they are not bad. The harm
occurs if the brakes are bad or if good brakes stay unused. -/
def courtUnused : Model U CourtUnused (fun _ => Bool) where
  rank | .company => 0 | .driver => 1 | .goodUnused => 2 | .harm => 3
  eqn _ i a := match i with
    | .company => true
    | .driver => true
    | .goodUnused => a .driver (by decide) && !a .company (by decide)
    | .harm => a .company (by decide) || a .goodUnused (by decide)

/-- The places of the two switches and of the light in the first model. -/
def Lamp.inBrakes : Lamp → CourtBrakes
  | .a => .company | .b => .driver | .lit => .harm

/-- The places of the two switches and of the light in the second model. -/
def Lamp.inUnused : Lamp → CourtUnused
  | .a => .company | .b => .driver | .lit => .harm

/-- In the first model, the driver is the direct switch and the company the backup. -/
def Via.inBrakes : Via → CourtBrakes
  | .direct => .driver | .backup => .company | .via => .brakesFail | .lit => .harm

/-- In the second model, the company is the direct switch and the driver the backup. -/
def Via.inUnused : Via → CourtUnused
  | .direct => .company | .backup => .driver | .via => .goodUnused | .lit => .harm

/-- The first model is `lampVia` with new names. -/
theorem brakes_names : NewNames Via.inBrakes (courtBrakes (U := U)) lampVia where
  inj := by intro i j; cases i <;> cases j <;> decide
  onto := by
    intro k
    cases k with
    | company => exact ⟨.backup, rfl⟩
    | driver => exact ⟨.direct, rfl⟩
    | brakesFail => exact ⟨.via, rfl⟩
    | harm => exact ⟨.lit, rfl⟩
  rank := by intro i; cases i <;> rfl
  eqn := by intro u i s; cases i <;> rfl

/-- The second model is `lampVia` with new names. -/
theorem unused_names : NewNames Via.inUnused (courtUnused (U := U)) lampVia where
  inj := by intro i j; cases i <;> cases j <;> decide
  onto := by
    intro k
    cases k with
    | company => exact ⟨.direct, rfl⟩
    | driver => exact ⟨.backup, rfl⟩
    | goodUnused => exact ⟨.via, rfl⟩
    | harm => exact ⟨.lit, rfl⟩
  rank := by intro i; cases i <;> rfl
  eqn := by intro u i s; cases i <;> rfl

/-- **The court case.** Both models refine the lamp with two switches, in which the company and
the driver stand for the switches and the harm for the light. In the first model, the brakes fail
when pressed. Then the driver alone is the only cause of the harm in all three versions of the
Halpern-Pearl definition. In the second model, good brakes stay unused. Then the company alone is
the only cause of the harm in all three versions. -/
theorem court_case (v : Version) (u : U) :
    (Refines Lamp.inBrakes (courtBrakes (U := U)) lamp ∧
      ∀ C, v.Cause (courtBrakes (U := U)) u C .harm ↔ C = fun k => k = .driver) ∧
    (Refines Lamp.inUnused (courtUnused (U := U)) lamp ∧
      ∀ C, v.Cause (courtUnused (U := U)) u C .harm ↔ C = fun k => k = .company) := by
  refine ⟨⟨?_, brakes_names.only_cause v u⟩, ⟨?_, unused_names.only_cause v u⟩⟩
  · have h : Lamp.inBrakes = fun i => Via.inBrakes (Lamp.inSecond i) := by
      funext i; cases i <;> rfl
    rw [h]
    exact Refines.trans (brakes_names (U := U)).inj brakes_names.refines
      (lampVia_refines (.inr rfl))
  · have h : Lamp.inUnused = fun i => Via.inUnused (Lamp.inFirst i) := by
      funext i; cases i <;> rfl
    rw [h]
    exact Refines.trans (unused_names (U := U)).inj unused_names.refines
      (lampVia_refines (.inl rfl))

end WhichStep.Structural
