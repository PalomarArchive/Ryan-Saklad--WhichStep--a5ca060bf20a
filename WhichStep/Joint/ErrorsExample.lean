module

public import WhichStep.Basic.Probability
public import WhichStep.Joint.ErrorsStatement

/-! # Ten copies: a no that rests on many answers

The variable `x` is on and has `n` copies. The outcome `y` is looked up in a table with one entry
for each of the `2 ^ n` combinations of values of the copies. In the model all entries are `true`,
so `x` does not matter. In the true model each entry is wrong with probability `p`, independently of
the others. Then each single run is wrong with probability at most `p`. But `x` alone becomes a
cause of `y` as soon as one entry differs from the actual one, because the copies can be held. For
`n = 10` and `p = 0.001` this has probability 0.641. The but-for test looks at two entries only. Its
verdict changes with probability 0.002 (`TenCopies`).
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory ProbabilityTheory Structural Basic.Probability

/-- The variable `x`, its `n` copies and the outcome `y`. -/
inductive Copied (n : ℕ)
  | x
  | copy (i : Fin n)
  | y

/-- The variable `x` is on, and each copy has the value of `x`. The value of `y` is the entry of the
table `t` for the values of the copies. -/
def copied (n : ℕ) (t : (Fin n → Bool) → Bool) : Model Unit (Copied n) (fun _ => Bool) where
  rank | .x => 0 | .copy _ => 1 | .y => 2
  eqn _ i a := match i with
    | .x => true
    | .copy _ => a .x (by show 0 < 1; decide)
    | .y => t fun i => a (.copy i) (by show 1 < 2; decide)

/-- The law of the true table. Each entry is `false` with probability `p` and `true` otherwise. The
entries are independent. -/
noncomputable def tableLaw (n : ℕ) (p : unitInterval) : Measure ((Fin n → Bool) → Bool) :=
  Measure.pi fun _ => bernoulliMeasure false true p

/-- **A no can rest on many answers.** In the model with the table `true`, neither the modified
definition nor the but-for test blames `x`. Let each entry of the true table be wrong with
probability `p`, independently of the others.

* Every intervention gives a wrong result with probability at most `p`.
* The variable `x` alone is a cause of `y` with probability `1 - (1 - p) ^ 2 ^ n - p ^ 2 ^ n`.
* It alone could have changed `y` with probability `2 * p * (1 - p)`.

For `n = 10` and `p = 0.001` these are 0.641 and 0.002, rounded to three digits. -/
def TenCopies : Prop :=
  (∀ n : ℕ, ¬ CauseAlone (copied n fun _ => true) () .x .y ∧
    ¬ CanChange (copied n fun _ => true) () (fun k => k = .x) .y) ∧
  (∀ (n : ℕ) (p : unitInterval),
    (∀ d, (tableLaw n p).real {t | ∃ k, (copied n t).solve () d k ≠
      (copied n fun _ => true).solve () d k} ≤ p) ∧
    (tableLaw n p).real {t | CauseAlone (copied n t) () .x .y} =
      1 - (1 - (p : ℝ)) ^ 2 ^ n - (p : ℝ) ^ 2 ^ n ∧
    (0 < n → (tableLaw n p).real {t | CanChange (copied n t) () (fun k => k = .x) .y} =
      2 * p * (1 - p))) ∧
  ∀ p : unitInterval, (p : ℝ) = 0.001 →
    |(tableLaw 10 p).real {t | CauseAlone (copied 10 t) () .x .y} - 0.641| < 0.0005 ∧
    |(tableLaw 10 p).real {t | CanChange (copied 10 t) () (fun k => k = .x) .y} - 0.002| < 0.0005

section

variable {n : ℕ} (t : (Fin n → Bool) → Bool) (d : Act fun _ : Copied n => Bool)

/-- The value of `x` when it is not set. -/
theorem copied_x (h : d .x = none) : (copied n t).solve () d .x = true := by
  rw [Model.solve_free _ h]; rfl

/-- The value of a copy that is not set. -/
theorem copied_copy (i : Fin n) (h : d (.copy i) = none) :
    (copied n t).solve () d (.copy i) = (copied n t).solve () d .x := by
  rw [Model.solve_free _ h]; rfl

/-- The value of `y` when it is not set. -/
theorem copied_y (h : d .y = none) :
    (copied n t).solve () d .y = t fun i => (copied n t).solve () d (.copy i) := by
  rw [Model.solve_free _ h]; rfl

/-- The actual value of `y` is the entry for copies that are all on. -/
theorem copied_actual : (copied n t).actual () .y = t fun _ => true := by
  refine (copied_y t _ rfl).trans (congrArg t (funext fun i => ?_))
  exact (copied_copy t _ i rfl).trans (copied_x t _ rfl)

/-- The table does not matter for `x` and its copies. -/
theorem copied_same (t' : (Fin n → Bool) → Bool) {k : Copied n} (h : k ≠ .y) :
    (copied n t).solve () d k = (copied n t').solve () d k := by
  have x : (copied n t).solve () d .x = (copied n t').solve () d .x := by
    cases hd : d .x with
    | some v => rw [Model.solve_set _ hd, Model.solve_set _ hd]
    | none => rw [copied_x t d hd, copied_x t' d hd]
  cases k with
  | x => exact x
  | y => exact absurd rfl h
  | copy i =>
    cases hd : d (.copy i) with
    | some v => rw [Model.solve_set _ hd, Model.solve_set _ hd]
    | none => rw [copied_copy t d i hd, copied_copy t' d i hd, x]

end

/-- **When `x` is a cause.** The copies can be held one by one. So `x` alone is a cause of `y`
exactly if the table has two different entries. -/
theorem copied_cause {n : ℕ} (t : (Fin n → Bool) → Bool) :
    CauseAlone (copied n t) () .x .y ↔ ∃ z z', t z ≠ t z' := by
  have ne : (Copied.x : Copied n) ≠ .y := nofun
  refine (Version.single ne).trans ⟨?_, ?_⟩
  · rintro ⟨d, budget, change⟩
    have change : (copied n t).solve () d .y ≠ (copied n t).actual () .y := change
    rcases (budget .y).resolve_left nofun with h | h
    · rw [copied_y t d h, copied_actual] at change
      exact ⟨_, _, change⟩
    · exact absurd (Model.solve_set _ h) change
  · rintro ⟨z, z', ne⟩
    obtain ⟨z, hz⟩ : ∃ z, t z ≠ t fun _ => true := by
      by_contra none_
      push Not at none_
      exact ne ((none_ z).trans (none_ z').symm)
    -- turn `x` off and hold the copies that are on in `z`
    let d : Act fun _ : Copied n => Bool := fun
      | .x => some false
      | .copy i => if z i then some true else none
      | .y => none
    have copies : ∀ i, (copied n t).solve () d (.copy i) = z i := by
      intro i
      cases hz : z i with
      | true => exact Model.solve_set _ (show (if z i then some true else none) = _ by rw [hz]; rfl)
      | false =>
        rw [copied_copy t d i (show (if z i then some true else none) = _ by rw [hz]; rfl)]
        exact Model.solve_set _ rfl
    have on : ∀ i, (copied n t).actual () (.copy i) = true := fun i =>
      (copied_copy t _ i rfl).trans (copied_x t _ rfl)
    refine ⟨d, fun k => ?_, fun keeps => hz ?_⟩
    · cases k with
      | x => exact .inl rfl
      | y => exact .inr (.inl rfl)
      | copy i =>
        right
        show (if z i then some true else none) = none ∨
          (if z i then some true else none) = some ((copied n t).actual () (.copy i))
        rw [on]
        cases z i
        · exact .inl rfl
        · exact .inr rfl
    · have keeps : (copied n t).solve () d .y = (copied n t).actual () .y := keeps
      rw [copied_y t d rfl, copied_actual, funext copies] at keeps
      exact keeps

/-- **When `x` alone could have changed `y`.** The but-for test compares two entries. -/
theorem copied_butFor {n : ℕ} (t : (Fin n → Bool) → Bool) :
    CanChange (copied n t) () (fun k => k = .x) .y ↔ t (fun _ => false) ≠ t fun _ => true := by
  constructor
  · rintro ⟨d, off, change⟩
    have copies : ∀ i, (copied n t).solve () d (.copy i) = (copied n t).solve () d .x :=
      fun i => copied_copy t d i (off _ nofun)
    rw [copied_y t d (off _ nofun), copied_actual, funext copies] at change
    cases hx : (copied n t).solve () d .x with
    | true => rw [hx] at change; exact absurd rfl change
    | false => rw [hx] at change; exact change
  · intro ne
    let d : Act fun _ : Copied n => Bool := fun | .x => some false | _ => none
    refine ⟨d, fun k hk => ?_, ?_⟩
    · cases k with
      | x => exact absurd rfl hk
      | _ => rfl
    · have copies : ∀ i, (copied n t).solve () d (.copy i) = false := fun i =>
        (copied_copy t d i rfl).trans (Model.solve_set _ rfl)
      rw [copied_y t d rfl, copied_actual, funext copies]
      exact ne

section

variable (n : ℕ) (p : unitInterval)

instance : IsProbabilityMeasure (tableLaw n p) := by
  unfold tableLaw; infer_instance

/-- An entry is wrong with probability `p`. -/
theorem entry_false : (bernoulliMeasure false true p).real {false} = p :=
  bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton false) (by simp) (by simp)

/-- An entry is right with probability `1 - p`. -/
theorem entry_true : (bernoulliMeasure false true p).real {true} = 1 - p :=
  bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton true) (by simp) (by simp)

/-- A single entry of the table has the law of an entry. -/
theorem table_entry (z : Fin n → Bool) (b : Bool) :
    (tableLaw n p).real {t | t z = b} = (bernoulliMeasure false true p).real {b} :=
  (measurePreserving_eval (fun _ : Fin n → Bool => bernoulliMeasure false true p)
    z).measureReal_preimage (measurableSet_singleton b).nullMeasurableSet

/-- Two different entries are independent. -/
theorem table_two_entries {z z' : Fin n → Bool} (ne : z ≠ z') (b b' : Bool) :
    (tableLaw n p).real {t | t z = b ∧ t z' = b'} =
      (bernoulliMeasure false true p).real {b} * (bernoulliMeasure false true p).real {b'} := by
  have box : {t : (Fin n → Bool) → Bool | t z = b ∧ t z' = b'} =
      Set.pi Set.univ fun w => if w = z then {b} else if w = z' then {b'} else Set.univ := by
    ext t
    constructor
    · rintro ⟨h, h'⟩ w -
      by_cases hw : w = z
      · subst hw; simpa using h
      · by_cases hw' : w = z'
        · subst hw'; simpa [hw] using h'
        · simp [hw, hw']
    · intro h
      have one := h z trivial
      have two := h z' trivial
      simp only [ne.symm, ite_true, ite_false, Set.mem_singleton_iff] at one two
      exact ⟨one, two⟩
  rw [box, measureReal_def, tableLaw, Measure.pi_pi, Finset.prod_eq_mul z z' ne
    (fun w _ h => by simp [h.1, h.2]) (by simp) (by simp)]
  simp [ne.symm, measureReal_def, ENNReal.toReal_mul]

/-- Every intervention gives a wrong result with probability at most `p`. -/
theorem copied_right (d : Act fun _ : Copied n => Bool) :
    (tableLaw n p).real {t | ∃ k, (copied n t).solve () d k ≠
      (copied n fun _ => true).solve () d k} ≤ p := by
  let z : Fin n → Bool := fun i => (copied n fun _ => true).solve () d (.copy i)
  refine (measureReal_mono (μ := tableLaw n p) (s₂ := {t | t z = false}) ?_).trans_eq
    ((table_entry n p z false).trans (entry_false p))
  rintro t ⟨k, hk⟩
  have hy : k = .y := by_contra fun h => hk (copied_same t d _ h)
  subst hy
  cases hd : d .y with
  | some v => exact absurd ((Model.solve_set _ hd).trans (Model.solve_set _ hd).symm) hk
  | none =>
    rw [copied_y t d hd, copied_y _ d hd,
      funext fun i => copied_same t d (fun _ => true) (k := .copy i) nofun] at hk
    exact Bool.eq_false_of_not_eq_true hk

/-- The probability that `x` becomes a cause. -/
theorem cause_by_error : (tableLaw n p).real {t | CauseAlone (copied n t) () .x .y} =
    1 - (1 - (p : ℝ)) ^ 2 ^ n - (p : ℝ) ^ 2 ^ n := by
  have event : {t : (Fin n → Bool) → Bool | CauseAlone (copied n t) () .x .y} =
      ({fun _ => true} ∪ {fun _ => false})ᶜ := by
    ext t
    refine (copied_cause t).trans ⟨?_, fun h => ?_⟩
    · rintro ⟨z, z', ne⟩ (h | h) <;> exact ne (by rw [show t = _ from h])
    · by_contra same
      push Not at same
      apply h
      cases hz : t fun _ => false with
      | true => exact .inl (funext fun z => (same z _).trans hz)
      | false => exact .inr (funext fun z => (same z _).trans hz)
  have one : ∀ b, (tableLaw n p).real {fun _ => b} =
      (bernoulliMeasure false true p).real {b} ^ 2 ^ n := by
    intro b
    rw [tableLaw, measureReal_pi_singleton, tensor, Finset.prod_const, Finset.card_univ]
    simp
  have disjoint : Disjoint ({fun _ => true} : Set ((Fin n → Bool) → Bool)) {fun _ => false} :=
    Set.disjoint_singleton.mpr fun h => nomatch congrFun h fun _ => true
  rw [event, probReal_compl_eq_one_sub ((measurableSet_singleton _).union
    (measurableSet_singleton _)), measureReal_union disjoint (measurableSet_singleton _),
    one, one, entry_true, entry_false]
  ring

/-- The probability that `x` alone could have changed `y`. -/
theorem butFor_by_error (hn : 0 < n) :
    (tableLaw n p).real {t | CanChange (copied n t) () (fun k => k = .x) .y} =
      2 * p * (1 - p) := by
  have ne : (fun _ : Fin n => false) ≠ fun _ => true := fun h => nomatch congrFun h ⟨0, hn⟩
  have event : {t : (Fin n → Bool) → Bool | CanChange (copied n t) () (fun k => k = .x) .y} =
      {t | t (fun _ => false) = false ∧ t (fun _ => true) = true} ∪
        {t | t (fun _ => false) = true ∧ t (fun _ => true) = false} := by
    ext t
    refine (copied_butFor t).trans ?_
    show _ ↔ (_ ∧ _) ∨ (_ ∧ _)
    cases t fun _ => false <;> cases t fun _ => true <;> simp
  have disjoint : Disjoint
      {t : (Fin n → Bool) → Bool | t (fun _ => false) = false ∧ t (fun _ => true) = true}
      {t | t (fun _ => false) = true ∧ t (fun _ => true) = false} :=
    Set.disjoint_left.mpr fun t h h' => nomatch h.1.symm.trans h'.1
  rw [event, measureReal_union disjoint (Set.toFinite _).measurableSet,
    table_two_entries n p ne, table_two_entries n p ne, entry_true, entry_false]
  ring

end

set_option exponentiation.threshold 4000 in
/-- **Ten copies.** See `TenCopies`. -/
theorem ten_copies : TenCopies := by
  refine ⟨fun n => ⟨fun h => ?_, fun h => ?_⟩, fun n p => ⟨copied_right n p, cause_by_error n p,
    butFor_by_error n p⟩, fun p hp => ?_⟩
  · obtain ⟨_, _, ne⟩ := (copied_cause _).mp h
    exact ne rfl
  · exact (copied_butFor _).mp h rfl
  · rw [cause_by_error, butFor_by_error 10 p (by norm_num), hp]
    constructor <;> norm_num [abs_lt]

end WhichStep.Joint
