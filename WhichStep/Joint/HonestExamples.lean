module

public import WhichStep.Joint.Contingency
public import WhichStep.Joint.HonestExamplesStatement
public import WhichStep.Joint.HonestSingles
public import WhichStep.Joint.ToolLogged

/-! # Proofs of the three limits, and the three-bit example with an honest grader

The older definitions may set the other step to one. Then a change of the proposed step succeeds,
and every restoration of the proposed step fails again, since the grader reads the transcript.
-/

@[expose] public section

namespace WhichStep.Joint.HonestExamples

open Basic.Sequence Basic.Probability
open Structural

/-- Two fair bits form a kernel. -/
theorem fair_rows : IsRowStochastic fair :=
  fun _ => ⟨fun _ => by norm_num [fair], by simp [fair]⟩

/-- After every history each bit is possible. -/
theorem fair_pos (h : List Bool) (a : Bool) : 0 < fair h a := by norm_num [fair]

/-- Before the first step nothing has happened. -/
theorem before_first {T : ℕ} (x : Fin (T + 1) → Bool) : before [] x 0 = [] := before_zero [] x

/-- If success needs a one at the first step, the second step cannot repair the record `0 0`. -/
theorem second_fails {K : TokenKernel Bool} {g : List Bool → Bool} (hK : IsRowStochastic K)
    (hs : Observed K zeros) (needs : ∀ x : Fin 2 → Bool, g (List.ofFn x) = true → x 0 = true) :
    ¬ Can K zeros g {1} 2 [] 1 := by
  have fail : g (List.ofFn zeros) = false := by
    by_contra win
    exact absurd (needs zeros (Bool.eq_true_of_not_eq_false win)) (by decide)
  have test := can_route (C := {1}) hK hs fail
  rw [Finset.card_singleton] at test
  rw [test]
  rintro ⟨x, win, walk⟩
  have low := route_start walk 1 (fun j lt => .inl (by simpa using lt.ne)) 0 (by decide)
  exact absurd ((needs x win).symm.trans low) (by decide)

/-- A single zero makes the grade of two bits zero. -/
theorem both_false (x : Fin 2 → Bool) (i : Fin 2) (low : x i = false) :
    both (List.ofFn x) = false := by
  fin_cases i
  · simp [both, List.ofFn_succ, show x 0 = false from low]
  · simp [both, List.ofFn_succ, show x 1 = false from low]

/-- Two ones are accepted. -/
theorem both_true : both (List.ofFn fun _ : Fin 2 => true) = true := by decide

/-- The grade `first` reads the first step. -/
theorem first_eq (x : Fin 2 → Bool) : first (List.ofFn x) = x 0 := by
  simp [first, List.ofFn_succ]

/-! ### The order of the steps -/

/-- The second step comes first, then the added bit, which copies it, then the first step and the
outcome. The first step is one if the second one is one while the added bit is zero, and otherwise
it is the first drawn bit. -/
def reversed : Model (Bool × Bool) (Option (Fin 2) ⊕ Unit)
    (Sum.elim (Value Bool) (fun _ => Bool)) where
  rank
    | .inl (some 1) => 0
    | .inr () => 1
    | .inl (some 0) => 2
    | .inl none => 3
  eqn c
    | .inl (some 1) => fun _ => c.2
    | .inr () => fun z => z (.inl (some 1)) (by decide)
    | .inl (some 0) => fun z =>
        (z (.inl (some 1)) (by decide) && !(z (.inr ()) (by decide))) || c.1
    | .inl none => fun z => first (List.ofFn fun i : Fin 2 =>
        z (.inl (some i)) (by fin_cases i <;> decide))

section Reversed

variable (c : Bool × Bool) (d : Act (Sum.elim (Value Bool (T := 2)) (fun _ : Unit => Bool)))

/-- The value of the second step under any intervention. -/
theorem reversed_second :
    reversed.solve c d (.inl (some 1)) = (d (.inl (some 1))).getD c.2 := by
  conv_lhs => rw [Model.solve]
  rfl

/-- The value of the added bit under any intervention. -/
theorem reversed_bit :
    reversed.solve c d (.inr ()) = (d (.inr ())).getD (reversed.solve c d (.inl (some 1))) := by
  conv_lhs => rw [Model.solve]
  rfl

/-- The value of the first step under any intervention. -/
theorem reversed_first : reversed.solve c d (.inl (some 0)) = (d (.inl (some 0))).getD
    ((reversed.solve c d (.inl (some 1)) && !(reversed.solve c d (.inr ()))) || c.1) := by
  conv_lhs => rw [Model.solve]
  rfl

/-- The value of the outcome under any intervention. -/
theorem reversed_outcome : reversed.solve c d (.inl none) = (d (.inl none)).getD
    (first (List.ofFn fun i : Fin 2 => reversed.solve c d (.inl (some i)))) := by
  conv_lhs => rw [Model.solve]
  rfl

end Reversed

/-- With the added bit free, the reversed model predicts every intervention on the steps like the
implementation does. -/
theorem reversed_refines :
    Refines (Sum.inl (α := Option (Fin 2))) reversed (implementation first) := by
  intro c d D lift i
  have free : D (.inr ()) = none := lift.2 _ (by intro k eq; cases eq)
  refine congrFun (Model.solve_unique (implementation first) c d
    (fun i => reversed.solve c D (.inl i)) ?_) i
  rintro (_ | j)
  · rw [reversed_outcome, lift.1 none]
    rfl
  · fin_cases j
    · change reversed.solve c D (.inl (some 0)) = (d (some 0)).getD c.1
      rw [reversed_first, reversed_bit, free, lift.1 (some 0)]
      cases reversed.solve c D (.inl (some 1)) <;> rfl
    · change reversed.solve c D (.inl (some 1)) = (d (some 1)).getD c.2
      rw [reversed_second, lift.1 (some 1)]

/-- Faithfulness at the contexts of one implementation does not force the order of the steps. -/
theorem order_matters : OrderMatters := by
  refine ⟨second_fails fair_rows (fun i => fair_pos _ _) fun x win => ?_, ⟨reversed,
    reversed_refines, fun c d => ⟨fun free => ?_, fun i _ => fair_pos _ _⟩, by decide, ?_⟩,
    fun ν W N ref => chronological N ref 0 1 (by decide)⟩
  · rwa [first_eq] at win
  · rw [reversed_outcome, free]
    rfl
  · let d : Act (Sum.elim (Value Bool (T := 2)) (fun _ : Unit => Bool))
      | .inl (some 1) => some true
      | .inr () => some false
      | .inl (some 0) => none
      | .inl none => none
    have low (i : Fin 2) : reversed.actual (false, false) (.inl (some i)) = false := by
      have second : reversed.actual (false, false) (.inl (some 1)) = false := reversed_second _ _
      fin_cases i
      · refine (reversed_first _ _).trans ?_
        rw [show reversed.solve (false, false) (fun _ => none) (.inl (some 1)) = false from second]
        rfl
      · exact second
    refine ⟨d, ?_, ?_⟩
    · rintro ((_ | i) | _)
      · exact .inr (.inl rfl)
      · fin_cases i
        · exact .inr (.inl rfl)
        · exact .inl ⟨some 1, by simp [group], rfl⟩
      · have bit : reversed.actual (false, false) (.inr ()) = false :=
          (reversed_bit (false, false) fun _ => none).trans (low 1)
        exact .inr (.inr (congrArg some bit.symm))
    · change reversed.solve (false, false) d (.inl none) ≠
        reversed.actual (false, false) (.inl none)
      have high : reversed.solve (false, false) d (.inl (some 0)) = true := by
        rw [reversed_first, reversed_second, reversed_bit]
        rfl
      have before_change : reversed.actual (false, false) (.inl none) = false := by
        refine (reversed_outcome _ _).trans ?_
        rw [show (fun i : Fin 2 => reversed.solve (false, false) (fun _ => none) (.inl (some i))) =
          fun _ => false from funext low]
        rfl
      rw [before_change, reversed_outcome]
      change first (List.ofFn fun i : Fin 2 => reversed.solve (false, false) d (.inl (some i))) ≠
        false
      intro same
      exact Bool.false_ne_true (same.symm.trans ((first_eq _).trans high))

/-! ### The older contingencies -/

/-- In an honest refinement of two bits that must both be one, each step is a cause on its own under
both older definitions, at every table compatible with the record. The contingency sets the other
step to one. -/
theorem older_cause {K : TokenKernel Bool} {ν : Type} {W : ν → Type}
    {N : Model (List Bool → Bool) (Option (Fin 2) ⊕ ν) (Sum.elim (Value Bool) W)}
    (ref : Refines (Sum.inl (α := Option (Fin 2))) N (model 2 both)) (honest : Honest K both N)
    {u : List Bool → Bool} (valid : Legal K zeros u) (i : Fin 2) {v : Version}
    (older : v ≠ .modified) : v.Cause N u (fun k => k = .inl (some i)) (.inl none) := by
  classical
  have grade := honest u fun h lt => (valid.1 h lt).1
  have base : N.actual u (.inl none) = false :=
    (recorded_result ref valid).trans (both_false zeros 0 rfl)
  let w : Act (Sum.elim (Value Bool (T := 2)) W)
    | .inl (some k) => if k = i then none else some true
    | .inl none => none
    | .inr _ => none
  let c : (k : Option (Fin 2) ⊕ ν) → Sum.elim (Value Bool) W k
    | .inl (some _) => true
    | .inl none => false
    | .inr a => N.actual u (.inr a)
  let C : Option (Fin 2) ⊕ ν → Prop := fun k => k = .inl (some i)
  have out : ¬ C (.inl none) := by simp [C]
  have safe (P Z : Option (Fin 2) ⊕ ν → Prop) :
      N.solve u (reset N u C w P Z) (.inl none) = N.actual u (.inl none) := by
    by_cases back : Z (.inl none)
    · exact N.solve_set (reset_back out rfl back)
    · have low : N.solve u (reset N u C w P Z) (.inl (some i)) = N.actual u (.inl (some i)) :=
        N.solve_set (reset_group (show C (.inl (some i)) from rfl))
      rw [(grade _).1 (reset_free out rfl back), base]
      exact both_false _ i (low.trans (recorded_step ref valid i))
  have updated : Version.updated.Passes N u C (.inl none) := by
    refine ⟨w, ⟨?_, ⟨c, ?_⟩, safe _⟩, safe⟩
    · rintro k (rfl | rfl)
      · exact ite_eq_left rfl
      · rfl
    · have high (k : Fin 2) : transcript N u (setGroup C c w) k = true := by
        refine N.solve_set ?_
        by_cases eq : k = i
        · exact ite_eq_left (show C (.inl (some k)) by rw [eq])
        · exact (ite_eq_right (show ¬ C (.inl (some k)) by simpa [C] using eq)).trans
            (ite_eq_right eq)
      rw [(grade _).1 ((ite_eq_right out).trans rfl), base, funext high, both_true]
      exact Bool.false_ne_true.symm
  refine (Version.single (by simp)).mpr ?_
  cases v with
  | original => exact original_of_updated updated
  | updated => exact updated
  | modified => exact absurd rfl older

/-- The two older definitions blame the second step in every honest refinement, though its mark
`Can` fails. -/
theorem older_escape : OlderEscape := by
  intro K hK start second
  have hs : Observed K zeros := by
    intro i
    fin_cases i
    · change 0 < K (before [] zeros 0) false
      rw [before_first, start]
      exact one_pos
    · change 0 < K (before [] zeros 1) false
      simpa [before, zeros] using second
  refine ⟨second_fails hK hs fun x win => ?_, fun ν W N ref honest u valid v older =>
    older_cause ref honest valid 1 older⟩
  by_contra low
  rw [both_false x 0 (Bool.eq_false_of_not_eq_true low)] at win
  exact Bool.false_ne_true win

/-! ### Possible tokens are not enough -/

/-- A check of the support alone does not remove the older causes. -/
theorem support_not_enough : SupportNotEnough := by
  have valid : Legal fair zeros fun _ => false :=
    ⟨fun h _ => ⟨fair_pos _ _, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have fail : both (List.ofFn zeros) = false := both_false zeros 0 rfl
  have spared : ¬ Version.modified.Cause (model 2 both) (fun _ => false)
      (group {(0 : Fin 2)}) none := by
    intro cause
    obtain ⟨x, win, walk⟩ := (pass_iff valid fail {0}).mp ((single_iff both 0 _).mp cause)
    have low : x 1 = false := by
      rcases walk 1 with mem | same | same
      · exact absurd mem (by decide)
      · exact same
      · exact same
    rw [both_false x 1 low] at win
    exact Bool.false_ne_true win
  refine ⟨fair_pos, fun v => ⟨?_, fun older => ?_⟩, fun updated cause => spared ?_⟩
  · rintro cause rfl
    exact spared cause
  · have copy := Controller.passive fair zeros both
    refine (copy.cause v _ (group {0}) none).mp ?_
    rw [old_group_singleton]
    exact older_cause copy.refines (Controller.honest fair zeros both false) valid 0 older
  · exact ((contingency_test (model 2 both) _ (group {0})).2 updated none).2.mp cause

/-! ### The three-bit example -/

open Tool in
/-- **The three-bit example with an honest grader.** Three fair bits are drawn, success means that
the second and the third one are one, and the record is `0 0 0`. In no honest refinement is the
third step a modified cause on its own, almost surely on every sampler. At the table that gives zero
after every history the second and the third step form a cause. The refinement with the rejection
field is not honest. -/
theorem three_bits :
    (∀ (ν : Type) (W : ν → Type)
      (N : Model (List Bool → Bool) (Option (Fin 3) ⊕ ν) (Sum.elim (Value Bool) W)),
      Refines (Sum.inl (α := Option (Fin 3))) N (model 3 success) → Honest kernel success N →
        Sure kernel failed fun u => ¬ SingleIn N 2 u) ∧
    Version.modified.Cause (model 3 success) (fun _ => false) (group {1, 2}) none ∧
    ¬ Honest kernel success logged := by
  refine ⟨?_, ?_, fun honest => ?_⟩
  · refine (single_verdicts rows observed (g := success) rfl 2).2.1 fun can => ?_
    have test := can_route (C := {2}) (g := success) rows observed rfl
    rw [Finset.card_singleton] at test
    obtain ⟨x, win, walk⟩ := test.mp can
    have low := route_start walk 2 (fun j lt => .inl (by simpa using lt.ne)) 1 (by decide)
    have high : x 1 = true := by
      have word : success [x 0, x 1, x 2] = true := by simpa [List.ofFn_succ] using win
      exact (Bool.and_eq_true_iff.mp word).1
    exact absurd (high.symm.trans low) (by decide)
  · refine (flat_modified _).mpr (funext fun k => ?_)
    cases k <;> simp [group, B, C]
  · let d : Act Extended
      | .inl none => none
      | .inl (some j) => if j = 0 then some true else none
      | .inr _ => some false
    have grade := (honest Tool.zeros (fun h _ => by norm_num [kernel]) d).1 rfl
    have gate : logged.solve Tool.zeros d L = false := logged.solve_set rfl
    have high : logged.solve Tool.zeros d (.inl Y) = true := by
      refine (output_eval (d := d) rfl).trans ?_
      rw [gate]
      rfl
    have steps : transcript logged Tool.zeros d = fun i => bit (inputs d) i :=
      funext fun i => input_eval d i
    have wrong := high.symm.trans grade
    rw [steps] at wrong
    exact Bool.noConfusion (show true = false from wrong)

end WhichStep.Joint.HonestExamples
