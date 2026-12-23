module

public import WhichStep.Joint.Contexts
public import WhichStep.Joint.Field
public import WhichStep.Joint.NessRate
public import WhichStep.Joint.Rates
public import WhichStep.Joint.ToolLists

/-! # The three-bit example: checkers, frequencies and pairs

Each checker is the construction with one added field, so its causes are known. The other engines
are read off at one tape of random inputs, since the record fixes all inputs.
-/

@[expose] public section

namespace WhichStep.Joint.Tool

open MeasureTheory Basic.Sequence
open Replay Structural

/-! ## The two checkers -/

open Classical in
/-- The check runs if a step on the list `S` is one. -/
noncomputable def gate (S : Finset (Fin 3)) (x : (i : Step) → Values i) : Bool :=
  decide (∃ i ∈ S, (x (some i) : Bool) = true)

open Classical in
/-- One field with the check for `S`, and the construction with one field for the list `S`, have
the same solutions under every intervention. -/
theorem build_solve (S : Finset (Fin 3)) {r : Context → ((i : Step) → Values i) → Bool}
    {f : Context → ((i : Step) → Values i) → Bool → Values Y}
    (hr : ∀ x, r zeros x = (gate S x && !(x B && x C)))
    (hf : ∀ x l, f zeros x l = (gate S x && !l)) (d : Act Extended) :
    (Field.build failed success zeros S).solve zeros d =
      (addOne flat Y r f).solve zeros d := by
  let N := addOne flat Y r f
  let x : Fin 3 → Bool := fun i => N.solve zeros d (.inl (some i))
  have input (i : Fin 3) : x i = (d (.inl (some i))).getD false := by
    cases e : d (.inl (some i)) with
    | some v => exact N.solve_set e
    | none => exact addOne_other flat Y r f zeros (i := some i) (by simp [Y]) e
  have early (i : Fin 3) :
      trunc flat zeros (olds N zeros d) (flat.rank Y) (some i) = x i :=
    ite_eq_left (show flat.rank (some i) < flat.rank Y from i.isLt)
  have open_gate : gate S (trunc flat zeros (olds N zeros d) (flat.rank Y)) =
      decide (Field.Trigger failed zeros S x) := by
    refine decide_eq_decide.mpr (exists_congr fun i => and_congr_right fun _ => ?_)
    rw [early i]
    unfold Edited
    change x i = true ↔ x i ≠ false ∧ x i ≠ false
    cases x i <;> decide
  have both : ((trunc flat zeros (olds N zeros d) (flat.rank Y) B : Bool) &&
      (trunc flat zeros (olds N zeros d) (flat.rank Y) C : Bool)) = success (List.ofFn x) :=
    congrArg₂ and (early 1) (early 2)
  symm
  apply Model.solve_unique
  rintro ((_ | i) | _)
  · cases e : d (.inl Y) with
    | some v => exact N.solve_set e
    | none =>
      refine (addOne_outcome flat Y r f zeros e).trans ?_
      rw [hf]
      refine (congrArg₂ and open_gate rfl).trans ?_
      change (decide (Field.Trigger failed zeros S x) &&
          !(N.solve zeros d (.inr ()) : Bool)) =
        if zeros = zeros then decide (Field.Trigger failed zeros S x ∧
          (N.solve zeros d (.inr ()) : Bool) = false) else _
      rw [ite_eq_left rfl]
      cases (N.solve zeros d (.inr ()) : Bool) <;> simp
  · exact input i
  · cases e : d (.inr ()) with
    | some v => exact N.solve_set e
    | none =>
      refine (addOne_new flat Y r f zeros e).trans ?_
      rw [hr]
      refine (congrArg₂ and open_gate (congrArg not both)).trans ?_
      change (decide (Field.Trigger failed zeros S x) && !success (List.ofFn x)) =
        if zeros = zeros then decide (Field.Trigger failed zeros S x ∧
          success (List.ofFn x) = false) else false
      rw [ite_eq_left rfl]
      cases success (List.ofFn x) <;> simp

open Classical in
/-- A gate with a known condition. -/
theorem gate_eq {S : Finset (Fin 3)} {x : (i : Step) → Values i} {b : Bool}
    (h : (∃ i ∈ S, (x (some i) : Bool) = true) ↔ b = true) : gate S x = b := by
  unfold gate
  cases b with
  | true => exact decide_eq_true (h.mpr rfl)
  | false => exact decide_eq_false fun e => Bool.false_ne_true (h.mp e)

theorem logged_solve (d : Act Extended) :
    (Field.build failed success zeros {0, 2}).solve zeros d =
      logged.solve zeros d := by
  have open_gate (x : (i : Step) → Values i) :
      gate {0, 2} x = ((x A : Bool) || (x C : Bool)) := by
    refine gate_eq (Iff.trans ⟨?_, ?_⟩ (Bool.or_eq_true (x A) (x C)).symm.to_iff)
    · rintro ⟨i, mem, h⟩
      rcases Finset.mem_insert.mp mem with rfl | mem
      · exact .inl h
      · obtain rfl := Finset.mem_singleton.mp mem
        exact .inr h
    · rintro (h | h)
      · exact ⟨0, by decide, h⟩
      · exact ⟨2, by decide, h⟩
  exact build_solve {0, 2} (fun x => by rw [open_gate]; rfl) (fun x l => by rw [open_gate]; rfl) d

theorem certified_solve (d : Act Extended) :
    (Field.build failed success zeros {1}).solve zeros d =
      certified.solve zeros d := by
  have open_gate (x : (i : Step) → Values i) : gate {1} x = (x B : Bool) := by
    refine gate_eq ⟨?_, fun h => ⟨1, by decide, h⟩⟩
    rintro ⟨i, mem, h⟩
    obtain rfl := Finset.mem_singleton.mp mem
    exact h
  have same : ∀ b c : Bool, (b && !c) = (b && !(b && c)) := by decide
  exact build_solve {1} (fun x => by rw [open_gate]; exact same _ _)
    (fun x l => by rw [open_gate]) d

theorem certified_refines : Refines (Sum.inl (α := Step)) certified flat := by
  refine addOne_refines flat Y _ _ fun u x => ?_
  change ((x B : Bool) && !((x B : Bool) && !(x C : Bool))) = ((x B : Bool) && (x C : Bool))
  cases (x B : Bool) <;> cases (x C : Bool) <;> rfl

/-- The causes of the construction with one field at the recorded table. -/
theorem field_causes (S : Finset (Fin 3)) (closed : ¬ (1 ∈ Sᶜ ∧ 2 ∈ Sᶜ)) (v : Version)
    (D : Field → Prop) :
    v.Cause (Field.build failed success zeros S) zeros D (.inl Y) ↔
      ∃ i ∈ S, D = fun k => k = .inl (some i) := by
  obtain ⟨_, modified, updated, original⟩ :=
    one_field zeros_legal failure S fun pass => closed (zeros_pass.mp pass)
  cases v with
  | modified => exact modified D
  | updated => exact updated D
  | original => exact original (fun _ _ _ => rfl) D

theorem checker_causes : CheckerCauses := by
  refine ⟨same_predictions, certified_refines, fun v D => ?_, fun v D => ?_,
    logged_solve, certified_solve⟩
  · rw [← cause_of_same_solve logged_solve, field_causes _ (by decide)]
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  · rw [← cause_of_same_solve certified_solve, field_causes _ (by decide)]
    simp only [Finset.mem_singleton, exists_eq_left]

theorem gate_turns_verdict : GateTurnsVerdict := by
  intro u valid
  constructor
  · intro cause
    rw [← group_singleton] at cause
    rcases (pass_shape valid {2}).mp ((single_iff success 2 u).mp cause) with h | h
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
  · intro v
    apply (Version.single (by simp [Y])).mpr
    apply v.of_modified
    have act : flat.actual u = assign success failed := actual success valid
    have old_actual (i : Step) : logged.actual u (.inl i) = assign success failed i :=
      (same_predictions.actual u i).trans (congrFun act i)
    have low : logged.actual u L = false := by
      have e := addOne_actual flat Y rejection decision u compose
      rw [act] at e
      exact e
    let d : Act Extended
      | .inl none => none
      | .inl (some i) => some (decide (i = 2))
      | .inr _ => some false
    refine ⟨d, ?_, ?_⟩
    · rintro ((_ | i) | _)
      · exact .inr (.inl rfl)
      · by_cases e : i = 2
        · exact .inl (by rw [e])
        · exact .inr (.inr (congrArg some ((decide_eq_false e).trans (old_actual (some i)).symm)))
      · exact .inr (.inr (congrArg some low.symm))
    · change logged.solve u d (.inl Y) ≠ logged.actual u (.inl Y)
      rw [old_actual none]
      have request : trunc flat u (olds logged u d) (flat.rank Y) A = false :=
        (ite_eq_left (show flat.rank A < flat.rank Y by decide)).trans (logged.solve_set rfl)
      have answer : trunc flat u (olds logged u d) (flat.rank Y) C = true :=
        (ite_eq_left (show flat.rank C < flat.rank Y by decide)).trans (logged.solve_set rfl)
      have review : news logged u d () = false := logged.solve_set rfl
      have accept : ∀ a c l : Bool, a = false → c = true → l = false → ((a || c) && !l) = true := by
        decide
      have win : decision u (trunc flat u (olds logged u d) (flat.rank Y)) (news logged u d ()) =
          true := accept _ _ _ request answer review
      have out : logged.solve u d (.inl Y) = true :=
        (addOne_outcome flat Y rejection decision u (D := d) rfl).trans win
      rw [out]
      exact Bool.false_ne_true.symm

/-! ## Frequencies on the two engines -/

section

variable {Ω : Type} {f : List Bool → Ω → Bool}

/-- Every tape that gives the record gives a table that fits the record. -/
theorem legal_of_run {w : Fin 3 → Ω} (run : rollout f [] 3 w = failed) :
    Legal kernel failed (response f w) := by
  refine ⟨fun h _ => ⟨by norm_num [kernel], ?_⟩, fun h long => ?_⟩
  · rintro i rfl
    exact (response_at w failed i).trans ((rollout_eq_iff _ _ _ _ _).mp run i)
  · exact dite_eq_right (not_lt.mpr long)

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem run_positive (hf : IsSampler kernel 3 μ f) :
    tapeLaw μ 3 {w | rollout f [] 3 w = failed} ≠ 0 := by
  intro zero
  have mass := run_probability hf failed
  rw [measureReal_def, zero, ENNReal.toReal_zero] at mass
  exact (Finset.prod_pos fun i _ => observed i).ne mass

/-- A property that holds at every tape of the record has probability one. -/
theorem onRun_of_all (hf : IsSampler kernel 3 μ f) {P : Context → Prop}
    (all : ∀ w, rollout f [] 3 w = failed → P (response f w)) : onRun μ f failed P = 1 := by
  have meas := measurableFibres_rollout f hf.fibres [] 3 failed
  rw [onRun, measureReal_def, ProbabilityTheory.cond_apply meas,
    Set.inter_eq_left.mpr (show _ ⊆ {w | P (response f w)} from fun w run => all w run),
    ENNReal.inv_mul_cancel (run_positive hf) (measure_ne_top _ _), ENNReal.toReal_one]

omit [IsProbabilityMeasure μ] in
/-- A property that fails at every tape of the record has probability zero. -/
theorem onRun_of_none (hf : IsSampler kernel 3 μ f) {P : Context → Prop}
    (none : ∀ w, rollout f [] 3 w = failed → ¬ P (response f w)) : onRun μ f failed P = 0 := by
  have meas := measurableFibres_rollout f hf.fibres [] 3 failed
  have empty : {w | rollout f [] 3 w = failed} ∩ {w | P (response f w)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun w h => none w h.1 h.2
  rw [onRun, measureReal_def, ProbabilityTheory.cond_apply meas, empty, measure_empty, mul_zero,
    ENNReal.toReal_zero]

end

/-- On the second engine the changed request leads to a certificate and a usable answer. -/
theorem second_table {w : Fin 3 → Bool} (run : rollout (sample true) [] 3 w = failed) :
    response (sample true) w [true] = true ∧ response (sample true) w [true, true] = true := by
  rw [(tape true w run).1]
  exact ⟨rfl, rfl⟩

theorem request_passes {w : Fin 3 → Bool} (run : rollout (sample true) [] 3 w = failed)
    {D : Finset (Fin 3)} (mem : 0 ∈ D) : Pass success D (response (sample true) w) :=
  (pass_shape (legal_of_run run) D).mpr
    (.inr ⟨mem, .inl (second_table run).1, .inl (second_table run).2⟩)

theorem request_frequencies : RequestFrequencies := by
  intro flip v member p
  rw [step_rates success failed 0 coin (sampler flip) v member p]
  cases flip with
  | false =>
    constructor
    · rintro ⟨R, _, mass⟩
      by_cases h : R zeros
      · refine .inl (mass.symm.trans (onRun_of_all (sampler false) fun w run => ?_))
        rwa [same_context w run]
      · refine .inr ⟨rfl, mass.symm.trans (onRun_of_none (sampler false) fun w run => ?_)⟩
        rwa [same_context w run]
    · rintro (rfl | ⟨_, rfl⟩)
      · exact ⟨fun _ => True, fun _ _ => trivial, onRun_of_all (sampler false) fun _ _ => trivial⟩
      · refine ⟨Pass success {0}, fun _ => id, onRun_of_none (sampler false) fun w run => ?_⟩
        rw [same_context w run, zeros_pass]
        decide
  | true =>
    constructor
    · rintro ⟨R, incl, mass⟩
      exact .inl (mass.symm.trans (onRun_of_all (sampler true) fun w run =>
        incl _ (request_passes run (by decide))))
    · rintro (rfl | ⟨h, _⟩)
      · exact ⟨fun _ => True, fun _ _ => trivial, onRun_of_all (sampler true) fun _ _ => trivial⟩
      · exact absurd h (by decide)

/-! ## Pairs -/

/-- Complementing the fair coin at some histories gives another sampler of the fair law. -/
theorem flipped (c : List Bool → Bool) :
    IsSampler kernel 3 coin fun h z => if c h then !z else z := by
  have fibre (h : List Bool) (a : Bool) :
      {z | (if c h then !z else z) = a} = {if c h then !a else a} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    split <;> cases a <;> cases z <;> decide
  refine ⟨fun h a => ?_, fun h _ a => ?_⟩
  · rw [fibre]
    exact measurableSet_singleton _
  · rw [fibre, measureReal_def, coin,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    norm_num [kernel, one_div]

/-- On the third engine the record fixes all coins, and the answer after a changed certificate
is usable. -/
theorem third_table {w : Fin 3 → Bool} (run : rollout thirdSample [] 3 w = failed) :
    response thirdSample w [false, true] = true := by
  rw [rollout_eq_iff] at run
  have last : w 2 = false := run 2
  change (!w 2) = true
  rw [last]
  rfl

theorem pairs_vary : PairsVary := by
  have pair : (group {1, 2} : Step → Prop) = fun i => i = B ∨ i = C := by
    funext i
    rcases i with _ | i
    · simp [group]
    · simp [group]
  refine ⟨⟨(flat_modified _).mpr pair, fun cause => ?_⟩, ⟨flipped _, fun w run => ?_⟩,
    ⟨fun pass => absurd (zeros_pass.mp pass) (by decide), ?_⟩, fun w run => ?_⟩
  · have at_b : group {1, 2} B := show (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) by decide
    rcases (logged_causes .modified _).mp cause with eq | eq
    · exact absurd ((iff_of_eq (congrFun eq B)).mp at_b) (by decide)
    · exact absurd ((iff_of_eq (congrFun eq B)).mp at_b) (by decide)
  · have pass : Pass success ({1} : Finset (Fin 3)) (response thirdSample w) :=
      (pass_shape (legal_of_run run) _).mpr (.inl ⟨by decide, .inl (third_table run)⟩)
    refine ⟨pass, fun cause => ?_⟩
    have least := cause.2.2 (group {1}) (fun k h => ?_) pass C
      (show (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) by decide)
    · exact absurd (show (2 : Fin 3) ∈ ({1} : Finset (Fin 3)) from least) (by decide)
    · rcases k with _ | k
      · exact h
      · have eq : k = 1 := Finset.mem_singleton.mp h
        rw [eq]
        exact show (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) by decide
  · let F : Family 3 := fun D => D = {1} ∨ D = {0, 2}
    have good : ProperFamily F := by
      constructor
      · rintro _ (rfl | rfl) <;> decide
      · rintro _ _ (rfl | rfl) (rfl | rfl) <;> decide
    obtain ⟨_, ν, W, N, ref, eq⟩ := family_range .updated success (fun _ => F) fun _ => good
    refine ⟨ν, W, N, ref, ?_⟩
    have has : HasFamily N .updated F zeros := by
      refine (eq zeros).mpr ⟨(by intro h; cases h), fun G pass =>
        ⟨{1}, .inl rfl, ?_, .inr ⟨1, rfl⟩⟩⟩
      exact Finset.singleton_subset_iff.mpr (zeros_pass.mp pass).1
    exact (has _ ⟨0, some 0, show (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) by decide, rfl⟩).mpr
      ⟨_, .inr rfl, rfl⟩
  · have pass := request_passes run (D := {0, 2}) (by decide)
    exact ⟨pass, (updated_no success (by decide) _).mpr pass⟩

end WhichStep.Joint.Tool
