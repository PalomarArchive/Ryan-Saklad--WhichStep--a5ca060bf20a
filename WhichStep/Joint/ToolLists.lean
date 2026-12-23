module

public import WhichStep.Joint.Family
public import WhichStep.Joint.ToolListsStatement

/-! # The three-bit example: which groups, lists and families can occur

Only the transcripts `011` and `111` succeed. So the passing groups of a table are determined by
three answers away from the record. The marks, the lists and the families follow from two tables,
the all-zero one and the one with these three answers equal to one.
-/

@[expose] public section

namespace WhichStep.Joint.Tool

open Basic.Sequence
open Structural

theorem failure : success (List.ofFn failed) = false := rfl

/-- The groups that pass at a table that fits the record. -/
theorem pass_shape {u : Context} (valid : Legal kernel failed u) (D : Finset (Fin 3)) :
    Pass success D u ↔ (1 ∈ D ∧ (u [false, true] = true ∨ 2 ∈ D)) ∨
      (0 ∈ D ∧ (u [true] = true ∨ 1 ∈ D) ∧ (u [true, true] = true ∨ 2 ∈ D)) := by
  have r0 : u [] = false := valid.factual 0
  have r1 : u [false] = false := valid.factual 1
  have edited (x : Fin 3 → Bool) (i : Fin 3) :
      Edited failed u x i ↔ x i = true ∧ u (before [] x i) = false := by
    unfold Edited
    change x i ≠ false ∧ _ ↔ _
    cases x i <;> cases u (before [] x i) <;> decide
  rw [pass_iff_edited valid failure]
  constructor
  · rintro ⟨x, win, paid⟩
    have both : (x 1 && x 2) = true := win
    rw [Bool.and_eq_true] at both
    have p0 (h : x 0 = true ∧ u [] = false) : (0 : Fin 3) ∈ D := paid 0 ((edited x 0).mpr h)
    have p1 (h : x 1 = true ∧ u [x 0] = false) : (1 : Fin 3) ∈ D := paid 1 ((edited x 1).mpr h)
    have p2 (h : x 2 = true ∧ u [x 0, x 1] = false) : (2 : Fin 3) ∈ D :=
      paid 2 ((edited x 2).mpr h)
    rw [both.1] at p1 p2
    rw [both.2] at p2
    cases first : x 0 with
    | false =>
      rw [first] at p1 p2
      refine .inl ⟨p1 ⟨rfl, r1⟩, ?_⟩
      cases h : u [false, true] with
      | false => exact .inr (p2 ⟨rfl, h⟩)
      | true => exact .inl rfl
    | true =>
      rw [first] at p1 p2
      refine .inr ⟨p0 ⟨first, r0⟩, ?_, ?_⟩
      · cases h : u [true] with
        | false => exact .inr (p1 ⟨rfl, h⟩)
        | true => exact .inl rfl
      · cases h : u [true, true] with
        | false => exact .inr (p2 ⟨rfl, h⟩)
        | true => exact .inl rfl
  · rintro (⟨one, two⟩ | ⟨zero, one, two⟩)
    · refine ⟨![false, true, true], rfl, fun i h => ?_⟩
      obtain ⟨on, natural⟩ := (edited _ i).mp h
      fin_cases i
      · exact absurd on Bool.false_ne_true
      · exact one
      · have low : u [false, true] = false := natural
        exact two.resolve_left fun high => Bool.false_ne_true (low.symm.trans high)
    · refine ⟨![true, true, true], rfl, fun i h => ?_⟩
      obtain ⟨on, natural⟩ := (edited _ i).mp h
      fin_cases i
      · exact zero
      · have low : u [true] = false := natural
        exact one.resolve_left fun high => Bool.false_ne_true (low.symm.trans high)
      · have low : u [true, true] = false := natural
        exact two.resolve_left fun high => Bool.false_ne_true (low.symm.trans high)

/-- The all-zero table fits the record. -/
theorem zeros_legal : Legal kernel failed zeros :=
  ⟨fun _ _ => ⟨by norm_num [kernel], fun _ _ => rfl⟩, fun _ _ => rfl⟩

/-- At the all-zero table a group passes exactly if it contains `B` and `C`. -/
theorem zeros_pass {D : Finset (Fin 3)} : Pass success D zeros ↔ 1 ∈ D ∧ 2 ∈ D := by
  rw [pass_shape zeros_legal]
  simp only [zeros, Bool.false_eq_true, false_or]
  exact ⟨fun h => h.elim id And.right, .inl⟩

/-- The three answers that matter are one, all others are zero. -/
def high : Context := fun h => decide (h = [false, true] ∨ h = [true] ∨ h = [true, true])

theorem high_legal : Legal kernel failed high := by
  refine ⟨fun h _ => ⟨by norm_num [kernel], ?_⟩, fun h long => ?_⟩
  · rintro i rfl
    fin_cases i <;> rfl
  · refine decide_eq_false ?_
    rintro (rfl | rfl | rfl) <;> exact absurd long (by decide)

theorem group_marks : GroupMarks := by
  intro D
  rw [← sure_pass rows observed failure, ← possible_pass rows observed failure,
    sure_iff rows, possible_iff rows]
  constructor
  · constructor
    · exact fun all => zeros_pass.mp (all zeros zeros_legal)
    · exact fun ⟨one, two⟩ u valid => (pass_shape valid D).mpr (.inl ⟨one, .inr two⟩)
  · constructor
    · rintro ⟨u, valid, pass⟩
      rcases (pass_shape valid D).mp pass with h | h
      · exact .inr h.1
      · exact .inl h.1
    · rintro (zero | one)
      · exact ⟨high, high_legal, (pass_shape high_legal D).mpr
          (.inr ⟨zero, .inl rfl, .inl rfl⟩)⟩
      · exact ⟨high, high_legal, (pass_shape high_legal D).mpr (.inl ⟨one, .inl rfl⟩)⟩

theorem step_marks : StepMarks := by
  intro i
  have marks := group_marks {i}
  rw [Finset.card_singleton, force_single observed failure, can_single observed failure] at marks
  rw [marks.1, marks.2]
  clear marks
  revert i
  decide

theorem possible_lists : PossibleLists := by
  intro S
  obtain ⟨possible, sure⟩ := joint_lists rows observed failure S
  rw [possible, sure]
  simp only [(group_marks _).1, (group_marks _).2]
  constructor
  · constructor
    · intro all
      obtain ⟨i, mem, inside⟩ := all {1, 2} (by decide)
      simp only [Finset.mem_insert, Finset.mem_singleton] at mem
      rcases mem with rfl | rfl
      · exact .inl inside
      · exact .inr inside
    · rintro (one | two) D ⟨h1, h2⟩
      · exact ⟨1, h1, one⟩
      · exact ⟨2, h2, two⟩
  · constructor
    · intro all
      obtain ⟨i, mem, zero⟩ := all {0} (by decide)
      obtain ⟨j, mem', one⟩ := all {1} (by decide)
      rw [Finset.mem_singleton] at mem mem'
      exact ⟨mem ▸ zero, mem' ▸ one⟩
    · rintro ⟨zero, one⟩ D (h | h)
      · exact ⟨0, h, zero⟩
      · exact ⟨1, h, one⟩

theorem flat_list : FlatList := by
  refine ⟨fun i cause => ?_, fun i => ?_⟩
  · have eq := (flat_modified _).mp cause
    have at_b : B = some i := (iff_of_eq (congrFun eq B)).mpr (.inl rfl)
    have at_c : C = some i := (iff_of_eq (congrFun eq C)).mpr (.inr rfl)
    exact absurd (at_b.trans at_c.symm) (by decide)
  · constructor
    · rintro ⟨D, cause, mem⟩
      rw [(flat_modified D).mp cause] at mem
      exact mem.imp Option.some.inj Option.some.inj
    · intro h
      exact ⟨_, (flat_modified _).mpr rfl, h.imp (congrArg some) (congrArg some)⟩

/-- A family can occur exactly if it is admissible and covers the group `B`, `C`. -/
theorem possible_family (v : Version) {F : Family 3} (good : ProperFamily F) :
    RealizesFamily v success F (PossibleOnRun kernel failed) ↔
      Eligible v F ∧ Covers v F {1, 2} := by
  rw [(family_tests rows observed failure v F good).1]
  constructor
  · rintro ⟨u, valid, edits⟩
    obtain ⟨shape, rule⟩ := (family_edits_iff valid failure).mp edits
    exact ⟨shape, rule _ ((pass_shape valid _).mpr (.inl ⟨by decide, .inr (by decide)⟩))⟩
  · rintro ⟨shape, D, mem, sub, size⟩
    refine ⟨zeros, zeros_legal, (family_edits_iff zeros_legal failure).mpr
      ⟨shape, fun G pass => ⟨D, mem, sub.trans fun i hi => ?_, size⟩⟩⟩
    obtain ⟨one, two⟩ := zeros_pass.mp pass
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact one
    · exact two

/-- A requested singleton inside the group `B`, `C` is one of its two steps. -/
theorem covers_single {F : Family 3} :
    (∃ D, F D ∧ D ⊆ {1, 2} ∧ ∃ i, D = {i}) ↔ F {1} ∨ F {2} := by
  constructor
  · rintro ⟨_, mem, sub, i, rfl⟩
    have h := sub (Finset.mem_singleton_self i)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact .inl mem
    · exact .inr mem
  · rintro (mem | mem)
    · exact ⟨_, mem, by decide, 1, rfl⟩
    · exact ⟨_, mem, by decide, 2, rfl⟩

/-- Counting families is counting finite sets of groups. -/
private theorem count (P : Finset (Finset (Fin 3)) → Prop) [DecidablePred P] (Q : Family 3 → Prop)
    (same : ∀ A : Finset (Finset (Fin 3)), Q (fun D => D ∈ A) ↔ P A) :
    {F : Family 3 | Q F}.ncard = (Finset.univ.filter P).card := by
  classical
  let e : Finset (Finset (Fin 3)) → Family 3 := fun A D => D ∈ A
  have inj : Function.Injective e := fun A B eq => Finset.ext fun D => iff_of_eq (congrFun eq D)
  have eq : {F | Q F} = e '' ((Finset.univ.filter P : Finset _) : Set _) := by
    ext F
    constructor
    · intro h
      have back : e (Finset.univ.filter F) = F := by
        funext D
        simp [e]
      refine ⟨_, ?_, back⟩
      have good : Q (e (Finset.univ.filter F)) := back.symm ▸ h
      simpa using (same _).mp good
    · rintro ⟨A, mem, rfl⟩
      exact (same A).mpr (by simpa using mem)
  rw [eq, Set.ncard_image_of_injective _ inj, Set.ncard_coe_finset]

/-- An antichain of nonempty groups. -/
private abbrev Proper (A : Finset (Finset (Fin 3))) : Prop :=
  ∅ ∉ A ∧ ∀ C ∈ A, ∀ D ∈ A, C ⊆ D → D ⊆ C

private theorem proper_iff (A : Finset (Finset (Fin 3))) :
    ProperFamily (T := 3) (fun D => D ∈ A) ↔ Proper A := by
  refine and_congr ⟨fun h mem => ?_, fun h D mem => ?_⟩
    ⟨fun h C c D d => h C D c d, fun h C D c d => h C c D d⟩
  · exact Finset.not_nonempty_empty (h _ mem)
  · exact Finset.nonempty_iff_ne_empty.mpr fun eq => h (eq ▸ mem)

theorem possible_families : PossibleFamilies := by
  have modified {F : Family 3} (good : ProperFamily F) :
      RealizesFamily .modified success F (PossibleOnRun kernel failed) ↔
        ∃ D, F D ∧ D ⊆ {1, 2} := by
    rw [possible_family _ good]
    constructor
    · rintro ⟨_, D, mem, sub, _⟩
      exact ⟨D, mem, sub⟩
    · rintro ⟨D, mem, sub⟩
      exact ⟨(by intro h; cases h), D, mem, sub, .inl rfl⟩
  have older {v : Version} (old : v ≠ .modified) {F : Family 3} (good : ProperFamily F) :
      RealizesFamily v success F (PossibleOnRun kernel failed) ↔
        Eligible v F ∧ (F {1} ∨ F {2}) := by
    rw [possible_family _ good, ← covers_single]
    simp only [Covers, old, false_or]
  have updated {F : Family 3} (good : ProperFamily F) :
      RealizesFamily .updated success F (PossibleOnRun kernel failed) ↔ F {1} ∨ F {2} := by
    rw [older (by intro h; cases h) good]
    exact and_iff_right (by intro h; cases h)
  have original {F : Family 3} (good : ProperFamily F) :
      RealizesFamily .original success F (PossibleOnRun kernel failed) ↔
        (F {1} ∨ F {2}) ∧ ∀ D, F D → ∃ i, D = {i} := by
    rw [older (by intro h; cases h) good, and_comm]
    exact and_congr_right fun _ => ⟨fun h => h rfl, fun h _ => h⟩
  refine ⟨fun F good => ⟨modified good, updated good, original good⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [count Proper _ proper_iff]
    decide +kernel
  · rw [count (fun A => Proper A ∧ ∃ D ∈ A, D ⊆ {1, 2}) _ fun A => ?_]
    · decide +kernel
    · rw [← proper_iff]
      exact and_congr_right modified
  · rw [count (fun A => Proper A ∧ ({1} ∈ A ∨ {2} ∈ A)) _ fun A => ?_]
    · decide +kernel
    · rw [← proper_iff]
      exact and_congr_right updated
  · rw [count (fun A => Proper A ∧ ({1} ∈ A ∨ {2} ∈ A) ∧ ∀ D ∈ A, ∃ i, D = {i}) _ fun A => ?_]
    · decide +kernel
    · rw [← proper_iff]
      exact and_congr_right original
  · have good : ProperFamily (T := 3) fun D => D = {0, 1} ∨ D = {0, 2} ∨ D = {1, 2} := by
      have test := (proper_iff {{0, 1}, {0, 2}, {1, 2}}).mpr (by decide)
      simpa only [Finset.mem_insert, Finset.mem_singleton] using test
    exact (modified good).mpr ⟨{1, 2}, .inr (.inr rfl), subset_rfl⟩

end WhichStep.Joint.Tool
