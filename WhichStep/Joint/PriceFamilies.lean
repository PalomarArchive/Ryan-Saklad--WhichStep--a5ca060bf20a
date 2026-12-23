module

public import WhichStep.Joint.Family
public import WhichStep.Joint.PriceReruns

/-! # Lists and families in the price example

The table with the unit always euro lets the fewest groups pass, so it decides what is possible.
A list is possible if its complement does not pass there. A family is possible if a suitable member
lies inside the reply and the unit, and a suitable member lies inside the source and the unit. The
families are then counted.
-/

@[expose] public section

namespace WhichStep.Joint.Price

open Structural

/-- The table that answers euro after every reply. -/
def cheap : List Bool → Bool
  | [a] => a
  | _ => false

/-- This table is possible given the record. -/
theorem cheap_legal : Legal shop recorded cheap := by
  constructor
  · intro h short
    refine ⟨?_, ?_⟩
    · match h with
      | [] =>
        change (0 : ℝ) < 1 / 2
        norm_num
      | [a] =>
        change (0 : ℝ) < if a = a then 1 else 0
        rw [ite_eq_left rfl]
        norm_num
      | _ :: _ :: _ =>
        change (0 : ℝ) < 1 / 2
        norm_num
    · rintro i rfl
      fin_cases i <;> rfl
  · intro h long
    match h with
    | [] => exact absurd long (by simp)
    | [_] => exact absurd long (by simp)
    | _ :: _ :: _ => rfl

/-- **Certain groups.** The group has to contain the unit and one of the other two steps. -/
theorem sure_group (D : Finset (Fin 3)) :
    Sure shop recorded (Pass dollars D) ↔ {0, 2} ⊆ D ∨ {1, 2} ⊆ D := by
  rw [sure_iff shop_rows]
  constructor
  · intro all
    obtain ⟨two, zero | one⟩ :=
      (plain_pass cheap_legal (fun _ _ => rfl) D).mp (all cheap cheap_legal)
    · exact .inl (Finset.insert_subset zero (Finset.singleton_subset_iff.mpr two))
    · exact .inr (Finset.insert_subset one (Finset.singleton_subset_iff.mpr two))
  · intro sub u ok
    obtain ⟨_, copy, _⟩ := shop_legal ok
    rw [pass_iff ok rfl D]
    rcases sub with sub | sub
    · refine ⟨![true, true, true], rfl, fun i => ?_⟩
      fin_cases i
      · exact .inl (sub (by decide))
      · exact .inr (.inr (copy true).symm)
      · exact .inl (sub (by decide))
    · refine ⟨![false, true, true], rfl, fun i => ?_⟩
      fin_cases i
      · exact .inr (.inl rfl)
      · exact .inl (sub (by decide))
      · exact .inl (sub (by decide))

/-- A list whose complement contains neither certain pair is one of five. -/
theorem five_lists (S : Finset (Fin 3)) :
    ¬ ({0, 2} ⊆ Sᶜ ∨ {1, 2} ⊆ Sᶜ) ↔
      S = {2} ∨ S = {0, 1} ∨ S = {0, 2} ∨ S = {1, 2} ∨ S = {0, 1, 2} := by
  revert S
  decide

/-- The two transcripts that the checker accepts. -/
theorem accepted (x : Fin 3 → Bool) :
    dollars (List.ofFn x) = true ↔ x = ![false, true, true] ∨ x = ![true, true, true] := by
  revert x
  decide

/-- **Possible families.** A suitable member is any member under the modified definition and a
single step under the other two. -/
theorem family_possible (v : Version) {F : Family 3} (good : ProperFamily F) :
    RealizesFamily v dollars F (PossibleOnRun shop recorded) ↔
      Eligible v F ∧ (∃ D, F D ∧ D ⊆ {1, 2} ∧ (v = .modified ∨ ∃ i, D = {i})) ∧
        ∃ D, F D ∧ D ⊆ {0, 2} ∧ (v = .modified ∨ ∃ i, D = {i}) := by
  rw [(family_tests shop_rows shop_observed rfl v F good).1]
  constructor
  · rintro ⟨u, ok, able, edits⟩
    obtain ⟨_, copy, _⟩ := shop_legal ok
    refine ⟨able, ?_, ?_⟩
    · obtain ⟨D, hD, all, kind⟩ := edits ![false, true, true] rfl
      refine ⟨D, hD, fun i hi => ?_, kind⟩
      have changed := all i hi
      fin_cases i
      · exact (changed.1 rfl).elim
      · decide
      · decide
    · obtain ⟨D, hD, all, kind⟩ := edits ![true, true, true] rfl
      refine ⟨D, hD, fun i hi => ?_, kind⟩
      have changed := all i hi
      fin_cases i
      · decide
      · exact (changed.2 (copy true).symm).elim
      · decide
  · rintro ⟨able, ⟨D, hD, sub, kind⟩, ⟨E, hE, sub', kind'⟩⟩
    refine ⟨cheap, cheap_legal, able, fun x win => ?_⟩
    rcases (accepted x).mp win with rfl | rfl
    · refine ⟨D, hD, fun i hi => ?_, kind⟩
      have mem := sub hi
      fin_cases i
      · exact absurd mem (by decide)
      · exact ⟨Bool.false_ne_true.symm, Bool.false_ne_true.symm⟩
      · exact ⟨Bool.false_ne_true.symm, Bool.false_ne_true.symm⟩
    · refine ⟨E, hE, fun i hi => ?_, kind'⟩
      have mem := sub' hi
      fin_cases i
      · exact ⟨Bool.false_ne_true.symm, Bool.false_ne_true.symm⟩
      · exact absurd mem (by decide)
      · exact ⟨Bool.false_ne_true.symm, Bool.false_ne_true.symm⟩

/-- **Counting families.** Every family of sets of steps is given by a finite set of sets, so a
decidable property of families can be counted there. -/
theorem count_families {T : ℕ} (P : Family T → Prop) (q : Finset (Finset (Fin T)) → Prop)
    [DecidablePred q] (same : ∀ A, P (fun D => D ∈ A) ↔ q A) :
    {F | P F}.ncard = (Finset.univ.filter q).card := by
  classical
  have image : {F : Family T | P F} =
      (fun A : Finset (Finset (Fin T)) => fun D => D ∈ A) '' ↑(Finset.univ.filter q) := by
    ext F
    constructor
    · intro h
      have eq : (fun D => D ∈ Finset.univ.filter F) = F := funext fun D => by simp
      refine ⟨Finset.univ.filter F, ?_, eq⟩
      rw [Finset.mem_coe, Finset.mem_filter, ← same, eq]
      exact ⟨Finset.mem_univ _, h⟩
    · rintro ⟨A, h, rfl⟩
      exact (same A).mpr (Finset.mem_filter.mp h).2
  rw [image, Set.ncard_image_of_injective _ fun A B e => Finset.ext fun D =>
    iff_of_eq (congrFun e D), Set.ncard_coe_finset]

/-- The members are nonempty and none contains another. -/
abbrev Antichain (A : Finset (Finset (Fin 3))) : Prop :=
  (∀ D ∈ A, D.Nonempty) ∧ ∀ C ∈ A, ∀ D ∈ A, C ⊆ D → D ⊆ C

/-- The two ways to say that a family is an antichain of nonempty sets agree. -/
theorem antichain_iff (A : Finset (Finset (Fin 3))) :
    ProperFamily (fun D => D ∈ A) ↔ Antichain A :=
  and_congr Iff.rfl ⟨fun h C hC D hD => h C D hC hD, fun h C D hC hD => h C hC D hD⟩

end WhichStep.Joint.Price

namespace WhichStep.Joint

open Price Structural

/-- The certain groups and the five possible lists. -/
theorem price_lists : PriceLists := by
  unfold PriceLists
  intro s lists
  have certain (v : Version) (D : Finset (Fin 3)) :
      Sure shop s (HitsEveryList v dollars D) ↔ {0, 2} ⊆ D ∨ {1, 2} ⊆ D := by
    rw [show HitsEveryList v dollars D = Pass dollars D from
      funext fun _ => propext (hitsEveryList_iff v)]
    exact sure_group D
  have realized (S : Finset (Fin 3)) :
      RealizesList dollars S (PossibleOnRun shop s) ↔ S ∈ lists := by
    have test := (certain_group shop_rows shop_observed (g := dollars) rfl Sᶜ .modified).2
    rw [compl_compl, ← sure_pass shop_rows shop_observed rfl, sure_group, five_lists] at test
    exact test
  refine ⟨certain, fun u ok => ?_, fun _ _ => rfl, realized, fun v S => ⟨?_, fun h => ?_⟩⟩
  · rw [(shop_legal ok).2.1]
    rfl
  · rintro ⟨ν, W, N, ref, pos⟩
    obtain ⟨u, ok, named⟩ := (possible_iff shop_rows s _).mp pos
    refine (five_lists S).mp fun sub => ?_
    exact list_excludes ref named ((sure_iff shop_rows s _).mp ((sure_group Sᶜ).mpr sub) u ok)
  · obtain ⟨ν, W, N, ref, pos⟩ := (realized S).mpr h
    obtain ⟨u, ok, all⟩ := (possible_iff shop_rows s _).mp pos
    exact ⟨ν, W, N, ref, (possible_iff shop_rows s _).mpr ⟨u, ok, (all v).1⟩⟩

/-- The four counts of families. -/
theorem price_families : PriceFamilies := by
  unfold PriceFamilies
  intro s possible
  have test (v : Version) (A : Finset (Finset (Fin 3))) :
      (ProperFamily (fun D => D ∈ A) ∧
        RealizesFamily v dollars (fun D => D ∈ A) (PossibleOnRun shop s)) ↔
      Antichain A ∧ Eligible v (fun D => D ∈ A) ∧
        (∃ D ∈ A, D ⊆ {1, 2} ∧ (v = .modified ∨ ∃ i, D = {i})) ∧
          ∃ D ∈ A, D ⊆ {0, 2} ∧ (v = .modified ∨ ∃ i, D = {i}) := by
    rw [← antichain_iff]
    exact and_congr_right fun good => Price.family_possible v good
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [count_families _ Antichain antichain_iff]
    decide +kernel
  · rw [count_families _ (fun A => Antichain A ∧ (∃ D ∈ A, D ⊆ {1, 2}) ∧ ∃ D ∈ A, D ⊆ {0, 2})]
    · decide +kernel
    · intro A
      rw [test]
      simp [Eligible]
  · rw [count_families _ (fun A => Antichain A ∧ (∃ D ∈ A, D ⊆ {1, 2} ∧ ∃ i, D = {i}) ∧
      ∃ D ∈ A, D ⊆ {0, 2} ∧ ∃ i, D = {i})]
    · decide +kernel
    · intro A
      rw [test]
      simp only [Eligible, reduceCtorEq, false_or, false_implies, true_and]
  · rw [count_families _ (fun A => Antichain A ∧ (∀ D ∈ A, ∃ i, D = {i}) ∧
      (∃ D ∈ A, D ⊆ {1, 2} ∧ ∃ i, D = {i}) ∧ ∃ D ∈ A, D ⊆ {0, 2} ∧ ∃ i, D = {i})]
    · decide +kernel
    · intro A
      rw [test]
      simp only [Eligible, reduceCtorEq, false_or, true_implies]

end WhichStep.Joint
