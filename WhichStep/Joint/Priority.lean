module

public import WhichStep.Joint.PriorityCauses
public import WhichStep.Joint.Unread

/-! # Audits with priority, passive copies and certain groups

The statements about single causes follow from the two classifications in
`WhichStep.Joint.PriorityCauses` by comparing them place by place. A copy that the decision ignores is
passive. For the certain group, a refinement that blames everything outside a group at one context
exists as soon as the group misses a one.
-/

@[expose] public section

namespace WhichStep.Joint

open Structural Priority

/-- Two sets of places differ exactly if they differ at some place. -/
theorem ne_iff_place {n : ℕ} {A B : Fin n → Prop} :
    {i | A i} ≠ {i | B i} ↔ ∃ i, ¬ (A i ↔ B i) := by
  rw [Ne, Set.ext_iff, not_forall]
  exact Iff.rfl

/-- The staged audit reaches the decision of the flat audit. -/
theorem staged_refines (n : ℕ) (p : Fin n) :
    Refines (Sum.inl (α := Option (Fin n))) (staged n p) (repairs n) := by
  refine addOne_refines _ _ _ _ fun u x => ?_
  change (x (some p) || (!x (some p) && decide (∃ i, i ≠ p ∧ x (some i) = true))) =
    decide (∃ i : Fin n, x (some i) = true)
  rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
  constructor
  · rintro (h | ⟨_, i, _, h⟩)
    · exact ⟨p, h⟩
    · exact ⟨i, h⟩
  · rintro ⟨i, h⟩
    by_cases e : x (some p) = true
    · exact .inl e
    · exact .inr ⟨by simpa using e, i, fun q => e (q ▸ h), h⟩

/-- **Priority leaves one cause.** If the place with priority has a successful repair, then this
place alone is the only cause in the staged audit, under all three definitions. -/
theorem staged_only {n : ℕ} {p : Fin n} {u : Fin n → Bool} (one : u p = true) (v : Version)
    (G : Option (Fin n) ⊕ Unit → Prop) :
    v.Cause (staged n p) u G (.inl none) ↔ G = fun k => k = .inl (some p) := by
  have layered := staged_layered p
  have alone : v.Cause (staged n p) u (fun k => k = .inl (some p)) (.inl none) :=
    layered.held_single one (fun _ ne _ => ⟨rfl, ne⟩) v
  refine (cause_iff_single (P := fun k => k = .inl (some p)) (by simp) ?_ ?_ G).trans ?_
  · rintro _ rfl
    exact alone.2.1
  · exact fun C out free => layered.behind one out fun i mem e => free _ rfl (e ▸ mem)
  · exact ⟨fun ⟨x, e, h⟩ => by rw [h, e], fun h => ⟨_, rfl, h⟩⟩

/-- Priority changes the single causes exactly if the first place and another place both have a
successful repair. -/
theorem priority_audit : PriorityAudit := by
  intro n p
  refine ⟨staged_refines n p, fun v u ⟨j, one⟩ => ne_iff_place.trans ?_⟩
  by_cases modified : v = .modified
  · subst modified
    simp only [(staged_layered p).modified_iff one, flat_modified_iff one]
    constructor
    · rintro ⟨i, differ⟩
      by_contra no
      refine differ (and_congr_right fun high => ⟨fun rest k ne => ?_, fun rest k ne up => ?_⟩)
      · by_contra low
        have up : u k = true := by simpa using low
        obtain ⟨eq, other⟩ := rest k ne up
        exact no ⟨eq ▸ high, k, other, up⟩
      · exact absurd ((rest k ne).symm.trans up) Bool.false_ne_true
    · rintro ⟨first, i, ne, high⟩
      refine ⟨p, fun same => ?_⟩
      have low := (same.mp ⟨first, fun k other _ => ⟨rfl, other⟩⟩).2 i ne
      exact Bool.false_ne_true (low.symm.trans high)
  · simp only [(staged_layered p).older_iff one modified, flat_older_iff one modified]
    constructor
    · rintro ⟨i, differ⟩
      by_contra no
      exact differ ⟨And.left, fun high => ⟨high, fun ⟨first, ne⟩ => no ⟨first, i, ne, high⟩⟩⟩
    · rintro ⟨first, i, ne, high⟩
      exact ⟨i, fun same => (same.mpr high).2 ⟨first, ne⟩⟩

/-- The example with repairs at the first and the last of three steps. -/
theorem staged_example : StagedExample := by
  unfold StagedExample
  intro u
  have one : u 0 = true := rfl
  refine ⟨?_, fun G => (flat_modified one G).trans ?_, fun v older i => ?_, staged_only one⟩
  · have off : ¬ signal (staged 3 0) u (fun _ => none) = true := by
      rw [(staged_layered (0 : Fin 3)).actual_signal]
      exact fun h => Bool.false_ne_true (h.1.symm.trans one)
    exact Bool.eq_false_iff.mpr off
  · have eq : (fun k : Option (Fin 3) => ∃ i, u i = true ∧ k = some i) =
        fun k => k = some 0 ∨ k = some 2 := by
      funext k
      apply propext
      constructor
      · rintro ⟨i, high, rfl⟩
        fin_cases i
        · exact .inl rfl
        · exact absurd high (by decide)
        · exact .inr rfl
      · rintro (rfl | rfl)
        · exact ⟨0, rfl, rfl⟩
        · exact ⟨2, rfl, rfl⟩
    rw [eq]
  · rw [flat_older_iff one older]
    have table : ∀ i : Fin 3, (![true, false, true] : Fin 3 → Bool) i = true ↔ i ≠ 1 := by decide
    exact table i

/-- The order of the first two tests changes the single causes exactly in the stated cases. -/
theorem checker_audit : CheckerAudit := by
  refine ⟨addOne_refines _ _ _ _ fun u x => ?_, fun v u ⟨j, one⟩ => ne_iff_place.trans ?_⟩
  · change (x (some 0) || (!x (some 0) && x (some 1)) || x (some 2)) =
      decide (∃ i : Fin 3, x (some i) = true)
    have some_iff : (∃ i : Fin 3, x (some i) = true) ↔
        (x (some 0) || x (some 1) || x (some 2)) = true := by
      rw [Fin.exists_fin_succ, Fin.exists_fin_two, Bool.or_eq_true, Bool.or_eq_true, or_assoc]
      exact Iff.rfl
    rw [Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans some_iff)]
    cases (x (some 0) : Bool) <;> cases (x (some 1) : Bool) <;> cases (x (some 2) : Bool) <;> rfl
  · by_cases modified : v = .modified
    · subst modified
      simp only [checker_layered.modified_iff one, flat_modified_iff one, true_implies]
      have table : ∀ u : Fin 3 → Bool,
          (∃ i, ¬ ((u i = true ∧ ∀ k, k ≠ i → u k = true → i = 0 ∧ k = 1) ↔
            u i = true ∧ ∀ k, k ≠ i → u k = false)) ↔ u 0 = true ∧ u 1 = true ∧ u 2 = false := by
        decide
      exact table u
    · simp only [checker_layered.older_iff one modified, flat_older_iff one modified, modified,
        false_implies, and_true]
      have table : ∀ u : Fin 3 → Bool,
          (∃ i, ¬ ((u i = true ∧ ¬ (u 0 = true ∧ i = 1)) ↔ u i = true)) ↔
            u 0 = true ∧ u 1 = true := by
        decide
      exact table u

/-- The decision ignores the copy, so the copy is passive. -/
theorem watched_passive (n : ℕ) (p : Fin n) : Passive (watched n p) (repairs n) :=
  (addOne_unread (repairs n) none _ fun _ x => decide (∃ i, x (some i) = true)).passive
    (addOne_refines _ _ _ _ fun _ _ => rfl)

/-- A copy that the decision ignores changes no cause and belongs to none. -/
theorem passive_copy : PassiveCopy := by
  intro n p v u
  have idle := watched_passive n p
  refine ⟨fun C => idle.cause v u C none, Version.spares fun d d' same => ?_⟩
  refine (idle u d none).trans (Eq.trans ?_ (idle u d' none).symm)
  exact congrArg (fun e => (repairs n).solve u e none) (funext fun j => same (.inl j) (by simp))

/-- Different places have different ranks, and the decision comes last. -/
theorem repairs_total (n : ℕ) : ∀ i j, (repairs n).rank i = (repairs n).rank j → i = j := by
  rintro (_ | i) (_ | j)
  · exact fun _ => rfl
  · exact fun h => (j.isLt.ne' h).elim
  · exact fun h => (i.isLt.ne h).elim
  · exact fun h => congrArg some (Fin.ext h)

/-- **A group that misses a one can be cleared.** Some refinement blames no member of `D` at the
context `u`. In all other contexts it blames every place. -/
theorem missed_group {n : ℕ} {u : Fin n → Bool} {i : Fin n} (one : u i = true)
    {D : Finset (Fin n)} (out : i ∉ D) :
    ∃ N : Model (Fin n → Bool) (Option (Fin n) ⊕ Extra (Option (Fin n)))
        (Sum.elim (fun _ => Bool) (ExtraVal fun _ => Bool)),
      Refines (Sum.inl (α := Option (Fin n))) N (repairs n) ∧
        ∀ (v : Version), ∀ k ∈ D, ¬ v.Blames N u (.inl (some k)) (.inl none) := by
  have early (w : Fin n → Bool) (k : Option (Fin n)) :
      (∃ j, k = some j ∧ (w = u → j ∉ D)) → (repairs n).rank k < (repairs n).rank none := by
    rintro ⟨j, rfl, _⟩
    exact j.isLt
  have meets (w : Fin n → Bool) (G : Option (Fin n) → Prop)
      (before : ∀ k, G k → (repairs n).rank k < (repairs n).rank none)
      (p : Passes (repairs n) w (Keeps (repairs n) w none) G) :
      ∃ k, G k ∧ ∃ j, k = some j ∧ (w = u → j ∉ D) := by
    have free : ¬ G none := fun g => Nat.lt_irrefl _ (before none g)
    by_cases same : w = u
    · subst same
      exact ⟨some i, (flat_pass one free).mp p i one, i, rfl, fun _ => out⟩
    · obtain ⟨k, mem, _⟩ := Version.member (v := .modified) p free
      cases k with
      | none => exact (free mem).elim
      | some j => exact ⟨some j, mem, j, rfl, fun e => (same e).elim⟩
  obtain ⟨N, ref, blamed⟩ := one_range_for (repairs n) none _ early
    (fun w k _ => ⟨⟨!(repairs n).actual w k, by simp⟩, ⟨!(repairs n).actual w none, by simp⟩⟩) meets
  refine ⟨N, ref, fun v k mem b => ?_⟩
  obtain ⟨j, e, no⟩ := ((blamed v u).1 (some k)).mp b
  exact no rfl (Option.some.inj e ▸ mem)

/-- The group of all ones is the smallest group that is certain to include a blamed bit. -/
theorem repair_group : RepairGroup := by
  intro n u ⟨j, one⟩ D
  have pass : Passes (repairs n) u (Keeps (repairs n) u none) (group D) ↔
      ∀ i, u i = true → i ∈ D := flat_pass one id
  refine ⟨fun v => ⟨fun all i high => ?_, fun sub ν W N ref => ?_⟩, pass, ?_⟩
  · by_contra out
    obtain ⟨N, ref, clear⟩ := missed_group high out
    obtain ⟨k, mem, b⟩ := all _ _ N ref
    exact clear v k mem b
  · obtain ⟨k, mem, b⟩ := someone_blamed (W := Sum.elim (fun _ => Bool) W)
      (e := Sum.inl (α := Option (Fin n))) inl_inj N (repairs n) ref (repairs_total n) v u
      (y := none) (G := group D) id (pass.mpr sub)
    cases k with
    | none => exact mem.elim
    | some i => exact ⟨i, mem, b⟩
  · rw [flat_zero rfl]
    refine forall_congr' fun i => ?_
    by_cases mem : i ∈ D
    · refine iff_of_true ?_ fun _ => mem
      exact (repairs n).solve_set (ite_eq_left mem)
    · rw [flat_free (ite_eq_right mem)]
      simp [mem]

end WhichStep.Joint
