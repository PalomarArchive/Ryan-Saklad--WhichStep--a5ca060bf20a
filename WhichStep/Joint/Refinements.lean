module

public import WhichStep.Joint.Single
public import WhichStep.Structural.CauseFamilies

/-! # Applying the refinement theorems at a fixed table

Which verdicts persist at a known response table? For a negative answer about
a larger group, modified HP requires a proper passing subset. Updated HP only
requires the group itself to pass. Original HP only admits singleton causes.
-/

@[expose] public section

namespace WhichStep.Joint

open Structural

variable {V : Type} {T : ℕ} {C : Finset (Fin T)}

/-- Ranks of old variables in a run are distinct. -/
theorem model_total (g : List V → Bool) :
    ∀ i j, (model T g).rank i = (model T g).rank j → i = j := by
  rintro (_ | i) (_ | j)
  · exact fun _ => rfl
  · exact fun h => (j.isLt.ne' h).elim
  · exact fun h => (i.isLt.ne h).elim
  · exact fun h => congrArg some (Fin.ext h)

private theorem bound (g : List V → Bool) :
    ∀ i, (model T g).rank i < T + 1 := by
  rintro (_ | i)
  · exact Nat.lt_succ_self _
  · exact i.isLt.trans (Nat.lt_succ_self _)

/-- Every step and the terminal bit admit at least one alternative. -/
theorem step_alternatives [Nontrivial V] :
    ∀ i (v : Value V (T := T) i), ∃ w, w ≠ v := by
  rintro (_ | i) v
  · exact exists_ne (α := Bool) v
  · exact exists_ne (α := V) v

private theorem steps_before (g : List V → Bool) (C : Finset (Fin T)) :
    ∀ j, group C j → (model T g).rank j < (model T g).rank none := by
  rintro (_ | i) h
  · exact False.elim h
  · exact i.isLt

private theorem several (many : 1 < C.card) :
    ∃ i j, group C i ∧ group C j ∧ i ≠ j := by
  obtain ⟨i, j, hi, hj, ne⟩ := Finset.one_lt_card_iff.mp many
  exact ⟨some i, some j, hi, hj, fun eq => ne (Option.some.inj eq)⟩

private theorem eq_one {x : Option (Fin T)} (eq : group C = fun k => k = x) :
    C.card = 1 := by
  cases x with
  | none => exact False.elim ((iff_of_eq (congrFun eq none)).mpr rfl)
  | some i =>
    apply Finset.card_eq_one.mpr
    refine ⟨i, Finset.ext fun j => ?_⟩
    simpa [group] using iff_of_eq (congrFun eq (some j))

/-- A yes persists in all refinements precisely for a passing singleton. -/
theorem fixed_true (v : Version) (g : List V → Bool) (C : Finset (Fin T)) (u : List V → V) :
    Fixed v g C true u ↔ C.card = 1 ∧ Pass g C u := by
  simp only [Fixed, iff_true, what_survives]
  constructor
  · rintro ⟨x, eq, h⟩
    exact ⟨eq_one eq, h.2.1⟩
  · rintro ⟨one, p⟩
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp one
    exact ⟨some i, group_singleton i, (single_iff g i u).mpr p⟩

/-- Each singleton is blamed in a suitable one-variable refinement. -/
theorem singleton_no [Nontrivial V] (v : Version) (g : List V → Bool) (i : Fin T) (u : List V → V) :
    ¬ Fixed v g {i} false u := by
  obtain ⟨N, ref, all⟩ := one_variable_blames (model T g) (x := some i) (y := none)
    i.isLt (step_alternatives _) (step_alternatives _)
  intro h
  apply Bool.false_ne_true
  apply (h _ _ N ref).mp
  rw [old_single.mpr (group_singleton i)]
  exact all v u

/-- The original definition admits only singleton causes. -/
theorem original_no (g : List V → Bool) (many : 1 < C.card) (u : List V → V) :
    Fixed .original g C false u := by
  intro ν W N ref
  refine ⟨fun yes => ?_, fun h => False.elim (Bool.false_ne_true h)⟩
  obtain ⟨i, j, hi, hj, ne⟩ := several many
  obtain ⟨x, eq⟩ := original_cause_single yes
  have same (k) (hk : group C k) : (Sum.inl k : Option (Fin T) ⊕ ν) = x :=
    (iff_of_eq (congrFun eq (.inl k))).mp ⟨k, hk, rfl⟩
  exact False.elim (ne (Sum.inl.inj ((same i hi).trans (same j hj).symm)))

/-- Updated HP has a permanent no for a larger group exactly if that group
already passes under modified HP. -/
theorem updated_no [Nontrivial V] (g : List V → Bool) (many : 1 < C.card) (u : List V → V) :
    Fixed .updated g C false u ↔ Pass g C u := by
  constructor
  · intro no
    obtain ⟨N, ref, iff⟩ := updated_group (model T g) (model_total g) step_alternatives
      (steps_before g C) (several many)
    by_contra np
    exact Bool.false_ne_true ((no _ _ N ref).mp ((iff u).mpr np))
  · intro p ν W N ref
    refine ⟨fun h => ?_, fun h => False.elim (Bool.false_ne_true h)⟩
    obtain ⟨i, eq⟩ := updated_cause_of_passing (W := Sum.elim (Value V) W)
      (e := Sum.inl (α := Option (Fin T))) inl_inj N (model T g) ref (model_total g) u p h
    exact False.elim (many.ne' (eq_one eq))

/-- A proper passing subset remains a strict obstruction to minimality. -/
theorem modified_obstruction (g : List V → Bool) (many : 1 < C.card) (u : List V → V)
    (p : Within g C (C.card - 1) u) : Fixed .modified g C false u := by
  obtain ⟨D, sub, size, pass⟩ := p
  intro ν W N ref
  refine ⟨fun h => ?_, fun h => False.elim (Bool.false_ne_true h)⟩
  have pers := passes_persists (W := Sum.elim (Value V) W)
    (e := Sum.inl (α := Option (Fin T))) inl_inj N (model T g) ref u none (group D) pass
  have small : ∀ k, old (ν := ν) (group D) k → old (group C) k := by
    rintro _ ⟨(_ | i), hi, rfl⟩
    · exact False.elim hi
    · exact ⟨some i, sub hi, rfl⟩
  have rev : C ⊆ D := by
    intro i hi
    obtain ⟨j, hj, eq⟩ := h.2.2 _ small pers (.inl (some i)) ⟨some i, hi, rfl⟩
    cases Sum.inl.inj eq
    exact hj
  have := Finset.card_le_card rev
  omega

/-- If no proper subset passes then a passing predicate inside the proposed
group must contain that whole group. -/
private theorem covers (g : List V → Bool) (u : List V → V)
    (no : ¬ Within g C (C.card - 1) u) (D : Option (Fin T) → Prop)
    (sub : ∀ i, D i → group C i) (p : Passes (model T g) u (Keeps (model T g) u none) D) :
    ∀ i, group C i → D i := by
  classical
  let E := Finset.univ.filter fun i : Fin T => D (some i)
  have mem (i : Fin T) : i ∈ E ↔ D (some i) := by simp [E]
  have inside : E ⊆ C := fun {i} hi => sub _ ((mem i).mp hi)
  have rev : C ⊆ E := by
    by_contra small
    have lt := Finset.card_lt_card (show E ⊂ C from ⟨inside, small⟩)
    apply no
    refine ⟨E, inside, by omega, passes_mono _ _ _ ?_ p⟩
    rintro (_ | i) hi
    · exact sub _ hi
    · exact (mem i).mpr hi
  rintro (_ | i) hi
  · exact False.elim hi
  · exact (mem i).mp (rev hi)

/-- The converse for modified HP. At contexts with no proper passing subset
ask for this group and every outside singleton. At all other contexts and
outcomes ask for every earlier singleton. One refinement handles them all. -/
theorem modified_no [Nontrivial V] (g : List V → Bool) (many : 1 < C.card) (u : List V → V) :
    Fixed .modified g C false u ↔ Within g C (C.card - 1) u := by
  refine ⟨fun h => ?_, modified_obstruction g many u⟩
  by_contra no
  obtain ⟨i₁, i₂, h₁, h₂, ne⟩ := several many
  let M := model T g
  let here := fun t z => z = (none : Option (Fin T)) ∧ ¬ Within g C (C.card - 1) t
  let family := fun (t : List V → V) z (D : Option (Fin T) → Prop) =>
    (here t z ∧ D = group C) ∨
      ∃ i, M.rank i < M.rank z ∧ (here t z → ¬ group C i) ∧ D = fun k => k = i
  have choice : CauseChoice M family := by
    refine ⟨?_, ?_, ?_⟩
    · rintro t z D (⟨⟨rfl, _⟩, rfl⟩ | ⟨i, l, _, rfl⟩) j hj
      · exact steps_before g C j hj
      · exact hj ▸ l
    · rintro t z D (⟨_, rfl⟩ | ⟨i, _, _, rfl⟩)
      · exact ⟨i₁, h₁⟩
      · exact ⟨i, rfl⟩
    · rintro t z D E (⟨_, rfl⟩ | ⟨i, _, c, rfl⟩) (⟨q, rfl⟩ | ⟨j, _, _, rfl⟩) sub k hk
      · exact hk
      · exact absurd ((sub _ h₁).trans (sub _ h₂).symm) ne
      · exact absurd (sub i rfl) (c q)
      · exact hk.trans (sub i rfl).symm
  have meets : ∀ t z D, (∀ i, D i → M.rank i < M.rank z) →
      Passes M t (Keeps M t z) D → ∃ E, family t z E ∧ ∀ i, E i → D i := by
    intro t z D prev p
    by_cases out : ∃ i, D i ∧ (here t z → ¬ group C i)
    · obtain ⟨i, di, outside⟩ := out
      exact ⟨_, .inr ⟨i, prev i di, outside, rfl⟩, fun _ eq => eq ▸ di⟩
    obtain ⟨j, dj, _⟩ := Version.member (v := .modified) p
      (fun d => Nat.lt_irrefl _ (prev _ d))
    have q : here t z := by
      by_contra away
      exact out ⟨j, dj, fun e => absurd e away⟩
    have inside (i) (di : D i) : group C i := by
      by_contra nc
      exact out ⟨i, di, fun _ => nc⟩
    obtain ⟨rfl, small⟩ := q
    exact ⟨group C, .inl ⟨⟨rfl, small⟩, rfl⟩, covers g t small D inside p⟩
  obtain ⟨ν, W, N, ref, realizes⟩ := (modified_range_iff M (model_total g) (bound g) step_alternatives
    family choice).mpr meets
  apply Bool.false_ne_true
  apply (h ν W N ref).mp
  apply (realizes u none _ ⟨i₁, i₁, h₁, rfl⟩).mpr
  exact ⟨group C, .inl ⟨⟨rfl, no⟩, rfl⟩, rfl⟩

end WhichStep.Joint
