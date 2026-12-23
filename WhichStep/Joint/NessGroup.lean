module

public import WhichStep.Joint.NessLists
public import WhichStep.Joint.NessScan

/-! # Exact qualitative tests for clearing an entire group under NESS

The optimistic test retains a step if it *can* keep its recorded answer.
The universal test asks that it *must* keep its answer. A single table,
chosen to change every changeable row, witnesses all universal losses.
-/

@[expose] public section

namespace WhichStep.Joint

open Structural Basic.Sequence Basic.Probability
open Replay (length_before_nil)

variable {V : Type} {T : ℕ} {g : List V → Bool} {s : Fin T → V}
    {K : TokenKernel V} {D S : Finset (Fin T)} {u : List V → V}
    {ν : Type} {W : ν → Type}
    {N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)}

theorem NessList.clears (list : NessList N S u) (out : S ⊆ Dᶜ) : NessClear N D u :=
  fun i hi cause => Finset.mem_compl.mp (out ((list i).mp cause)) hi

theorem NessClear.list (h : NessClear N D u) : ∃ S ⊆ Dᶜ, NessList N S u := by
  classical
  let S := Finset.univ.filter fun i : Fin T => Ness N u (.inl (some i)) (.inl none)
  have spec : NessList N S u := fun i => by simp [S]
  exact ⟨S, fun i hi => Finset.mem_compl.mpr fun mem => h i mem ((spec i).mpr hi), spec⟩

/-- At a table the largest stable set outside the group must itself fix
failure if the group can be cleared. -/
theorem clear_necessary [Inhabited V] (valid : Legal K s u)
    (fail : g (List.ofFn s) = false)
    (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g))
    (fin : FiniteReasons N u) (clear : NessClear N D u) :
    FixesFailure s g (retained (fun h a => u h = a) s D) := by
  obtain ⟨R, out, list⟩ := clear.list
  exact retained_iff.mpr ⟨R, out, (closed_iff_protects valid fail).mp
    (nessList_closed ref fin list)⟩

theorem clear_refinement [Inhabited V] [Nontrivial V] (K : TokenKernel V)
    (fail : g (List.ofFn s) = false) (D : Finset (Fin T)) :
    ∃ N : Model (List V → V) (Option (Fin T) ⊕ Option (Fin T))
      (Sum.elim (Value V) (Value V)),
      Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧
      (∀ u, FiniteReasons N u) ∧
      ∀ u, Legal K s u →
        (NessClear N D u ↔ FixesFailure s g (retained (fun h a => u h = a) s D)) := by
  let S (u : List V → V) := retained (fun h a => u h = a) s D
  obtain ⟨M, ref, fin, lists⟩ := adaptive_ness_list_refinement g S
  refine ⟨M, ref, fin, fun v ok => ⟨clear_necessary ok fail ref (fin v), fun grade => ?_⟩⟩
  obtain ⟨out, stable⟩ := retained_stable (fun h a => v h = a) s D
  exact ((lists v).1.mpr ((closed_iff_protects ok fail).mpr
    (protects_iff.mpr ⟨grade, stable⟩))).clears out

variable [Inhabited V] [Fintype V]

/-- Change the factual token whenever the conditional support permits
a different response. All legal tables agree on the rows that stay put. -/
theorem avoid_record (hK : IsRowStochastic K) (hs : Observed K s) :
    ∃ v, Legal K s v ∧ ∀ (x : Fin T → V) i, v (before [] x i) = s i →
      ∀ a, Allowed K s (before [] x i) a → a = s i := by
  classical
  obtain ⟨base, ok⟩ := exists_legal hK hs
  let v (h : List V) :=
    if hl : h.length < T then
      if changeable : ∃ a, Allowed K s h a ∧ a ≠ s ⟨h.length, hl⟩
      then changeable.choose else base h
    else default
  refine ⟨v, ⟨?_, fun h hl => dite_eq_right (not_lt.mpr hl)⟩, ?_⟩
  · intro h hl
    rw [show v h = _ from dite_eq_left hl]
    split
    · rename_i choice
      exact choice.choose_spec.1
    · exact ok.1 h hl
  · intro x i same a ha
    have lt := (length_before_nil x i).trans_lt i.isLt
    have idx : (⟨(before [] x i).length, lt⟩ : Fin T) = i := Fin.ext (length_before_nil x i)
    simp only [v, dite_eq_left lt, idx] at same
    by_contra ne
    have diff : ∃ b, Allowed K s (before [] x i) b ∧ b ≠ s i := ⟨a, ha, ne⟩
    rw [dite_eq_left diff] at same
    exact diff.choose_spec.2 same

/-- Clearing all members has matching possible and universal scan tests. -/
theorem ness_group_test : NessGroupTest := by
  intro V _ _ _ T K hK s hs g fail D
  constructor
  · rw [retained_iff]
    constructor
    · rintro ⟨ν, W, M, ref, fin, poss⟩
      obtain ⟨w, ok, clear⟩ := (possible_iff hK s _).mp poss
      obtain ⟨R, out, list⟩ := clear.list
      exact ⟨R, out, (joint_ness_lists hK hs fail R).1.mp
        ⟨ν, W, M, ref, fin, (possible_iff hK s _).mpr ⟨w, ok, list⟩⟩⟩
    · rintro ⟨R, out, prot⟩
      obtain ⟨ν, W, M, ref, fin, poss⟩ := (joint_ness_lists hK hs fail R).1.mpr prot
      obtain ⟨w, ok, list⟩ := (possible_iff hK s _).mp poss
      exact ⟨ν, W, M, ref, fin, (possible_iff hK s _).mpr ⟨w, ok, list.clears out⟩⟩
  · rw [retained_iff]
    constructor
    · rintro ⟨ν, W, M, ref, fin, all⟩
      obtain ⟨w, ok, worst⟩ := avoid_record hK hs
      obtain ⟨R, out, list⟩ := ((sure_iff hK s _).mp all w ok).list
      have prot := (closed_iff_protects ok fail).mp (nessList_closed ref (fin w) list)
      refine ⟨R, out, fun x agree => ?_⟩
      obtain ⟨grade, step⟩ := prot x agree
      exact ⟨grade, fun i hi => worst x i (step i hi)⟩
    · rintro ⟨R, out, prot⟩
      obtain ⟨ν, W, M, ref, fin, all⟩ := (joint_ness_lists hK hs fail R).2.mpr prot
      exact ⟨ν, W, M, ref, fin, (sure_iff hK s _).mpr
        fun w ok => ((sure_iff hK s _).mp all w ok).clears out⟩

end WhichStep.Joint
