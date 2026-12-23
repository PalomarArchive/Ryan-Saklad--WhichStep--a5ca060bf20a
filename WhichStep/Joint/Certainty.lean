module

public import WhichStep.Joint.CertaintyStatement
public import WhichStep.Joint.Lists

/-! # One unavoidable member, and a common table for every group and budget -/

@[expose] public section

namespace WhichStep.Joint

open Structural Basic.Sequence
open Replay (length_before_nil)

variable {V : Type} {T : ℕ} {s : Fin T → V} {g : List V → Bool}
    {D : Finset (Fin T)} {K : TokenKernel V} {u : List V → V} {k : ℕ}

/-- The obstruction is pointwise, even before selecting a sampler. -/
theorem hitsEveryList_iff [Nontrivial V] (v : Version) :
    HitsEveryList v g D u ↔ Pass g D u := by
  constructor
  · intro all
    obtain ⟨ν, W, N, ref, lists⟩ := list_refinement g (fun _ => Dᶜ)
    obtain ⟨i, hi, blamed⟩ := all _ _ N ref
    by_contra no
    have yes := (lists u).mpr (by simpa only [compl_compl] using no)
    exact (Finset.mem_compl.mp (((yes v).1 i).mp blamed)) hi
  · intro p ν W N ref
    obtain ⟨i, member, blamed⟩ := someone_blamed (W := Sum.elim (Value V) W)
      (e := Sum.inl (α := Option (Fin T))) inl_inj N (model T g) ref (model_total g) v u
      (y := none) (G := group D) (fun k => k) p
    cases i with
    | none => exact False.elim member
    | some i => exact ⟨i, member, blamed⟩

/-- Every version must name at least one member exactly for the certain groups. -/
theorem certain_group : CertainGroup := by
  intro V _ _ _ T K hK s hs g fail C v
  constructor
  · have eq : HitsEveryList v g C = Pass g C := funext fun _ => propext (hitsEveryList_iff v)
    rw [eq]
    exact sure_pass hK hs fail C
  · have test := ((joint_lists hK hs fail Cᶜ).1).trans (meets_forced hK hs fail Cᶜ)
    simpa only [compl_compl] using test

theorem mem_differences {x : Fin T → V} {i : Fin T} : i ∈ differences s x ↔ x i ≠ s i := by
  simp [differences]

variable [Inhabited V]

/-- At a fixed table, only edited tokens require permission from the group. -/
theorem pass_iff_edited (valid : Legal K s u) (fail : g (List.ofFn s) = false)
    (D : Finset (Fin T)) :
    Pass g D u ↔ ∃ x, g (List.ofFn x) = true ∧ ∀ i, Edited s u x i → i ∈ D := by
  rw [pass_iff valid fail]
  apply exists_congr
  intro x
  apply and_congr_right
  intro _
  refine forall_congr' fun i => ?_
  unfold Edited
  tauto

/-- Editing the recorded transcript itself suffices at every legal table. -/
theorem AcceptedEdit.within (edit : AcceptedEdit s g D k) (valid : Legal K s u)
    (fail : g (List.ofFn s) = false) : Within g D k u := by
  obtain ⟨x, win, sub, card⟩ := edit
  exact ⟨_, sub, card, (pass_iff_edited valid fail _).mpr
    ⟨x, win, fun _ changed => mem_differences.mpr changed.1⟩⟩

/-- A repeating table gives a single test for every group and budget. -/
theorem within_repeating (valid : Legal K s u) (repeatAt : Repeats s u)
    (fail : g (List.ofFn s) = false) : Within g D k u ↔ AcceptedEdit s g D k := by
  refine ⟨?_, fun edit => edit.within valid fail⟩
  rintro ⟨C, sub, card, p⟩
  obtain ⟨x, win, needed⟩ := (pass_iff_edited valid fail C).mp p
  have paid : differences s x ⊆ C := by
    intro i hi
    have ne := mem_differences.mp hi
    exact needed i ⟨ne, by rw [repeatAt i _ (length_before_nil x i)]; exact ne⟩
  exact ⟨x, win, paid.trans sub, (Finset.card_le_card paid).trans card⟩

theorem RecordedPossible.table (supp : RecordedPossible K s) : ∃ u, Legal K s u ∧ Repeats s u := by
  let v (h : List V) := if hl : h.length < T then s ⟨h.length, hl⟩ else default
  have same : Repeats s v := by
    intro i h len
    rw [show v h = _ from dite_eq_left (len.trans_lt i.isLt)]
    exact congrArg s (Fin.ext len)
  refine ⟨v, ⟨fun h lt => ?_, fun h ge => dite_eq_right (not_lt.mpr ge)⟩, same⟩
  refine ⟨?_, fun i eq => same i h ((congrArg List.length eq).trans (length_before_nil s i))⟩
  rw [same ⟨h.length, lt⟩ h rfl]
  exact supp _ _ rfl

/-- An edit test requiring neither reruns nor access to hidden noise. -/
theorem edit_test : EditTest := by
  intro V _ _ T K hK s hs g fail
  have test (C : Finset (Fin T)) (j : ℕ) :
      (∀ u, Legal K s u → Within g C j u) ↔ Force K s g C T [] j :=
    (sure_iff hK s _).symm.trans (group_test hK hs fail C j).1
  have one (C j) (e : AcceptedEdit s g C j) := (test C j).mp fun _ ok => e.within ok fail
  refine ⟨one, fun supp => ?_⟩
  obtain ⟨w, valid, same⟩ := supp.table
  refine ⟨w, valid, same, fun C j => ?_⟩
  have eq := within_repeating (D := C) (k := j) valid same fail
  exact ⟨⟨fun f => eq.mp ((test C j).mpr f _ valid), one C j⟩, eq⟩

end WhichStep.Joint
