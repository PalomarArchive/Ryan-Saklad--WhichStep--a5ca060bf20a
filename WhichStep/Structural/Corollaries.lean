module

public import WhichStep.Structural.CorollariesStatement
public import WhichStep.Structural.OneBit

/-! # Short corollaries on the range of verdicts

The proofs combine theorems of other files.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

section

variable {U ι : Type} {V : ι → Type}

/-- The groups that are to pass if `A` is to be cleared. The members before the outcome pass in
the original model, or one of them is outside `A`. -/
def sparing (M : Model U ι V) (A : ι → Prop) : U → ι → (ι → Prop) → Prop := fun u z C =>
  Passes M u (Keeps M u z) (fun i => C i ∧ M.rank i < M.rank z) ∨
    ∃ i, C i ∧ M.rank i < M.rank z ∧ ¬ A i

/-- This choice of groups is permitted. -/
theorem sparing_choice (M : Model U ι V) (A : ι → Prop) : Choice M (sparing M A) where
  keep u z _ hz := fun ⟨_, b, h⟩ =>
    .inl (passes_mono M u _ (fun _ hi => ⟨hi.1, hi.2.2⟩) (passes_before M u z hz b h))
  up u _ _ _ sub h := h.imp (passes_mono M u _ fun i hi => ⟨sub i hi.1, hi.2⟩)
    (fun ⟨i, hi, r⟩ => ⟨i, sub i hi, r⟩)
  before u _ _ h := h.imp (passes_mono M u _ fun _ hi => ⟨hi, hi.2⟩)
    (fun ⟨i, hi, l, r⟩ => ⟨i, ⟨hi, l⟩, l, r⟩)
  empty u z h := h.elim
    (fun p => passes_empty M u (Keeps M u z) rfl (passes_mono M u _ (fun _ hi => hi.1) p))
    (fun ⟨_, hi, _⟩ => hi)

end

/-- **One refinement clears a group wherever this is possible.** -/
theorem cleared_wherever_possible : ClearedWhereverPossible := by
  intro U ι V M two y A hA
  refine ⟨?_, fun total ⟨_, bound⟩ ν V' N ref u clear =>
    (clearance M total bound two u y A hA).mp ⟨ν, V', N, ref, clear⟩⟩
  obtain ⟨N, ref, _, passes, _⟩ := one_bit_enough U ι V M two _ (sparing_choice M A)
  refine ⟨N, ref, fun u no => ?_⟩
  rintro G hy ⟨_, p, least⟩ a ha hGa
  -- every member of `G` before `y` is in `A`, since anybody else would pass alone
  have inside : ∀ i, G (.inl i) → M.rank i < M.rank y → A i := by
    intro i hi l
    refine Classical.byContradiction fun n => ?_
    have one := (passes u y (fun k => k = .inl i) (fun q => hy (q ▸ hi))).mpr
      (.inr ⟨i, rfl, l, n⟩)
    have q := least (fun k => k = .inl i) (fun k hk => hk ▸ hi)
      ((ac2_iff_passes N u _ _).mpr one) (.inl a) hGa
    exact n (Sum.inl.inj q ▸ ha)
  rcases (passes u y G hy).mp ((ac2_iff_passes N u _ _).mp p) with p | ⟨i, hi, l, n⟩
  · exact no (passes_mono M u _ (fun i hi => inside i hi.1 hi.2) p)
  · exact n (inside i hi l)

/-- **Two people who could each have been replaced by the other** can both be cleared, but not by
the same refinement. -/
theorem never_both_cleared : NeverBothCleared := by
  intro U ι V M total ⟨m, bound⟩ two u a b y ha hb pa pb pab
  refine ⟨?_, fun h => (clearance M total bound two u y _ ?_).mp h pab⟩
  · rintro c (rfl | rfl)
    · exact (clearance M total bound two u y _ (fun q => ha q.symm)).mpr pa
    · exact (clearance M total bound two u y _ (fun q => hb q.symm)).mpr pb
  · exact fun q => q.elim (fun q => ha q.symm) (fun q => hb q.symm)

/-- **More detail can always undo a joint cause.** -/
theorem joint_cause_undone : JointCauseUndone := by
  intro U ι V M v u C y cause ⟨a, b, ca, cb, ab⟩
  obtain ⟨x, hx, l, ⟨x', nx⟩, ⟨y', ny⟩⟩ := Version.member cause.2.1 cause.1
  obtain ⟨N, ref, h⟩ := one_variable_blames M l (two_of_ne nx) (two_of_ne ny)
  refine ⟨N, x, hx, ref, fun v' => ⟨h v' u, fun g => ab ?_⟩⟩
  have only : ∀ c, C c → c = x := fun c hc =>
    inl_inj _ _ ((iff_of_eq (congrFun (g.alone ⟨x, hx, rfl⟩ (h v' u).2.1) (.inl c))).mp
      ⟨c, hc, rfl⟩)
  exact (only a ca).trans (only b cb).symm

/-- **The range of the NESS test for finitely many variables.** -/
theorem ness_range_finite : NessRangeFinite := by
  intro U ι V M ⟨l, all⟩ two C before
  obtain ⟨here, any⟩ := ness_range M C (fun _ _ => ⟨l, fun i _ => all i⟩) before
    (fun _ y i _ => ⟨two i _, two y _⟩)
  refine ⟨⟨?_, fun h => ?_⟩, fun h => ?_⟩
  · rintro ⟨ν, V', N, ⟨l', all'⟩, ref, h⟩
    have fin : FiniteBefore N := finiteBefore_of_list N (l.map .inl ++ l'.map .inr) (by
      rintro (i | k)
      · exact List.mem_append_left _ (List.mem_map_of_mem (all i))
      · exact List.mem_append_right _ (List.mem_map_of_mem (all' k)))
    exact any ν V' N ref (finiteReasons_of_before fin) (fun u y i _ => h u y i)
  · obtain ⟨N, ref, _, q⟩ := here.mpr h
    exact ⟨ι, V, N, ⟨l, all⟩, ref, q⟩
  · obtain ⟨N, ref, _, q⟩ := here.mpr h
    exact ⟨N, ref, q⟩

end WhichStep.Structural
