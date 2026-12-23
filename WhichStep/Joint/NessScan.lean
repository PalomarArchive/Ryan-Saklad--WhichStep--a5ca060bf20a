module

public import WhichStep.Joint.NessGroupStatement
public import WhichStep.Joint.Structure

/-! # The chronological scan finds the greatest set of retainable steps

A step's admissibility can depend only on constraints on earlier steps.
Including another step helps with all subsequent tests. This is why a
single pass suffices, even with zero transition probabilities.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence

variable {V : Type} {T : ℕ} {g : List V → Bool}
    {s : Fin T → V} {Q : List V → V → Prop} {D S R : Finset (Fin T)}

/-- Every retained step must meet the row condition at every prefix
consistent with earlier retained steps. -/
def Stable (Q : List V → V → Prop) (s : Fin T → V) (S : Finset (Fin T)) : Prop :=
  ∀ x : Fin T → V, (∀ j ∈ S, x j = s j) → ∀ i ∈ S, Q (before [] x i) (s i)

theorem protects_iff : Protects Q s g S ↔ FixesFailure s g S ∧ Stable Q s S :=
  ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩,
    fun ⟨grade, steps⟩ x hx => ⟨grade x hx, steps x hx⟩⟩

theorem FixesFailure.mono (h : FixesFailure s g S) (sub : S ⊆ R) : FixesFailure s g R :=
  fun x hx => h x fun i hi => hx i (sub hi)

theorem Requested.anti {i : Fin T} {h : List V} (sub : S ⊆ R)
    (req : Requested s (insert i R) i h) : Requested s (insert i S) i h := by
  rcases req with fact | ⟨_, x, agree, eq⟩
  · exact .inl fact
  exact .inr ⟨Finset.mem_insert_self _ _, x, fun j hj =>
    agree j ((Finset.insert_subset_insert i sub) hj), eq⟩

theorem scan_stable (todo : List (Fin T)) (clear : S ⊆ Dᶜ) (ok : Stable Q s S) :
    scan Q s D todo S ⊆ Dᶜ ∧ Stable Q s (scan Q s D todo S) := by
  classical
  induction todo generalizing S with
  | nil => exact ⟨clear, ok⟩
  | cons i rest ih =>
    rw [scan]
    split
    · rename_i keep
      apply ih
      · exact Finset.insert_subset (Finset.mem_compl.mpr keep.1) clear
      intro x agree j hj
      rcases Finset.mem_insert.mp hj with rfl | old
      · exact keep.2 _ (.inr ⟨Finset.mem_insert_self _ _, x, agree, rfl⟩)
      · exact ok x (fun _ hm => agree _ (Finset.mem_insert_of_mem hm)) j old
    · exact ih clear ok

theorem retained_stable (Q : List V → V → Prop) (s : Fin T → V) (D : Finset (Fin T)) :
    retained Q s D ⊆ Dᶜ ∧ Stable Q s (retained Q s D) :=
  scan_stable _ (Finset.empty_subset _) fun _ _ _ hi => False.elim (Finset.notMem_empty _ hi)

/-- If every earlier constraint from a stable set has already been met,
the current step of that set can be kept. -/
theorem canKeep_of_stable (clear : R ⊆ Dᶜ) (ok : Stable Q s R) {i : Fin T} (hi : i ∈ R)
    (prev : ∀ j ∈ R, j < i → j ∈ S) : CanKeep Q s D i S := by
  refine ⟨Finset.mem_compl.mp (clear hi), ?_⟩
  rintro h (rfl | ⟨_, x, agree, rfl⟩)
  · exact ok s (fun _ _ => rfl) i hi
  let y : Fin T → V := fun j => if j < i then x j else s j
  have fixed : ∀ j ∈ R, y j = s j := by
    intro j hj
    by_cases lt : j < i
    · exact (ite_eq_left lt).trans (agree j (Finset.mem_insert_of_mem (prev j hj lt)))
    · exact ite_eq_right lt
  have pref : before [] y i = before [] x i := by
    rw [← prior_history, ← prior_history]
    apply congrArg List.ofFn
    funext j
    exact ite_eq_left (show (⟨j.val, j.isLt.trans i.isLt⟩ : Fin T) < i from j.isLt)
  rw [← pref]
  exact ok y fixed i hi

theorem scan_greatest (clear : R ⊆ Dᶜ) (ok : Stable Q s R)
    (todo : List (Fin T)) (order : todo.Pairwise (· < ·)) (S : Finset (Fin T))
    (remaining : ∀ i ∈ R, i ∈ S ∨ i ∈ todo) : R ⊆ scan Q s D todo S := by
  classical
  induction todo generalizing S with
  | nil => exact fun i hi => (remaining i hi).resolve_right List.not_mem_nil
  | cons i rest ih =>
    obtain ⟨before, sorted⟩ := List.pairwise_cons.mp order
    have earlier (j) (hj : j ∈ R) (lt : j < i) : j ∈ S := by
      rcases remaining j hj with old | pending
      · exact old
      rcases List.mem_cons.mp pending with eq | later
      · exact (lt.ne eq).elim
      · exact (lt.asymm (before j later)).elim
    rw [scan]
    split
    · apply ih sorted
      intro j hj
      rcases remaining j hj with old | pending
      · exact .inl (Finset.mem_insert_of_mem old)
      rcases List.mem_cons.mp pending with rfl | later
      · exact .inl (Finset.mem_insert_self _ _)
      · exact .inr later
    · rename_i skip
      apply ih sorted
      intro j hj
      rcases remaining j hj with old | pending
      · exact .inl old
      rcases List.mem_cons.mp pending with rfl | later
      · exact (skip (canKeep_of_stable clear ok hj earlier)).elim
      · exact .inr later

theorem retained_greatest (clear : R ⊆ Dᶜ) (ok : Stable Q s R) :
    R ⊆ retained Q s D :=
  scan_greatest clear ok _ (List.sortedLT_finRange _).pairwise ∅
    fun i _ => .inr (List.mem_finRange i)

theorem retained_iff : FixesFailure s g (retained Q s D) ↔ ∃ S ⊆ Dᶜ, Protects Q s g S := by
  obtain ⟨clear, ok⟩ := retained_stable Q s D
  constructor
  · exact fun h => ⟨_, clear, protects_iff.mpr ⟨h, ok⟩⟩
  · rintro ⟨R, out, prot⟩
    obtain ⟨grade, stable⟩ := protects_iff.mp prot
    exact grade.mono (retained_greatest out stable)

end WhichStep.Joint
