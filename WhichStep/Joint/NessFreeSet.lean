module

public import WhichStep.Joint.NessFreeSetStatement
public import WhichStep.Joint.NessGroup
public import WhichStep.Joint.RepairCertificate

/-! # The procedure for the NESS test stops at the complement of the scan

A set at which no further step can join is exactly the complement of a stable list. The scan finds
the greatest stable list outside the group, so its complement is the least such set. This gives the
answer to the question whether some step of the group must be a NESS cause.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability
open Replay Structural

variable {V : Type} {T : ℕ} {K : TokenKernel V} {s : Fin T → V} {g : List V → Bool}
  {D C E : Finset (Fin T)}

/-- A possible recorded token meets the condition of the conditional support at every history of
its length. -/
theorem allowed_recorded {i : Fin T} {h : List V} (len : h.length = i) (pos : 0 < K h (s i)) :
    Allowed K s h (s i) := by
  refine ⟨pos, fun j eq => congrArg s (Fin.ext ?_)⟩
  rw [← len, eq, length_before_nil]

/-- The scan depends only on the row condition for recorded tokens. -/
theorem retained_congr {Q Q' : List V → V → Prop}
    (same : ∀ (i : Fin T) (h : List V), h.length = i → (Q h (s i) ↔ Q' h (s i)))
    (D : Finset (Fin T)) : retained Q s D = retained Q' s D := by
  have le {P P' : List V → V → Prop}
      (imp : ∀ (i : Fin T) (h : List V), h.length = i → P h (s i) → P' h (s i)) :
      retained P s D ⊆ retained P' s D := by
    obtain ⟨out, ok⟩ := retained_stable P s D
    exact retained_greatest out fun x agree i hi =>
      imp i _ (length_before_nil x i) (ok x agree i hi)
  exact (le fun i h len => (same i h len).mp).antisymm (le fun i h len => (same i h len).mpr)

namespace FreeSet

/-- No step can join a set exactly if the steps outside it form a stable list. -/
theorem stuck_iff_stable (nonneg : ∀ h a, 0 ≤ K h a) :
    (∀ E', ¬ Joins K s E E') ↔ Stable (Allowed K s) s Eᶜ := by
  constructor
  · intro stuck x agree i hi
    refine allowed_recorded (length_before_nil x i) ((nonneg _ _).lt_of_ne fun zero => ?_)
    exact stuck _ ⟨i, Finset.mem_compl.mp hi,
      ⟨x, fun j hj => agree j (Finset.mem_compl.mpr hj), zero.symm⟩, rfl⟩
  · rintro stable E' ⟨r, out, ⟨x, agree, zero⟩, -⟩
    exact (stable x (fun j hj => agree j (Finset.mem_compl.mp hj)) r
      (Finset.mem_compl.mpr out)).1.ne' zero

/-- Every step that joins on the way belongs to each set containing the start at which the procedure
is stuck. -/
theorem joined_subset (reach : Relation.ReflTransGen (Joins K s) D E) (sub : D ⊆ C)
    (stable : Stable (Allowed K s) s Cᶜ) : E ⊆ C := by
  induction reach with
  | refl => exact sub
  | tail _ join ih =>
    obtain ⟨r, -, ⟨x, agree, zero⟩, rfl⟩ := join
    refine Finset.insert_subset (by_contra fun out => ?_) ih
    exact (stable x (fun j hj => agree j fun mem => Finset.mem_compl.mp hj (ih mem)) r
      (Finset.mem_compl.mpr out)).1.ne' zero

/-- The procedure only adds steps. -/
theorem start_subset (reach : Relation.ReflTransGen (Joins K s) D E) : D ⊆ E := by
  induction reach with
  | refl => exact Finset.Subset.refl _
  | tail _ join ih =>
    obtain ⟨r, -, -, rfl⟩ := join
    exact ih.trans (Finset.subset_insert _ _)

/-- Wherever the procedure stops, it has reached the complement of the scan. -/
theorem stopped_eq (nonneg : ∀ h a, 0 ≤ K h a)
    (reach : Relation.ReflTransGen (Joins K s) D E) (stuck : ∀ E', ¬ Joins K s E E') :
    E = (retained (Allowed K s) s D)ᶜ := by
  obtain ⟨out, ok⟩ := retained_stable (Allowed K s) s D
  refine (joined_subset reach (Finset.subset_compl_comm.mp out) (by rwa [compl_compl])).antisymm ?_
  have stable := (stuck_iff_stable nonneg).mp stuck
  have least := retained_greatest (Finset.compl_subset_compl.mpr (start_subset reach)) stable
  exact compl_le_iff_compl_le.mp least

/-- The procedure stops. -/
theorem procedure_stops (K : TokenKernel V) (s : Fin T → V) (D : Finset (Fin T)) :
    ∃ E, Relation.ReflTransGen (Joins K s) D E ∧ ∀ E', ¬ Joins K s E E' := by
  obtain ⟨E, reach, top⟩ := (Set.toFinite
    {E | Relation.ReflTransGen (Joins K s) D E}).exists_maximal ⟨D, .refl⟩
  refine ⟨E, reach, fun E' join => ?_⟩
  have back := top (reach.tail join) (by
    obtain ⟨r, -, -, rfl⟩ := join
    exact Finset.subset_insert _ _)
  obtain ⟨r, out, -, rfl⟩ := join
  exact out (back (Finset.mem_insert_self _ _))

end FreeSet

variable [Fintype V] [Inhabited V] [Nontrivial V]

/-- One fixed list suffices to clear a group for certain. -/
theorem fixed_list : FixedList := by
  intro V _ _ _ T K hK s hs g fail D
  rw [(ness_group_test hK hs fail D).2, retained_iff]
  exact exists_congr fun S => and_congr_right fun _ => (joint_ness_lists hK hs fail S).2.symm

/-- Some step of the group must be a NESS cause exactly if some successful transcript agrees with
the record at all steps kept by the scan. -/
theorem mustNess_iff (hK : IsRowStochastic K) (hs : Observed K s)
    (fail : g (List.ofFn s) = false) (D : Finset (Fin T)) :
    MustNess K s g D ↔ ∃ x : Fin T → V, g (List.ofFn x) = true ∧
      ∀ i ∈ retained (Allowed K s) s D, x i = s i := by
  have test := not_congr (ness_group_test hK hs fail D).1
  have must : MustNess K s g D ↔ ¬ CanClear g D (PossibleOnRun K s) := by
    constructor
    · rintro all ⟨ν, W, N, ref, fin, possible⟩
      obtain ⟨u, valid, clear⟩ := (possible_iff hK s _).mp possible
      have sure := @all ν W N ref fin
      rw [sure_iff hK] at sure
      obtain ⟨i, mem, cause⟩ := sure u valid
      exact clear i mem cause
    · intro never ν W N ref fin
      rw [sure_iff hK]
      intro u valid
      by_contra clear
      exact never ⟨ν, W, N, ref, fin, (possible_iff hK s _).mpr
        ⟨u, valid, fun i mem cause => clear ⟨i, mem, cause⟩⟩⟩
  rw [must, test, FixesFailure]
  push Not
  exact exists_congr fun x => by rw [and_comm, Bool.ne_false_iff]

/-- The free set, its independence of the order, and the test for blame under NESS. -/
theorem free_set : FreeSet := by
  classical
  intro V _ _ _ T K hK s hs
  refine ⟨fun D => ⟨?_, fun E reach stuck =>
    FreeSet.stopped_eq (fun h a => hK.nonneg h a) reach stuck,
    fun {g} fail => ?_⟩, ?_, fun u valid prefers D => retained_congr (fun i h len => ?_) D⟩
  · obtain ⟨E, reach, stuck⟩ := FreeSet.procedure_stops K s D
    rwa [← FreeSet.stopped_eq (fun h a => hK.nonneg h a) reach stuck]
  · rw [mustNess_iff hK hs fail D]
    simp only [Finset.mem_compl, not_not]
  · obtain ⟨base, ok⟩ := exists_legal hK hs
    let u (h : List V) : V := if lt : h.length < T then
      (if 0 < K h (s ⟨h.length, lt⟩) then s ⟨h.length, lt⟩ else base h) else default
    refine ⟨u, ⟨fun h lt => ?_, fun h le => dite_eq_right (not_lt.mpr le)⟩, fun i h len pos => ?_⟩
    · simp only [u, dite_eq_left lt]
      split
      · rename_i pos
        exact allowed_recorded (i := ⟨h.length, lt⟩) rfl pos
      · exact ok.1 h lt
    · have lt : h.length < T := len.trans_lt i.isLt
      have eq : (⟨h.length, lt⟩ : Fin T) = i := Fin.ext len
      simp only [u, dite_eq_left lt, eq, ite_eq_left pos]
  · constructor
    · intro eq
      have answer := valid.1 h (len.trans_lt i.isLt)
      rwa [eq] at answer
    · exact fun ok => prefers i h len ok.1

/-- Forced passing gives a NESS cause in the group. The converse needs the recorded tokens to stay
possible. -/
theorem ness_against_modified : NessAgainstModified := by
  intro V _ _ _ T K hK s hs g fail D
  constructor
  · intro force ν W N ref fin
    rw [← sure_pass hK hs fail D, sure_iff hK] at force
    rw [sure_iff hK]
    intro u valid
    have large := passes_persists (W := Sum.elim (Value V) W)
      (e := Sum.inl (α := Option (Fin T))) inl_inj N (model T g) ref u none (group D)
      (force u valid)
    obtain ⟨_, ⟨i, mem, rfl⟩, cause⟩ := ness_of_passes (fin u)
      (fun ⟨i, mem, eq⟩ => by cases Sum.inl.inj eq; exact mem) large
    cases i with
    | none => exact mem.elim
    | some i => exact ⟨i, mem, cause⟩
  · intro possible must
    obtain ⟨x, win, agree⟩ := (mustNess_iff hK hs fail D).mp must
    have kept : Dᶜ ⊆ retained (Allowed K s) s D :=
      retained_greatest (Finset.Subset.refl _) fun y _ i _ =>
        allowed_recorded (length_before_nil y i) (possible i _ (length_before_nil y i))
    rw [← sure_pass hK hs fail D, sure_iff hK]
    intro u valid
    refine (pass_iff valid fail D).mpr ⟨x, win, fun i => ?_⟩
    by_cases mem : i ∈ D
    · exact .inl mem
    · exact .inr (.inl (agree i (kept (Finset.mem_compl.mpr mem))))

/-- A query that must be blamed under NESS, though no change of it passes. -/
theorem query_alone : QueryAlone := by
  intro K hK first zero one g
  let s : Fin 2 → Fin 3 := fun _ => 0
  have start (x : Fin 2 → Fin 3) : before [] x 0 = [] := before_zero [] x
  have next (x : Fin 2 → Fin 3) : before [] x 1 = [x 0] := by simp [before]
  have hs : Observed K s := by
    intro i
    fin_cases i
    · exact first
    · change 0 < K (before [] s 1) 0
      rw [next, zero]
      exact one_pos
  have fail : g (List.ofFn s) = false := by decide
  have never (b : Fin 3) (pos : 0 < K [1] b) : b = 1 := eq_of_certain (hK _) one pos
  constructor
  · refine (mustNess_iff hK hs fail {0}).mpr ⟨![1, 2], by decide, fun i mem => ?_⟩
    obtain ⟨out, ok⟩ := retained_stable (Allowed K s) s {0}
    have only (j : Fin 2) (hj : j ∈ retained (Allowed K s) s {0}) : j = 1 := by
      have ne : j ≠ 0 := by simpa using out hj
      omega
    have low := (ok ![1, 0] (fun j hj => by rw [only j hj]; rfl) i mem).1
    rw [only i mem, next] at low
    exact absurd (never 0 low) (by decide)
  · intro can
    have test := can_route (C := {0}) hK hs fail
    rw [Finset.card_singleton] at test
    obtain ⟨x, win, walk⟩ := test.mp can
    have word : x 0 = 1 ∧ x 1 = 2 := by
      simpa [g, List.ofFn_succ] using win
    rcases walk 1 with mem | same | ⟨pos, -⟩
    · exact absurd mem (by decide)
    · exact absurd (word.2.symm.trans same) (by decide)
    · rw [next, word.1, word.2] at pos
      exact absurd (never 2 pos) (by decide)

end WhichStep.Joint
