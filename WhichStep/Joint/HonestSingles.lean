module

public import WhichStep.Joint.Honest
public import WhichStep.Joint.HonestSinglesStatement

/-! # The two marks decide when one step is a cause on its own

For a single variable, passing and being a cause on its own agree. So the results on passing groups
apply to the group with one member. Under full support a possible path can continue freely as soon
as the edited token differs from the record.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability
open Replay Structural

variable {V : Type} {T : ℕ} {K : TokenKernel V} {s : Fin T → V} {g : List V → Bool}
  {u : List V → V}

/-- In the larger model the group of one step consists of the copy of this step. -/
theorem old_group_singleton {ν : Type} (i : Fin T) :
    old (ν := ν) (group {i}) = fun k => k = .inl (some i) := by
  rw [group_singleton]
  exact image_single _ _

/-- One step is a cause on its own exactly if the group of this step passes. -/
theorem singleIn_iff {ν : Type} {W : ν → Type}
    (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)) (i : Fin T)
    (u : List V → V) : SingleIn N i u ↔ PassIn N {i} u := by
  unfold SingleIn PassIn
  rw [old_group_singleton]
  exact Version.single (v := .modified) (by simp)

/-- A path that starts like the record stays on it until the first edited step. -/
theorem route_start {D : Finset (Fin T)} {x : Fin T → V} (walk : Route K s D x) (i : Fin T)
    (out : ∀ j < i, j ∉ D ∨ x j = s j) : ∀ j < i, x j = s j := by
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro lt
    rcases out j lt with free | same
    · have start : before [] x j = before [] s j :=
        before_congr [] x s j fun k hk => ih k hk (hk.trans lt)
      exact ((walk j).resolve_left free).resolve_right fun off => off.2 start
    · exact same

variable [Fintype V] [Inhabited V]

/-- With full support the mark `Can` holds for one step exactly if some successful transcript first
differs from the record at this step. -/
theorem can_single_full (hK : IsRowStochastic K) (hs : Observed K s)
    (fail : g (List.ofFn s) = false) (i : Fin T)
    (full : ∀ h : List V, h.length < T → ∀ a, 0 < K h a) :
    Can K s g {i} T [] 1 ↔
      ∃ x : Fin T → V, (∀ j < i, x j = s j) ∧ x i ≠ s i ∧ g (List.ofFn x) = true := by
  have test := can_route (C := {i}) hK hs fail
  rw [Finset.card_singleton] at test
  rw [test]
  constructor
  · rintro ⟨x, win, walk⟩
    have start := route_start walk i fun j lt => .inl (by simpa using lt.ne)
    refine ⟨x, start, fun same => ?_, win⟩
    have all : x = s := by
      funext j
      induction j using WellFoundedLT.induction with
      | ind j ih =>
        by_cases eq : j = i
        · rw [eq, same]
        · exact ((walk j).resolve_left (by simpa using eq)).resolve_right fun off =>
            off.2 (before_congr [] x s j ih)
    rw [all, fail] at win
    exact Bool.false_ne_true win
  · rintro ⟨x, start, ne, win⟩
    refine ⟨x, win, fun j => ?_⟩
    rcases lt_trichotomy j i with lt | eq | gt
    · exact .inr (.inl (start j lt))
    · exact .inl (by simp [eq])
    · exact .inr (.inr ⟨full _ ((length_before_nil x j).trans_lt j.isLt) _,
        fun eq => ne (eq_of_before_eq x s gt eq)⟩)

/-- The two exact tests for one step under an honest grader. -/
theorem honest_singles : HonestSingles := by
  intro V _ _ _ T K hK s hs g fail i
  obtain ⟨always, upper, N, ref, honest, attained⟩ := honest_passes hK hs fail
  refine ⟨?_, ⟨?_, fun can => ?_⟩, can_single_full hK hs fail i⟩
  · rw [← Finset.card_singleton i, ← always {i}]
    refine forall_congr' fun ν => forall_congr' fun W => forall_congr' fun M => ?_
    rw [show SingleIn M i = PassIn M {i} from funext fun u => propext (singleIn_iff M i u)]
  · rintro ⟨ν, W, M, refM, honestM, possible⟩
    obtain ⟨u, valid, single⟩ := (possible_iff hK s _).mp possible
    have can := upper ν W M refM honestM u valid {i} ((singleIn_iff M i u).mp single)
    rwa [Finset.card_singleton] at can
  · obtain ⟨u, valid⟩ := exists_legal hK hs
    refine ⟨_, _, N, ref, honest, (possible_iff hK s _).mpr ⟨u, valid, ?_⟩⟩
    rw [singleIn_iff, attained u valid, Finset.card_singleton]
    exact can

/-- What the marks say about one step, with and without the promise about the grader. -/
theorem single_verdicts : SingleVerdicts := by
  intro V _ _ _ T K hK s hs g fail i
  refine ⟨fun force v ν W N ref => ?_, fun no ν W N ref honest => ?_, ?_⟩
  · have sure := And.intro (Finset.card_singleton i) force
    rw [← sure_yes hK hs fail {i} v, sure_iff hK] at sure
    rw [sure_iff hK]
    intro u valid
    have cause := (sure u valid ν W N ref).mpr rfl
    rwa [old_group_singleton] at cause
  · rw [sure_iff hK]
    intro u valid single
    have can := honest_upper hK hs fail ref honest valid ((singleIn_iff N i u).mp single)
    rw [Finset.card_singleton] at can
    exact no can
  · obtain ⟨ν, W, N, ref, lists⟩ := list_refinement g fun _ => (Finset.univ : Finset (Fin T))
    refine ⟨ν, W, N, ref, fun v => ?_⟩
    rw [sure_iff hK]
    intro u _
    have all : AllLists N Finset.univ u := (lists u).mpr fun pass => by
      obtain ⟨k, mem, _⟩ := Version.member (v := .modified) pass (by simp [group])
      cases k <;> simp [group] at mem
    exact (all v).2 i (Finset.mem_univ i)

end WhichStep.Joint
