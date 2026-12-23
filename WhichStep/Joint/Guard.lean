module

public import WhichStep.Joint.Branches
public import WhichStep.Joint.Family
public import WhichStep.Joint.GuardPath

/-! # Backward tests for the full family -/

@[expose] public section

namespace WhichStep.Joint

open Structural Basic.Sequence

variable {V : Type} {T : ℕ} {g : List V → Bool} {K : TokenKernel V}
    {s : Fin T → V} {v : Version} {F : Family T} {u : List V → V}
variable [Inhabited V] {n : ℕ} {h : List V} {J : Finset (Fin T)}

/-- A single choice of each row must work for every terminal transcript.
The subtrees under different tokens can be filled independently. -/
theorem family_possible (home : Legal K s u) (len : h.length + n = T) :
    someGuard K s g v F n h J ↔ ∃ w, Legal K s w ∧ tableGuard w s g v F n h J := by
  classical
  induction n generalizing h J with
  | zero =>
    simp only [someGuard, tableGuard, guardTree]
    exact ⟨fun p => ⟨u, home, p⟩, fun ⟨_, _, p⟩ => p⟩
  | succ n ih =>
    have lt : h.length < T := by omega
    let i : Fin T := ⟨h.length, lt⟩
    have li : h.length = i.val := rfl
    have shorter (a : V) : (h ++ [a]).length + n = T := by simp; omega
    rw [someGuard, guard_step _ li]
    constructor
    · rintro ⟨b, ok, children⟩
      choose tables legal marks using fun a => (ih (shorter a)).mp (children a)
      obtain ⟨w, valid, first, rest⟩ := join_rows lt home ok tables legal
      refine ⟨w, valid, ?_⟩
      rw [tableGuard, guard_step _ li]
      intro a
      rw [first]
      exact (guard_agree (rest a)).mpr (marks a)
    · rintro ⟨w, valid, mark⟩
      rw [tableGuard, guard_step _ li] at mark
      exact ⟨w h, valid.1 h lt, fun a => (ih (shorter a)).mpr ⟨w, valid, mark a⟩⟩

theorem family_universal (home : Legal K s u) (len : h.length + n = T) :
    allGuard K s g v F n h J ↔ ∀ w, Legal K s w → tableGuard w s g v F n h J := by
  classical
  induction n generalizing h J with
  | zero =>
    simp only [allGuard, tableGuard, guardTree]
    exact ⟨fun p _ _ => p, fun p => p u home⟩
  | succ n ih =>
    have lt : h.length < T := by omega
    let i : Fin T := ⟨h.length, lt⟩
    have li : h.length = i.val := rfl
    have shorter (a : V) : (h ++ [a]).length + n = T := by simp; omega
    rw [allGuard, guard_step _ li]
    constructor
    · intro all w valid
      rw [tableGuard, guard_step _ li]
      intro a
      exact (ih (shorter a)).mp (all (w h) (valid.1 h lt) a) w valid
    · intro all b ok a
      apply (ih (shorter a)).mpr
      intro w valid
      obtain ⟨t, legal, first, rest⟩ := join_rows lt home ok (fun _ => w) (fun _ => valid)
      have cert := all t legal
      rw [tableGuard, guard_step _ li] at cert
      have mark := cert a
      rw [first] at mark
      exact (guard_agree (rest a)).mp mark

theorem family_backward : FamilyBackward := by
  intro V _ _ _ T K hK s hs g fail v F good
  obtain ⟨home, legal⟩ := exists_legal hK hs
  obtain ⟨pos, sure⟩ := family_tests hK hs fail v F good
  rw [pos, sure, family_possible legal (Nat.zero_add _), family_universal legal (Nat.zero_add _)]
  simp only [table_guard]
  exact ⟨⟨fun ⟨w, valid, e, p⟩ => ⟨e, w, valid, p⟩, fun ⟨e, w, valid, p⟩ => ⟨w, valid, e, p⟩⟩,
    ⟨fun all => ⟨(all home legal).1, fun w h => (all w h).2⟩,
      fun ⟨e, all⟩ w h => ⟨e, all w h⟩⟩⟩

end WhichStep.Joint
