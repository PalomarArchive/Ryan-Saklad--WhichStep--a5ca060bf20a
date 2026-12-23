module

public import WhichStep.Joint.GuardStatement
public import WhichStep.Joint.Paths

/-! # A fixed table determines all edit sets on the tree -/

@[expose] public section

namespace WhichStep.Joint

open Structural Basic.Sequence

variable {V : Type} {T : ℕ} {g : List V → Bool} {s : Fin T → V} {v : Version} {F : Family T}
  {u : List V → V}
variable {n : ℕ} {h : List V} {i : Fin T} {J : Finset (Fin T)}

theorem guard_step (Q : List V → (V → Prop) → Prop) (len : h.length = i.val) :
    guardTree Q s g v F (n + 1) h J ↔
      Q h (fun b => ∀ a, guardTree Q s g v F n (h ++ [a]) (charge s i J a b)) := by
  rw [guardTree]
  refine ⟨?_, fun ok => ⟨i, len, ok⟩⟩
  rintro ⟨j, hj, ok⟩
  have e : j = i := Fin.ext (hj.symm.trans len)
  rwa [e] at ok

open Classical in
private noncomputable def finalEdits (s : Fin T → V) (u : List V → V) (x : Fin T → V)
    (m : ℕ) (J : Finset (Fin T)) :=
  J ∪ Finset.univ.filter (fun i => m ≤ i.val ∧ Edited s u x i)

private theorem advance {x : Fin T → V} (len : h.length = i.val)
    (pref : before [] x i = h) :
    finalEdits s u x h.length J =
      finalEdits s u x (h ++ [x i]).length (charge s i J (x i) (u h)) := by
  classical
  ext j
  by_cases ji : j = i
  · subst j
    by_cases paid : x i = s i ∨ x i = u h
    · simp only [finalEdits, charge, ite_eq_left paid, List.length_append,
        List.length_singleton, len, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        Edited, pref, le_refl, Nat.not_succ_le_self]
      tauto
    · simp only [finalEdits, charge, ite_eq_right paid, List.length_append,
        List.length_singleton, len, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        Finset.mem_insert, Edited, pref, le_refl, Nat.not_succ_le_self]
      tauto
  · have ne : j.val ≠ i.val := fun eq => ji (Fin.ext eq)
    have range : h.length ≤ j.val ↔ (h ++ [x i]).length ≤ j.val := by simp; omega
    have same : j ∈ charge s i J (x i) (u h) ↔ j ∈ J := by
      unfold charge
      split <;> simp [ji]
    simp only [finalEdits, Finset.mem_union, Finset.mem_filter, range, same]

private theorem finish {x : Fin T → V} (len : h.length = T) :
    finalEdits s u x h.length J = J := by
  classical
  ext i
  simp [finalEdits, len, not_le.mpr i.isLt]

private theorem table_iff (n : ℕ) (h : List V) (J : Finset (Fin T)) (len : h.length + n = T) :
    tableGuard u s g v F n h J ↔
      ∀ x : Fin T → V, (List.ofFn x).take h.length = h → g (List.ofFn x) = true →
        Covers v F (finalEdits s u x h.length J) := by
  induction n generalizing h J with
  | zero =>
    rw [Nat.add_zero] at len
    rw [tableGuard, guardTree]
    constructor
    · intro mark x ext win
      have eq : List.ofFn x = h := by
        rw [List.take_of_length_le (by simp [len])] at ext
        exact ext
      rw [finish len]
      exact mark (eq ▸ win)
    · intro all win
      let x : Fin T → V := fun i => h.get (Fin.cast len.symm i)
      have eq : List.ofFn x = h := by
        apply List.ext_getElem
        · simp [len]
        · intros
          simp [x]
      have cert := all x (by rw [eq, List.take_length]) (by rwa [eq])
      rwa [finish len] at cert
  | succ n ih =>
    let i : Fin T := ⟨h.length, by omega⟩
    have li : h.length = i.val := rfl
    have shorter (a : V) : (h ++ [a]).length + n = T := by simp; omega
    rw [tableGuard, guard_step _ li]
    constructor
    · intro mark x ext win
      have pref : before [] x i = h := by simpa [before, i] using ext
      rw [advance li pref]
      refine (ih _ _ (shorter _)).mp (mark _) x ?_ win
      rw [List.length_append, List.length_singleton, li, take_succ, pref]
    · intro all a
      apply (ih _ _ (shorter a)).mpr
      intro x ext win
      rw [List.length_append, List.length_singleton, li, take_succ,
        List.append_singleton_inj] at ext
      obtain ⟨pref, rfl⟩ := ext
      rw [← advance li pref]
      exact all x (by simpa [before, i] using pref) win

theorem table_guard :
    FamilyEdits v s g F u ↔ Eligible v F ∧ tableGuard u s g v F T [] ∅ := by
  classical
  rw [table_iff _ _ _ (Nat.zero_add _)]
  simp only [FamilyEdits, List.length_nil, List.take_zero, forall_const, Covers, finalEdits,
    Finset.empty_union]
  apply and_congr_right
  intro _
  refine forall_congr' fun x => imp_congr_right fun _ => ?_
  apply exists_congr
  intro D
  have iff : D ⊆ Finset.univ.filter (fun i : Fin T => 0 ≤ i.val ∧ Edited s u x i) ↔
      ∀ i ∈ D, Edited s u x i := by simp [Finset.subset_iff]
  rw [iff]

end WhichStep.Joint
