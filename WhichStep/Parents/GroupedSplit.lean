module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.Distributions.Geometric
public import WhichStep.Parents.ParentBisection

/-! # A bisection step for repeated, possibly erroneous reads

On a stack of pairs of settings, the depth of the current pair controls its capacity.
Even an erroneous report leaves both possible children within the next capacity and
agreeing on all certified coordinates. With truthful readings a true disagreement
persists. Once the capacity is one, the pair can be copied for further checks.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset

variable {I Y : Type*} [Fintype I] [DecidableEq I]

/-- Move from the first setting towards the second on the first block of differences. -/
noncomputable def probeMid (b d : ℕ) (z : (I → Bool) × (I → Bool)) : I → Bool :=
  (leftBlock (univ.filter fun i => z.1 i ≠ z.2 i) (b - (d + 1))).piecewise z.2 z.1

/-- Keep the half selected by the comparison, copying the pair once the capacity is one. -/
noncomputable def probeHalf (b d : ℕ) (z : (I → Bool) × (I → Bool)) (right : Bool) :
    (I → Bool) × (I → Bool) :=
  if b ≤ d then z else
    if right then (probeMid b d z, z.2) else (z.1, probeMid b d z)

variable {b d : ℕ} {R : Finset I} {z : (I → Bool) × (I → Bool)}

/-- A mistaken comparison can lose the disagreement but cannot increase the size of
the retained half or introduce a difference at a certified coordinate. -/
theorem probeHalf_ok [DecidableEq Y] (f : (I → Bool) → Y)
    (near : hammingDist z.1 z.2 ≤ 2 ^ (b - d)) (agr : ∀ i ∈ R, z.1 i = z.2 i)
    (right : Bool) :
    let w := probeHalf b d z right
    hammingDist w.1 w.2 ≤ 2 ^ (b - (d + 1)) ∧ (∀ i ∈ R, w.1 i = w.2 i) ∧
      (b ≤ d → w = z) ∧
      (f z.1 ≠ f z.2 → right = decide (f (probeMid b d z) = f z.1) → f w.1 ≠ f w.2) := by
  by_cases done : b ≤ d
  · rw [show b - d = b - (d + 1) by omega] at near
    simp only [probeHalf, ite_eq_left done]
    exact ⟨near, agr, fun _ => trivial, fun ne _ => ne⟩
  let M := univ.filter fun i => z.1 i ≠ z.2 i
  let n := b - (d + 1)
  let L := leftBlock M n
  have spec : L ⊆ M ∧ #L = min (2 ^ n) #M :=
    (exists_subset_card_eq (s := M) (min_le_right (2 ^ n) #M)).choose_spec
  have size : #M ≤ 2 ^ n * 2 := by
    rw [← pow_succ, show n + 1 = b - d by omega]
    exact near
  have same (i) (hi : i ∈ R) : probeMid b d z i = z.1 i := by
    change L.piecewise z.2 z.1 i = _
    by_cases h : i ∈ L
    · exact (piecewise_eq_of_mem _ _ _ h).trans (agr i hi).symm
    · exact piecewise_eq_of_notMem _ _ _ h
  cases right
  · simp only [probeHalf, ite_eq_right done, Bool.false_eq_true, ↓reduceIte]
    refine ⟨le_trans (card_le_card (t := L) ?_) (spec.2.trans_le (min_le_left _ _)),
      fun i hi => (same i hi).symm, fun h => (done h).elim, ?_⟩
    · intro i hi
      have ne := (mem_filter.mp hi).2
      by_contra h
      exact ne (piecewise_eq_of_notMem L z.2 z.1 h).symm
    · intro _ eq h
      simp [h] at eq
  · simp only [probeHalf, ite_eq_right done, ↓reduceIte]
    have small : #(M \ L) ≤ 2 ^ n := by
      rw [card_sdiff_of_subset spec.1, spec.2]
      omega
    refine ⟨le_trans (card_le_card (t := M \ L) ?_) small,
      fun i hi => (same i hi).trans (agr i hi), fun h => (done h).elim, ?_⟩
    · intro i hi
      have ne := (mem_filter.mp hi).2
      have out : i ∉ L := fun h => ne (piecewise_eq_of_mem L z.2 z.1 h)
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, out⟩
      exact fun h => ne ((piecewise_eq_of_notMem L z.2 z.1 out).trans h)
    · intro ne eq
      have h := of_decide_eq_true eq.symm
      exact fun e => ne (h.symm.trans e)

/-- Unequal answers at distance at most one certify a new pivotal input. -/
theorem probeFound (f : (I → Bool) → Y) (near : hammingDist z.1 z.2 ≤ 1)
    (agr : ∀ i ∈ R, z.1 i = z.2 i) (diff : f z.1 ≠ f z.2) :
    ∃ i, i ∉ R ∧ Pivotal f i ∧
      R ∪ (univ.filter fun i => z.1 i ≠ z.2 i) = insert i R := by
  have pos : 0 < hammingDist z.1 z.2 :=
    hammingDist_pos.mpr fun h => diff (congrArg f h)
  have one : #(univ.filter fun i => z.1 i ≠ z.2 i) = 1 := le_antisymm near pos
  obtain ⟨i, eq⟩ := card_eq_one.mp one
  have only (j : I) : z.1 j ≠ z.2 j ↔ j = i := by
    simpa using (show j ∈ univ.filter (fun k => z.1 k ≠ z.2 k) ↔ j ∈ ({i} : Finset I)
      from by rw [eq])
  refine ⟨i, fun hi => (only i).mpr rfl (agr i hi), ?_, by rw [eq, union_comm]; simp⟩
  intro dep
  exact diff (dep fun j hj => Classical.byContradiction fun ne => hj ((only j).mp ne))

end WhichStep.Parents
