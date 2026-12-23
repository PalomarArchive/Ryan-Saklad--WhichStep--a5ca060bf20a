module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Tactic

/-! # Accounting for an adversarial walk down a bisection tree

A single list stores the stack of pairs followed by the unused starting pairs. An
entry carries the depth of its pair. All starting pairs have depth zero. A pair is
bad if its true answers agree. On a truthful operation we remove one bad pair or
push one good pair. On an erroneous operation either move is possible.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset

namespace Backtrack

abbrev Pair (I : Type*) := (I → Bool) × (I → Bool)
abbrev Frame (I : Type*) := ℕ × Pair I

variable {I Y : Type*} [DecidableEq Y] (f : (I → Bool) → Y)

/-- Number of entries whose endpoints have the same true answer. -/
def bad (st : List (Frame I)) : ℕ :=
  st.countP fun x => decide (f x.2.1 = f x.2.2)

theorem bad_cons (d : ℕ) (z : Pair I) (st : List (Frame I)) :
    bad f ((d, z) :: st) = bad f st + if f z.1 = f z.2 then 1 else 0 := by
  simp [bad, List.countP_cons]

/-- At most `e` pairs can be bad, charging the unused errors against this bound too.
There are more good pairs than remaining errors. Finally, the list length grows
by at least one each operation after subtracting twice the number of bad pairs
and twice the remaining error budget. -/
structure Credit (b e n k : ℕ) (st : List (Frame I)) : Prop where
  few : bad f st + k ≤ e
  good : bad f st + k < st.length
  steps : b + 2 * e + 2 + 2 * (bad f st + k) ≤ st.length + n

variable {f} {b e n k k' d : ℕ} {z w : Pair I} {st : List (Frame I)}

theorem Credit.push (h : Credit f b e (n + 1) k st) (le : k' ≤ k)
    (ok : k' = k → f w.1 ≠ f w.2) :
    Credit f b e n k' ((d, w) :: st) := by
  have step : bad f ((d, w) :: st) + k' ≤ bad f st + k := by
    rw [bad_cons]
    split
    · next eq =>
      have ne : k' ≠ k := fun h => ok h eq
      omega
    · omega
  obtain ⟨few, good, steps⟩ := h
  refine ⟨step.trans few, ?_, ?_⟩ <;> simp only [List.length_cons] <;> omega

theorem Credit.pop (h : Credit f b e (n + 1) k ((d, z) :: st)) (le : k' ≤ k)
    (ok : k' = k → f z.1 = f z.2) :
    Credit f b e n k' st := by
  have step : bad f st + k' + 1 ≤ bad f ((d, z) :: st) + k := by
    rw [bad_cons]
    split
    · omega
    · next ne =>
      have diff : k' ≠ k := fun h => ne (ok h)
      omega
  obtain ⟨few, good, steps⟩ := h
  simp only [List.length_cons] at good steps
  constructor <;> omega

variable [Fintype I] (f) (R : Finset I)

/-- At depth `d` the pair can differ on at most `2^(b-d)` inputs, all outside `R`.
Once `d ≥ b` each push repeats the same pair. If that pair is bad, all copies
beneath it are bad as well. The length bound allows at most `e` pending roots. -/
def Ready (b e : ℕ) : List (Frame I) → Prop
  | [] => True
  | (d, z) :: st =>
    st.length ≤ d + e ∧ (f z.1 = f z.2 → d ≤ b + bad f st) ∧
    hammingDist z.1 z.2 ≤ 2 ^ (b - d) ∧ (∀ i ∈ R, z.1 i = z.2 i) ∧ Ready b e st

variable {f R}

theorem Ready.push (h : Ready f R b e ((d, z) :: st))
    (near : hammingDist w.1 w.2 ≤ 2 ^ (b - (d + 1)))
    (agr : ∀ i ∈ R, w.1 i = w.2 i) (same : b ≤ d → w = z) :
    Ready f R b e ((d + 1, w) :: (d, z) :: st) := by
  rw [Ready]
  refine ⟨?_, ?_, near, agr, h⟩
  · rw [Ready] at h
    simp only [List.length_cons]
    omega
  · intro eq
    by_cases deep : b ≤ d
    · rw [same deep] at eq
      rw [bad_cons, ite_eq_left eq]
      rw [Ready] at h
      have := h.2.1 eq
      omega
    · omega

theorem Ready.initial (cap : Fintype.card I ≤ 2 ^ b) (roots : List (Pair I))
    (len : roots.length ≤ e + 1)
    (agr : ∀ z ∈ roots, ∀ i ∈ R, z.1 i = z.2 i) :
    Ready f R b e (roots.map fun z => (0, z)) := by
  induction roots with
  | nil => trivial
  | cons z zs ih =>
    rw [List.map_cons, Ready]
    rw [List.length_cons] at len
    refine ⟨by simp; omega, fun _ => Nat.zero_le _, ?_, agr z (by simp),
      ih (by omega) fun y hy => agr y (by simp [hy])⟩
    exact (card_le_univ _).trans cap

omit [Fintype I] in
theorem initial_credit (b : ℕ) (roots : List (Pair I)) (len : roots.length = e + 1)
    (paid : roots.countP (fun z => decide (f z.1 = f z.2)) + k ≤ e) :
    Credit f b e (b + 3 * e + 1) k (roots.map fun z => (0, z)) := by
  constructor <;> simp only [bad, List.countP_map, Function.comp_def,
    List.length_map, len] <;> omega

end Backtrack

end WhichStep.Parents
