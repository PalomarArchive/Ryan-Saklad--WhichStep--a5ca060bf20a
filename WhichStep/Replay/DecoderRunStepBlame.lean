module

public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Basic.Real.Sign
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import WhichStep.Replay.BlameCorollaries
public import WhichStep.Replay.WhichPairing

/-! # When reruns settle the blame of a step, and stable samplers

* `settled_iff_of_pos`: let every token have a positive probability after every history, and let no
  later token of the run have probability one. Then the case is settled (`Settled`) exactly when all
  ways to finish the run after the change have the same outcome.
* `blame_eq_of_stable`: all exact samplers on at least three tokens that are stable for all laws give
  the same blames, because every stable sampler has the joint law of Gumbel-max. So once the sampler
  is known to be stable for all laws, the kernel determines the blame.

Everything is exact real arithmetic.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Probability (IsRowStochastic)
open Basic.Sequence

universe u v

/-! ### Kernels that give every token a positive probability -/

section Positive

variable {V : Type u} [Fintype V] {K : TokenKernel V}

/-- If all continuations of `h` by `n` tokens have the outcome `c`, then so does their mean. -/
theorem value_eq_of_forall_eq (hK : IsRowStochastic K) {g : List V → ℝ} {n : ℕ} {h : List V}
    {c : ℝ} (same : ∀ l : List V, l.length = n → g (h ++ l) = c) : value K g n h = c := by
  simp only [value, Basic.Decision.expectation, same _ List.length_ofFn, ← Finset.sum_mul,
    traceMass_sum hK.sum_eq_one, one_mul]

/-- **The settled case for positive kernels.** Suppose that every token has positive probability
after every history and that the run took no token of probability one at the `n` steps after `h`.
Then the case is settled exactly when all ways to add `n` tokens to `h` have the same outcome. -/
theorem settled_iff_of_pos (hK : IsRowStochastic K) (pos : ∀ h b, 0 < K h b) {α : ℕ → ℝ}
    (g : List V → ℝ) (n : ℕ) (h : List V) (part : ∀ k < n, α (h.length + k) ≠ 1) :
    Settled K α g n h ↔
      ∀ l l' : List V, l.length = n → l'.length = n → g (h ++ l) = g (h ++ l') := by
  constructor
  · intro settled
    suffices mean : ∀ l : List V, l.length = n → g (h ++ l) = value K g n h from
      fun l l' hl hl' => (mean l hl).trans (mean l' hl').symm
    induction n generalizing h with
    | zero =>
      intro l hl
      rw [List.length_eq_zero_iff.mp hl, List.append_nil, value_at_end]
    | succ n ih =>
      intro l hl
      obtain ⟨b, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
      have here : ∀ b', value K g n (h ++ [b']) = value K g n (h ++ [b]) := fun b' => by
        have := (settled 0 Fin.elim0 n.succ_pos (by simp)).resolve_left (part 0 n.succ_pos)
        simpa using this b' b (by simpa using pos h b') (by simpa using pos h b)
      have later : Settled K α g n (h ++ [b]) := fun k y hk hy => by
        have := settled (k + 1) (Fin.cons b y) (Nat.succ_lt_succ hk) (mul_pos (pos h b) hy)
        simpa [List.ofFn_cons, Nat.add_assoc, Nat.add_comm 1 k] using this
      have := ih (h ++ [b]) (fun k hk => by
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using part (k + 1) (Nat.succ_lt_succ hk)) later l
          (by simpa using hl)
      rw [value_one_step, Finset.sum_congr rfl fun b' _ => by rw [here b'], ← Finset.sum_mul,
        hK.sum_eq_one, one_mul, ← this, List.append_assoc, List.singleton_append]
  · refine fun same k y hk _ => .inr fun b b' _ _ => ?_
    have mean (b : V) : value K g (n - (k + 1)) (h ++ List.ofFn y ++ [b]) =
        g (h ++ (List.ofFn y ++ [b] ++ List.replicate (n - (k + 1)) b')) :=
      value_eq_of_forall_eq hK fun l hl => by
        rw [List.append_assoc, List.append_assoc, List.append_assoc]
        exact same _ _ (by simp [hl]; omega) (by simp; omega)
    rw [mean b, mean b']
    exact same _ _ (by simp; omega) (by simp; omega)

/-- **Reruns leave the blame open.** Suppose that every token has positive probability after every
history, and that two ways to finish the run after the change have different outcomes. Then the
expected outcome of plain reruns lies strictly inside the interval of possible blames. -/
theorem rerunBlame_strictly_between_of_pos [Nontrivial V] (hK : IsRowStochastic K)
    (pos : ∀ h b, 0 < K h b) (g : List V → ℝ) {T : ℕ} (s : Fin T → V) (t : Fin T) (a : V)
    {l l' : List V} (hl : l.length = T - (t + 1)) (hl' : l'.length = T - (t + 1))
    (ne : g (before [] s t ++ [a] ++ l) ≠ g (before [] s t ++ [a] ++ l')) :
    worstBlame K g s t a < rerunBlame K g s t a ∧ rerunBlame K g s t a < bestBlame K g s t a := by
  have length : (before [] s t ++ [a]).length = t + 1 := by simp [before, t.2.le]
  refine (blameCases hK (taken_pos fun r => pos _ _) (taken_le_one hK s) g _ _).2 fun settled =>
    ne ((settled_iff_of_pos hK pos g _ _ fun k hk => ?_).mp settled l l' hl hl')
  have later : t + 1 + k < T := by omega
  rw [length, taken, dite_eq_left later]
  obtain ⟨b, hb⟩ := exists_ne (s ⟨t + 1 + k, later⟩)
  have two := Finset.add_le_sum (fun b _ => (pos (before [] s ⟨t + 1 + k, later⟩) b).le)
    (Finset.mem_univ (s ⟨t + 1 + k, later⟩)) (Finset.mem_univ b) hb.symm
  rw [hK.sum_eq_one] at two
  linarith [pos (before [] s ⟨t + 1 + k, later⟩) b]

end Positive

/-! ### Stable samplers -/

section Stable

open Basic.Probability (IsProbVec)
open Basic.Sampling (sharedNoiseTable)
open Basic.BanInvariance (Exact Stable)

variable {n : ℕ} {K : TokenKernel (Fin (n + 3))} {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω]
  [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure μ'] {S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)}
  {S' : (Fin (n + 3) → ℝ) → Ω' → Fin (n + 3)}

omit [IsProbabilityMeasure μ] in
/-- An exact sampler of next-token laws, applied to the laws of a kernel, is a sampler for the
kernel. -/
theorem isSampler_of_exact (hK : IsRowStochastic K) (meas : ∀ p, Measurable (S p))
    (exact : Exact μ S) (T : ℕ) : IsSampler K T μ fun h => S (K h) where
  fibres h b := meas (K h) (measurableSet_singleton b)
  law h _ := exact _ (hK h)

/-- Two stable exact samplers pair their answers to any two laws in the same way. -/
theorem sharedNoiseTable_eq_of_stable (meas : ∀ p, Measurable (S p))
    (meas' : ∀ p, Measurable (S' p)) (exact : Exact μ S) (exact' : Exact μ' S')
    (stable : Stable μ S) (stable' : Stable μ' S') {p q : Fin (n + 3) → ℝ} (hp : IsProbVec p)
    (hq : IsProbVec q) (i j : Fin (n + 3)) :
    sharedNoiseTable μ (S p) (S q) i j = sharedNoiseTable μ' (S' p) (S' q) i j := by
  have laws : ∀ k : Fin 2, IsProbVec (![p, q] k) := Fin.forall_fin_two.mpr ⟨hp, hq⟩
  have joint := ((whichPairing meas exact).1.2.mp stable 2 ![p, q] laws ![i, j]).trans
    ((whichPairing meas' exact').1.2.mp stable' 2 ![p, q] laws ![i, j]).symm
  simpa [sharedNoiseTable, Measure.real, Fin.forall_fin_two] using congrArg ENNReal.toReal joint

/-- **For a stable sampler the kernel determines the blame.** Two exact samplers on at least three
tokens that are stable for all laws give every step of a run of positive probability the same
blame. -/
theorem blame_eq_of_stable (hK : IsRowStochastic K) (meas : ∀ p, Measurable (S p))
    (meas' : ∀ p, Measurable (S' p)) (exact : Exact μ S) (exact' : Exact μ' S')
    (stable : Stable μ S) (stable' : Stable μ' S') (g : List (Fin (n + 3)) → ℝ) {T : ℕ}
    {s : Fin T → Fin (n + 3)} (pos : ∀ r, 0 < K (before [] s r) (s r)) (t : Fin T)
    (a : Fin (n + 3)) :
    blame μ (fun h => S (K h)) g s t a = blame μ' (fun h => S' (K h)) g s t a := by
  have sampler := isSampler_of_exact hK meas exact T
  have sampler' := isSampler_of_exact hK meas' exact' T
  rw [blame_eq_value sampler pos, blame_eq_value sampler' pos]
  refine value_congr g _ _ fun h' _ short => funext fun b => ?_
  have len : h'.length < T := by
    have : (before [] s t ++ [a]).length = t + 1 := by simp [before, t.2.le]
    omega
  rw [posteriorKernel_eq_div sampler s _ len, posteriorKernel_eq_div sampler' s _ len,
    sharedNoiseTable_eq_of_stable meas meas' exact exact' stable stable' (hK _) (hK _)]

end Stable

end WhichStep.Replay
