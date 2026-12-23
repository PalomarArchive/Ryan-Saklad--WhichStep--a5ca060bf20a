module

public import WhichStep.Replay.FairSplit
public import WhichStep.Replay.OneRunRemarksStatement
public import WhichStep.Replay.Revival

/-! # Rules that pick the new token

A rule reads the run up to a step and picks the token that the replay has at this step. The noises
after this step are independent of everything that the rule reads. So on average over all runs the
replays do as well as plain reruns from the same histories (`gainOfARule`). The mean gain of the
rule is the same for every sampler with the same kernel.

`integral_two_blocks` is the general tool. It is about a run that stops after some steps and goes on
from a history that can depend on what was drawn.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Decision (integrable_comp_of_measurableFibres integral_comp_eq_sum_fibres)
open Basic.Sampling (MeasurableFibres)
open Basic.Sequence (TokenKernel before measurableFibres_rollout rollout rollout_append
  rollout_eq_iff tapeLaw tapeLaw_pi traceMass traceMass_prod)

universe u v

variable {V : Type u} [Fintype V] {U : Type v} [MeasurableSpace U] {K : TokenKernel V} {T : ℕ}
  {μ : Measure U} [IsProbabilityMeasure μ] {f : List V → U → V}

/-- **Two blocks of a run.** A sampler draws `k` tokens after the history `h`. Then it goes on for
`m` steps from a history that can depend on these tokens. The mean of a function of both blocks is
its sum over all values of the blocks, weighted with the laws of the kernel. -/
theorem integral_two_blocks (hf : IsSampler K T μ f) {h : List V} {k m : ℕ}
    (fits : h.length + k ≤ T) {next : (Fin k → V) → List V}
    (fits' : ∀ w, (next w).length + m ≤ T) (F : (Fin k → V) → (Fin m → V) → ℝ) :
    ∫ u, F (rollout f h k fun i => u (Fin.castAdd m i))
        (rollout f (next (rollout f h k fun i => u (Fin.castAdd m i))) m
          fun i => u (Fin.natAdd k i)) ∂tapeLaw μ (k + m) =
      ∑ w, traceMass K h k w * ∑ y, traceMass K (next w) m y * F w y := by
  let X (u : Fin (k + m) → U) : (Fin k → V) × (Fin m → V) :=
    (rollout f h k fun i => u (Fin.castAdd m i),
      rollout f (next (rollout f h k fun i => u (Fin.castAdd m i))) m fun i => u (Fin.natAdd k i))
  let box (w : Fin k → V) (y : Fin m → V) : Fin (k + m) → Set U :=
    Fin.append (fun r => {z | f (before h w r) z = w r})
      fun r => {z | f (before (next w) y r) z = y r}
  have fibre (w : Fin k → V) (y : Fin m → V) : {u | X u = (w, y)} = univ.pi (box w y) := by
    ext u
    simp only [X, Prod.mk.injEq, mem_ofPred_eq, mem_univ_pi, Fin.forall_fin_add, box,
      Fin.append_left, Fin.append_right, ← rollout_eq_iff]
    refine and_congr_right fun first => ?_
    rw [first]
  have short (h : List V) {n : ℕ} (x : Fin n → V) (r : Fin n) (hn : h.length + n ≤ T) :
      (before h x r).length < T := by
    simp only [before, List.length_append, List.length_take, List.length_ofFn]
    omega
  have law (w : Fin k → V) (y : Fin m → V) : (tapeLaw μ (k + m)).real {u | X u = (w, y)} =
      traceMass K h k w * traceMass K (next w) m y := by
    rw [fibre, measureReal_def, tapeLaw_pi, ENNReal.toReal_prod, Fin.prod_univ_add,
      traceMass_prod, traceMass_prod]
    simp only [box, Fin.append_left, Fin.append_right]
    exact congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun r _ => hf.law _ (short h w r fits) _)
      (Finset.prod_congr rfl fun r _ => hf.law _ (short (next w) y r (fits' w)) _)
  have meas : MeasurableFibres X := by
    rintro ⟨w, y⟩
    rw [fibre]
    refine MeasurableSet.univ_pi fun r => ?_
    cases r using Fin.addCases with
    | left r => simpa only [box, Fin.append_left] using hf.fibres _ _
    | right r => simpa only [box, Fin.append_right] using hf.fibres _ _
  refine (integral_comp_eq_sum_fibres meas fun p => F p.1 p.2).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [law, mul_assoc]

/-- **The mean outcome under a rule.** A rule reads the run up to step `t` and picks the token that
the replay has at this step. The mean outcome of the replay is the expected outcome of plain reruns
from the history that the rule makes, averaged over the runs up to step `t`. -/
theorem integral_replay_of_rule (hf : IsSampler K T μ f) (g : List V → ℝ) (t : Fin T)
    (rule : List V → V) :
    ∫ u, g (List.ofFn (rollout
        (changed f t (rule ((List.ofFn (rollout f [] T u)).take (t + 1)))) [] T u)) ∂tapeLaw μ T =
      ∑ w : Fin (t + 1) → V, traceMass K [] (t + 1) w *
        value K g (T - (t + 1)) ((List.ofFn w).take t ++ [rule (List.ofFn w)]) := by
  obtain ⟨t, ht⟩ := t
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt ht)
  let next (w : Fin (t + 1) → V) : List V := (List.ofFn w).take t ++ [rule (List.ofFn w)]
  have len (w : Fin (t + 1) → V) : (next w).length = t + 1 := by simp [next]
  have key := integral_two_blocks hf (h := []) (k := t + 1) (m := m) (by simp) (next := next)
    (fun w => by rw [len]) fun w y => g (next w ++ List.ofFn y)
  refine Eq.trans (integral_congr_ae (.of_forall fun u => ?_)) (key.trans ?_)
  · let first := rollout f [] (t + 1) fun i => u (Fin.castAdd m i)
    have cut : List.ofFn (rollout f [] (t + 1 + m) u) = List.ofFn first ++
        List.ofFn (rollout f (List.ofFn first) m fun i => u (Fin.natAdd (t + 1) i)) := by
      have both := congrArg List.ofFn (rollout_append f [] (fun i => u (Fin.castAdd m i))
        fun i => u (Fin.natAdd (t + 1) i))
      rwa [Fin.append_castAdd_natAdd, List.ofFn_fin_append, List.nil_append] at both
    have read : (List.ofFn (rollout f [] (t + 1 + m) u)).take (t + 1) = List.ofFn first := by
      rw [cut, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    have past : before [] (rollout f [] (t + 1 + m) u) ⟨t, ht⟩ = (List.ofFn first).take t := by
      rw [before, List.nil_append, cut, List.take_append_of_le_length (by simp)]
    have later (h : List V) {n : ℕ} (e : n = m) (hn : ∀ i : Fin n, t + 1 + i < t + 1 + m) :
        List.ofFn (rollout f h n fun i => u ⟨t + 1 + i, hn i⟩) =
          List.ofFn (rollout f h m fun i => u (Fin.natAdd (t + 1) i)) := by
      subst e
      rfl
    dsimp only
    rw [read, ofFn_rollout_changed rfl ⟨t, ht⟩, past]
    exact congrArg (fun l => g (next first ++ l)) (later _ (Nat.add_sub_cancel_left _ _) _)
  · refine Finset.sum_congr rfl fun w _ => ?_
    have same : value K g (t.succ + m - (t + 1)) (next w) = value K g m (next w) :=
      congrArg (fun n => value K g n (next w)) (by omega)
    exact congrArg (traceMass K [] (t + 1) w * ·) same.symm

/-- **The mean gain of a rule.** A rule reads the run up to step `t` and picks the token that the
replay has at this step. The mean of the outcome of the replay minus the outcome of the run is a
difference of two expected outcomes that the kernel determines. So it is the same for every
sampler. -/
theorem gainOfARule : GainOfARule.{u, v} := by
  intro V _ K T U _ μ _ f hf g t rule
  have run := integral_rollout_eq_value hf g (n := T) (h := []) (by simp)
  simp only [List.nil_append] at run
  rw [← run, ← integral_replay_of_rule hf g t rule]
  refine integral_sub ?_ ?_
  · have fibres : MeasurableFibres fun u : Fin T → U => rollout
        (changed f t (rule ((List.ofFn (rollout f [] T u)).take (t + 1)))) [] T u := by
      intro x
      have eq : {u : Fin T → U | rollout
          (changed f t (rule ((List.ofFn (rollout f [] T u)).take (t + 1)))) [] T u = x} =
          ⋃ y : Fin T → V, {u | rollout f [] T u = y} ∩
            {u | rollout (changed f t (rule ((List.ofFn y).take (t + 1)))) [] T u = x} := by
        ext u
        simp
      rw [eq]
      exact MeasurableSet.iUnion fun y => (measurableFibres_rollout f hf.fibres [] T y).inter
        (measurableFibres_rollout _ (measurableFibres_changed hf.fibres t _) [] T x)
    exact integrable_comp_of_measurableFibres fibres fun x => g (List.ofFn x)
  · exact integrable_comp_of_measurableFibres (measurableFibres_rollout f hf.fibres [] T)
      fun x => g (List.ofFn x)

end WhichStep.Replay
