module

public import WhichStep.Joint.Statement
public import WhichStep.Replay.Examples.OppositeBlame

/-! # Worked example, part I. Three fair bits and the same failed trace

The request A, tool certificate B and usable result C all have fair laws at
every prefix. Success means B and C. A second sampler complements every later
bit when the request bit is true. The two samplers agree on every rerun law.
-/

@[expose] public section

namespace WhichStep.Joint.Tool

open MeasureTheory Basic.Sequence Basic.Probability
open Replay

def success : List Bool → Bool
  | [_, b, c] => b && c
  | _ => false

def score (h : List Bool) : ℝ := if success h then 1 else 0

def failed : Fin 3 → Bool := fun _ => false

noncomputable def kernel : TokenKernel Bool := fun _ _ => 1 / 2

/-- Two implementations, named by the flag for complementing the later bits. -/
def sample (flip : Bool) (h : List Bool) (z : Bool) : Bool :=
  if flip && h.headD false then !z else z

noncomputable abbrev coin := (uniformPMF Bool).toMeasure

theorem rows : IsRowStochastic kernel := by
  intro h
  constructor
  · intro b
    norm_num [kernel]
  · norm_num [kernel, Fintype.sum_bool]

theorem observed : Observed kernel failed := by
  intro i
  norm_num [kernel]

private theorem fibre (flip : Bool) (h : List Bool) (a : Bool) :
    {z | sample flip h z = a} = {sample flip h a} := by
  ext z
  simp only [sample, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  split <;> cases a <;> cases z <;> decide

theorem calibrated (flip : Bool) :
    Basic.Sampling.IsCalibratedFamily coin (sample flip) kernel := by
  intro h a
  rw [fibre, measureReal_def, coin, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  norm_num [kernel, one_div]

theorem sampler (flip : Bool) : IsSampler kernel 3 coin (sample flip) := by
  refine ⟨?_, fun h _ => calibrated flip h⟩
  intro h a
  rw [fibre]
  exact measurableSet_singleton _

/-- Conditional on all zeros the fresh tape bits must all have been zero.
Consequently changing the request on the very same tape always produces the
particular path `[true, flip, flip]`. -/
theorem tape (flip : Bool) (w : Fin 3 → Bool) (run : rollout (sample flip) [] 3 w = failed) :
    w = failed ∧ rollout (changed (sample flip) 0 true) [] 3 w = ![true, flip, flip] := by
  rw [rollout_eq_iff] at run
  have zero : w = failed := by
    funext i
    specialize run i
    fin_cases i <;> cases flip <;> exact run
  refine ⟨zero, ?_⟩
  subst w
  rw [rollout_eq_iff]
  intro i
  fin_cases i <;> cases flip <;> rfl

theorem replay (flip : Bool) :
    blame coin (sample flip) score failed 0 true = if flip then 1 else 0 := by
  have pos : tapeLaw coin 3 {w | rollout (sample flip) [] 3 w = failed} ≠ 0 := by
    intro zero
    have law := rollout_law coin (sample flip) kernel (calibrated flip) [] 3 failed
    rw [measureReal_def, zero, ENNReal.toReal_zero, traceMass_prod] at law
    exact (Finset.prod_pos fun i _ => observed i).ne law
  refine Examples.blame_eq_of_ae (sampler flip).fibres pos ?_
  filter_upwards with w run
  rw [show (0 : Fin 3).val = 0 by rfl, (tape flip w run).2]
  cases flip <;> rfl

/-- Both fresh reruns must draw two positive answers, at cost one half each. -/
theorem rerun : rerunBlame kernel score failed 0 true = 1 / 4 := by
  change value kernel score 2 [true] = _
  simp only [value_one_step, value_at_end, Fintype.sum_bool]
  norm_num [kernel, score, success]

/-- All compatible answers to the rerun question coincide. The same realized
trace and edit give opposite attribution under the two compatible samplers. -/
theorem tool_replays :
    IsSampler kernel 3 coin (sample false) ∧ IsSampler kernel 3 coin (sample true) ∧
    Observed kernel failed ∧ success (List.ofFn failed) = false ∧
    rerunBlame kernel score failed 0 true = 1 / 4 ∧
    blame coin (sample false) score failed 0 true = 0 ∧
    blame coin (sample true) score failed 0 true = 1 :=
  ⟨sampler false, sampler true, observed, rfl, rerun, replay false, replay true⟩

end WhichStep.Joint.Tool
