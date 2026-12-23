module

public import WhichStep.Joint.Structure
public import WhichStep.Replay.FairSplit

/-! # What survives if one asks about a fixed edit?

A refinement agrees at each tape on the result of changing only the named
step. Its conditional average is the same blame. Starting with fresh noise
instead gives the kernel statistic for every compatible sampler.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence
open Replay Structural

variable {V Ω ν : Type} {T : ℕ} {W : ν → Type}
  {K : TokenKernel V} {g : List V → Bool}
  {N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)}

/-- Force only the named step. -/
def edit (t : Fin T) (a : V) : Act (Value V (T := T))
  | none => none
  | some i => if i = t then some a else none

/-- The old intervention with all additional fields left free. -/
def extend (d : Act (Value V (T := T))) : Act (Sum.elim (Value V (T := T)) W)
  | .inl i => d i
  | .inr _ => none

theorem lifts (d : Act (Value V (T := T))) :
    Lifts (W := Sum.elim (Value V) W) (Sum.inl (α := Option (Fin T))) d (extend d) := by
  refine ⟨fun _ => rfl, ?_⟩
  rintro (j | _) h
  · exact (h j rfl).elim
  · rfl

/-- Structural equations agree with the replay on every tape. -/
theorem solve_edit [Inhabited V] (g : List V → Bool) (f : List V → Ω → V) (t : Fin T) (a : V) (w : Fin T → Ω) :
    (model T g).solve (response f w) (edit t a) =
      assign g (rollout (Replay.changed f t a) [] T w) := by
  apply solution _ _ _ rfl
  intro i
  have e := ((rollout_eq_iff (Replay.changed f t a) [] T w _).mp rfl i).symm
  rw [Replay.changed, length_before_nil] at e
  rw [response_at]
  rw [edit]
  by_cases eq : i = t
  · erw [ite_eq_left eq]
    exact e.trans (ite_eq_left (congrArg Fin.val eq))
  · erw [ite_eq_right eq]
    exact e.trans (ite_eq_right (mt Fin.ext eq))

/-- The same pointwise statement holds with any number of intervenable
intermediates, provided the edit leaves them free. -/
theorem same_edit [Inhabited V] (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g))
    (f : List V → Ω → V) (t : Fin T) (a : V) (w : Fin T → Ω) :
    N.solve (response f w) (extend (edit t a)) (.inl none) =
      g (List.ofFn (rollout (Replay.changed f t a) [] T w)) := by
  exact (ref _ _ _ (lifts _) none).trans (congrFun (solve_edit g f t a w) none)

/-- A success indicator as a real-valued score. -/
def asReal (b : Bool) : ℝ := if b then 1 else 0

def indicator (g : List V → Bool) (h : List V) : ℝ := asReal (g h)

/-- For each complete path, setting all steps and leaving the new fields
free recovers the same success function in every context. -/
theorem same_result (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g))
    (u : List V → V) (x : Fin T → V) :
    let d : Act (Value V (T := T)) := fun i => match i with
      | none => none
      | some j => some (x j)
    N.solve u (extend d) (.inl none) = g (List.ofFn x) := by
  intro d
  exact (ref u d _ (lifts _) none).trans (congrFun
    (solution (u := u) g x d rfl (fun _ => rfl)) none)

variable [MeasurableSpace Ω] {μ : Measure Ω} {f : List V → Ω → V}

/-- The conditional mean of the structural edit is the same-noise blame. -/
theorem same_mean [Inhabited V] (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g))
    (μ : Measure Ω) (f : List V → Ω → V) (s : Fin T → V) (t : Fin T) (a : V) :
    (∫ w, asReal (N.solve (response f w) (extend (edit t a)) (.inl none))
      ∂ProbabilityTheory.cond (tapeLaw μ T) {w | rollout f [] T w = s}) =
    blame μ f (indicator g) s t a := by
  apply integral_congr_ae
  filter_upwards with w
  rw [same_edit ref]
  rfl

/-- A new suffix from any calibrated implementation has the same mean.
The old outcome on each complete suffix is invariant by `same_result`. -/
theorem fresh_mean [Fintype V] [IsProbabilityMeasure μ] (hf : IsSampler K T μ f)
    (g : List V → Bool) (s : Fin T → V) (t : Fin T) (a : V) :
    let h := before [] s t ++ [a]
    let n := T - (t.val + 1)
    (∫ w, indicator g (h ++ List.ofFn (rollout f h n w)) ∂tapeLaw μ n) =
      rerunBlame K (indicator g) s t a := by
  intro h n
  apply integral_rollout_eq_value hf
  unfold h n
  rw [List.length_append, length_before_nil, List.length_singleton]
  omega

end WhichStep.Joint
