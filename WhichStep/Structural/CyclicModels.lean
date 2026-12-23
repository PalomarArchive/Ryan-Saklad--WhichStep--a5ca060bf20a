module

public import WhichStep.Structural.SameVerdict

/-! # Models with cycles

In a system of equations every equation may read every variable. So there may be cycles. The system
is **simple** if it has exactly one solution in every context after every intervention. Bongers,
Forré, Peters and Mooij (*Foundations of structural causal models with cycles and latent
variables*, Annals of Statistics 49, 2021) define simple models in this way, for almost every value
of the exogenous variables. Here the property holds in every context.

* Every recursive model is a simple system (`Model.system_simple`).
* There are more: in the simple system `loop` each of two variables responds to the other, so no
  recursive model responds in the same way (`loop_not_recursive`).
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

section

variable {U ι κ : Type} {W : κ → Type}

/-- A **system of equations**. The equation of a variable may read the context and every
variable. -/
abbrev Equations (U κ : Type) (W : κ → Type) := U → (k : κ) → ((j : κ) → W j) → W k

/-- The values `s` **solve** the system `f` in the context `u` after the intervention `d`: a
variable that is set has the value to which it is set, and every other variable satisfies its
equation. -/
def Solves (f : Equations U κ W) (u : U) (d : Act W) (s : (k : κ) → W k) : Prop :=
  ∀ k, s k = (d k).getD (f u k s)

/-- A system is **simple** if it has exactly one solution in every context after every
intervention. In other words: fix a context, choose any set of variables, and give a value to every
other variable. Then the equations of the chosen variables have exactly one solution. -/
def Simple (f : Equations U κ W) : Prop :=
  ∀ (u : U) (d : Act W), ∃ s, Solves f u d s ∧ ∀ s', Solves f u d s' → s' = s

variable {f : Equations U κ W} {u : U} {d : Act W} {s : (k : κ) → W k}

/-- The solution of a simple system. -/
noncomputable def Simple.solve (h : Simple f) (u : U) (d : Act W) : (k : κ) → W k :=
  (h u d).choose

/-- There is no other solution. -/
theorem Simple.eq_solve (h : Simple f) (hs : Solves f u d s) : s = h.solve u d :=
  (h u d).choose_spec.2 s hs

end

/-! ## Recursive models, and a cycle -/

section

variable {U κ : Type} {W : κ → Type}

/-- The equations of a recursive model. -/
def Model.system (M : Model U κ W) : Equations U κ W := fun u k s => M.eqn u k fun j _ => s j

/-- **Every recursive model is a simple system.** -/
theorem Model.system_simple (M : Model U κ W) : Simple M.system := fun u d =>
  ⟨M.solve u d, fun k => by rw [Model.solve]; rfl, fun s h => M.solve_unique u d s h⟩

end

/-- Two variables that read each other. -/
inductive Loop | x | y
  deriving DecidableEq

/-- **A cycle.** The variable `x` is `y`, but at most 1. The variable `y` is `x - 1`, and 0 if `x`
is 0. -/
def loop : Equations Unit Loop (fun _ => Nat) := fun _ k s => match k with
  | .x => min (s .y) 1
  | .y => s .x - 1

/-- This system is simple. -/
theorem loop_simple : Simple loop := by
  intro u d
  have solves : ∀ s : Loop → Nat, s .x = (d .x).getD (min (s .y) 1) →
      s .y = (d .y).getD (s .x - 1) → Solves (W := fun _ => Nat) loop u d s := by
    intro s hx hy k
    cases k with
    | x => exact hx
    | y => exact hy
  have both : ∀ s : Loop → Nat, Solves (W := fun _ => Nat) loop u d s →
      s .x = (d .x).getD (min (s .y) 1) ∧ s .y = (d .y).getD (s .x - 1) :=
    fun s h => ⟨h .x, h .y⟩
  cases hx : d .x with
  | none =>
    cases hy : d .y with
    | none =>
      refine ⟨fun _ => 0, solves _ (by rw [hx]; rfl) (by rw [hy]; rfl), fun s hs => ?_⟩
      have h := both s hs
      rw [hx, hy, Option.getD_none, Option.getD_none] at h
      funext k
      cases k <;> omega
    | some w =>
      refine ⟨fun | .x => min w 1 | .y => w, solves _ (by rw [hx]; rfl) (by rw [hy]; rfl),
        fun s hs => ?_⟩
      have h := both s hs
      rw [hx, hy, Option.getD_none, Option.getD_some] at h
      funext k
      cases k with
      | x => exact h.1.trans (by rw [h.2])
      | y => exact h.2
  | some v =>
    cases hy : d .y with
    | none =>
      refine ⟨fun | .x => v | .y => v - 1, solves _ (by rw [hx]; rfl) (by rw [hy]; rfl),
        fun s hs => ?_⟩
      have h := both s hs
      rw [hx, hy, Option.getD_none, Option.getD_some] at h
      funext k
      cases k with
      | x => exact h.1
      | y => exact h.2.trans (by rw [h.1])
    | some w =>
      refine ⟨fun | .x => v | .y => w, solves _ (by rw [hx]; rfl) (by rw [hy]; rfl),
        fun s hs => ?_⟩
      have h := both s hs
      rw [hx, hy, Option.getD_some, Option.getD_some] at h
      funext k
      cases k with
      | x => exact h.1
      | y => exact h.2

/-- **No recursive model responds in this way.** Setting `y` can change `x`, and setting `x` can
change `y`. -/
theorem loop_not_recursive (M : Model Unit Loop (fun _ => Nat)) :
    ¬ ∀ d k, M.solve () d k = loop_simple.solve () d k := by
  intro same
  have sol : ∀ (d : Act fun _ : Loop => Nat) (s : Loop → Nat),
      Solves (W := fun _ => Nat) loop () d s → ∀ k, M.solve () d k = s k :=
    fun d s h k => (same d k).trans (congrFun (loop_simple.eq_solve h) k).symm
  let setX : Act fun _ : Loop => Nat := fun | .x => some 2 | .y => none
  let setY : Act fun _ : Loop => Nat := fun | .x => none | .y => some 1
  have rest : ∀ k, M.solve () (fun _ => none) k = 0 :=
    sol _ (fun _ => 0) (by intro k; cases k <;> rfl)
  have hx : M.solve () setX .y = 1 :=
    sol _ (fun | .x => 2 | .y => 1) (by intro k; cases k <;> rfl) .y
  have hy : M.solve () setY .x = 1 := sol _ (fun _ => 1) (by intro k; cases k <;> rfl) .x
  have one : M.rank .x < M.rank .y :=
    before_of_change (u := ()) (d := setX) (d' := fun _ => none) (by decide)
      (by intro k hk; cases k with | x => exact absurd rfl hk | y => rfl)
      (by rw [hx, rest]; decide)
  have two : M.rank .y < M.rank .x :=
    before_of_change (u := ()) (d := setY) (d' := fun _ => none) (by decide)
      (by intro k hk; cases k with | x => rfl | y => exact absurd rfl hk)
      (by rw [hy, rest]; decide)
  exact Nat.lt_asymm one two

end WhichStep.Structural
