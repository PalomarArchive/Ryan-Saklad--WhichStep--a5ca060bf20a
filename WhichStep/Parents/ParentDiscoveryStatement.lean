module

public import WhichStep.Basic.Sequence

/-! # Recovering functional parents by querying one unit several times

At a trial, draw a unit and two independent uniform settings from the bit cube.
A policy knows the two settings and the already certified parents. It may query the response
table of this one unit adaptively. Different trials use independent units. Only the settings
are uniform. The unit has an arbitrary finite law.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset Basic.Probability Basic.Sequence

universe u v w

variable {I : Type u} {Y : Type v} {U : Type w}

/-- The observations on a unit are answers to settings of the binary inputs. The policy
returns the updated set of certified parents. -/
abbrev Policy (I : Type u) (Y : Type v) :=
  Finset I → (I → Bool) → (I → Bool) → QueryTree (I → Bool) Y (Finset I)

/-- An input is pivotal at a unit if the answer cannot be determined without it. -/
def Pivotal (f : (I → Bool) → Y) (i : I) : Prop :=
  ¬ DependsOn f ({i} : Set I)ᶜ

variable [Fintype I] [DecidableEq I] [Fintype U]

open Classical in
/-- A common set of inputs suffices almost surely. Each of these inputs matters on units of
total mass at least `γ`. Its witnessing assignment may depend on the unit. -/
def ParentSignal (F : U → (I → Bool) → Y) (w : U → ℝ) (S : Finset I) (γ : ℝ) : Prop :=
  (∀ u, 0 < w u → DependsOn (F u) (S : Set I)) ∧
  ∀ i ∈ S, γ ≤ ∑ u, if Pivotal (F u) i then w u else 0

/-- The next set after one trial on a given tape. -/
def advance (P : Policy I Y) (F : U → (I → Bool) → Y) (R : Finset I)
    (z : U × (I → Bool) × (I → Bool)) : Finset I :=
  QueryTree.run (F z.1) (P R z.2.1 z.2.2)

/-- Failure probability, integrating over the unit and the independent uniform settings at
each successive trial. -/
noncomputable def miss (P : Policy I Y) (F : U → (I → Bool) → Y) (w : U → ℝ)
    (S : Finset I) : ℕ → Finset I → ℝ
  | 0, R => if R = S then 0 else 1
  | t + 1, R => ∑ u, w u * ∑ x, uniformVec (I → Bool) x *
      ∑ y, uniformVec (I → Bool) y * miss P F w S t (advance P F R (u, x, y))

/-- A fixed policy, independent of the unknown response mechanisms, recovers the support.
For `t` trials it needs at most `2*t + b*r` evaluations by telescoping the one-trial bound.
One can take `b = ⌈log₂ |I|⌉`. The failure bound is the probability of fewer than `r`
successes in `t` independent trials with success probability `γ / 2^r`. -/
def PairedDiscovery : Prop :=
  ∀ {I : Type u} [Fintype I] [DecidableEq I] {Y : Type v} [DecidableEq Y] {b : ℕ},
    Fintype.card I ≤ 2 ^ b → ∃ P : Policy I Y,
    ∀ {U : Type w} [Fintype U] {F : U → (I → Bool) → Y} {w : U → ℝ}
      {S : Finset I} {r : ℕ} {γ : ℝ}, IsProbVec w → ParentSignal F w S γ →
      0 < γ → γ ≤ 1 → #S ≤ r →
      (∀ (R : Finset I), R ⊆ S → ∀ (z : U × (I → Bool) × (I → Bool)), 0 < w z.1 →
        R ⊆ advance P F R z ∧ advance P F R z ⊆ S ∧
        QueryTree.depth (F z.1) (P R z.2.1 z.2.2) ≤
          2 + b * (#(advance P F R z) - #R)) ∧
      ∀ t, miss P F w S t ∅ ≤ ∑ j ∈ range r, binomialMass t j (γ / 2 ^ r)

end WhichStep.Parents
