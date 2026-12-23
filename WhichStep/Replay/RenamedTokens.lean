module

public import Mathlib.Computability.Language
public import WhichStep.Basic.Divergence
public import WhichStep.Replay.StepBlameStatement

/-! # Other names for the tokens -/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open Basic.Divergence (pushMass_apply_of_injective)
open Basic.Probability (pushMass uniformVec uniformVec_apply)
open Basic.Sequence (TokenKernel)

universe u v

variable {V W : Type u} {U : Type v}

/-! ### Histories that do not matter -/

/-- Whether `f` is a sampler of `T` steps depends only on the rows of the incomplete histories. -/
theorem isSampler_congr [MeasurableSpace U] {μ : Measure U} {K K' : TokenKernel V} {T : ℕ}
    (same : ∀ h : List V, h.length < T → K h = K' h) (f : List V → U → V) :
    IsSampler K T μ f ↔ IsSampler K' T μ f :=
  ⟨fun hf => ⟨hf.fibres, fun h hh => same h hh ▸ hf.law h hh⟩,
    fun hf => ⟨hf.fibres, fun h hh => (same h hh).symm ▸ hf.law h hh⟩⟩

/-! ### Single rows of a table -/

section Rows

variable {V : Type*} [DecidableEq V] {a : V} {P Q : Prop} [Decidable P] [Decidable Q]

private theorem pushMass_eq_zero {X : Type*} [Fintype X] {f : X → V} {p : X → ℝ}
    (none : ∀ x, f x ≠ a) : pushMass f p a = 0 :=
  Finset.sum_eq_zero fun x _ => ite_eq_right (none x)

/-- **A uniform row.** The row gives the numerator `c` to the tokens `f x` and zero to all others.
If `c` times the number of these tokens is the denominator `d`, then it is the uniform law on
them. -/
theorem ite_div_eq_pushMass_uniformVec {X : Type*} [Fintype X] {f : X → V}
    (inj : Function.Injective f) {c d : ℕ} (pos : 0 < d) (total : c * Fintype.card X = d)
    (hP : P ↔ ∃ x, f x = a) :
    ((if P then c else 0 : ℕ) : ℝ) / d = pushMass f (uniformVec X) a := by
  by_cases h : P
  · obtain ⟨x, rfl⟩ := hP.mp h
    subst total
    have hc : (c : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_right pos).ne'
    rw [ite_eq_left h, pushMass_apply_of_injective inj, uniformVec_apply, Nat.cast_mul,
      ← div_div, div_self hc]
  · rw [ite_eq_right h, pushMass_eq_zero fun x hx => h (hP.mpr ⟨x, hx⟩), Nat.cast_zero, zero_div]

/-- **A certain token.** The row gives the whole denominator to one token. -/
theorem ite_div_eq_single {b : V} {d : ℕ} (pos : 0 < d) (hP : P ↔ a = b) :
    ((if P then d else 0 : ℕ) : ℝ) / d = (Pi.single b 1 : V → ℝ) a := by
  by_cases h : P
  · obtain rfl := hP.mp h
    rw [ite_eq_left h, Pi.single_eq_same, div_self (by exact_mod_cast pos.ne')]
  · rw [ite_eq_right h, Pi.single_eq_of_ne fun eq => h (hP.mpr eq), Nat.cast_zero, zero_div]

end Rows

end WhichStep.Replay
