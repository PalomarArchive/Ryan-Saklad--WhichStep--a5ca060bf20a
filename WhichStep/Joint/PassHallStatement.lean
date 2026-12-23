module

public import WhichStep.Joint.PassEnvelopeStatement

/-! # The projection of the envelope program onto its envelope masses

Each set of envelopes can demand at most the available answer mass at each history.
Taking the minimum over histories leaves one constraint for that set.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability

variable {V E : Type} {T : ℕ}

/-- At a given history the answer has to fit the envelope. It is pinned at the recorded
history. -/
def hallAllowed (s : Fin T → V) (r : Fin T) (fits : (Fin r → V) → V → E → Prop)
    (h : Fin r → V) (e : E) (b : V) : Prop :=
  fits h b e ∧ (h = past s r → b = s r)

open Classical in
/-- The least kernel mass available to a set of envelopes, over all histories of this
length. An answer fitting several envelopes is counted only once. -/
noncomputable def hallCap [Fintype V] (K : TokenKernel V) (s : Fin T → V) (r : Fin T)
    (fits : (Fin r → V) → V → E → Prop) (S : Finset E) : ℝ :=
  Finset.univ.inf' ⟨past s r, Finset.mem_univ _⟩ fun h =>
    ∑ b with ∃ e ∈ S, hallAllowed s r fits h e b, K (List.ofFn h) b

/-- The smaller program has only one variable per envelope. Alongside nonnegativity
and normalization it has one capacity constraint per subset of envelopes. -/
def EnvelopeHall [Fintype V] [Fintype E] (K : TokenKernel V) (s : Fin T → V) (r : Fin T)
    (fits : (Fin r → V) → V → E → Prop) (w : E → ℝ) : Prop :=
  IsProbVec w ∧ ∀ S : Finset E, K (before [] s r) (s r) * ∑ e ∈ S, w e ≤ hallCap K s r fits S

/-- **Projection by weighted Hall inequalities.** A probability distribution on envelopes
admits all the answer variables of the original LP exactly when it meets the subset bounds.
The objective, which depends only on the envelope masses, is unchanged. -/
def PassHall : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] {T : ℕ} {K : TokenKernel V},
    IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
    ∀ (r : Fin T) (fits : (Fin r → V) → V → E → Prop) (w : E → ℝ),
    (∃ x, EnvelopeLP K s r fits w x) ↔ EnvelopeHall K s r fits w

end WhichStep.Joint
