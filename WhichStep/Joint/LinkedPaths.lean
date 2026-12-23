module

public import WhichStep.Joint.LinkedPathsSamplers

/-! # The range of the chance of a successful path

The marks bound the failing event for every linked sampler, and both bounds occur. Two laws of the
table can be mixed, so every value between them occurs too.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Linked

variable {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V}

namespace Linked

/-- For every number between the two marks there is a law of tables with the chain condition that
leaves this mass to the tables with a successful path. -/
theorem exists_law_between [DecidableEq V] (hK : IsRowStochastic K) (s : Fin T → V)
    (Q : (Fin T → V) → (Fin T → V) → Prop) {p : ℝ}
    (hp : p ∈ Set.Icc (lower K s Q T [] []) (upper K s Q T [] [])) :
    ∃ M : Table V T → ℝ, Chained K [] 1 M ∧
      eventMass M (Fails s Q T [] []) = recordMass K s [] - p := by
  obtain ⟨M, hM, low⟩ := exists_lower (s := s) (Q := Q) hK T (h := []) [] (by simp)
  obtain ⟨N, hN, high⟩ := exists_upper (s := s) (Q := Q) hK T (h := []) [] (by simp)
  rw [← segment_eq_Icc (hp.1.trans hp.2)] at hp
  obtain ⟨a, b, a0, b0, ab, rfl⟩ := hp
  obtain rfl : b = 1 - a := by linarith
  refine ⟨_, hM.mix hN a0 (by linarith), ?_⟩
  rw [eventMass_mix, low, high, smul_eq_mul, smul_eq_mul]
  ring

end Linked

/-- **A successful path under linked noises.** The two backward passes give exactly the range of the
chance of a successful path. -/
theorem linked_paths : LinkedPaths := by
  intro V _ _ T K hK s hs Q
  classical
  have pos := recordMass_pos hs []
  ext p
  constructor
  · rintro ⟨Ω, _, P, f, _, hP, rfl⟩
    have both := fails_mass (s := s) (Q := Q) hK T (h := []) [] (by simp) zero_le_one
      (chained_tableLaw hP)
    rw [one_mul, one_mul] at both
    rw [onLinkedRun_eq hP]
    exact ⟨div_le_div_of_nonneg_right (by linarith [both.2]) pos.le,
      div_le_div_of_nonneg_right (by linarith [both.1]) pos.le⟩
  · rintro ⟨low, high⟩
    rw [div_le_iff₀ pos] at low
    rw [le_div_iff₀ pos] at high
    obtain ⟨M, hM, mass⟩ := exists_law_between hK s Q ⟨low, high⟩
    obtain ⟨Ω, inst, P, f, prob, hP, law⟩ := exists_sampler_of_law hK hM
    refine ⟨Ω, inst, P, f, prob, hP, ?_⟩
    rw [onLinkedRun_eq hP, law, mass, sub_sub_cancel, mul_div_cancel_right₀ _ pos.ne']

end WhichStep.Joint
