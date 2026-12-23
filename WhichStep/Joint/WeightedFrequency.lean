module

public import WhichStep.Joint.WeightedFrequencyAgent
public import WhichStep.Joint.WeightedFrequencySampler

/-! # The least pass probability for the geometric graph agent -/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability
open Replay HardToken
open scoped Finset

/-- **The smallest probability of a pass encodes a graph.** -/
theorem weightedFrequency : WeightedFrequency := by
  intro n E _ _ _ first second rank j k K s
  have hK : IsRowStochastic K := isRowStochastic_weightedKernel
  have certain (i : Fin (j + 4)) : K (before [] s i) (s i) = 1 := weightedKernel_recorded i
  have hs : Observed K s := fun i => by rw [certain]; exact one_pos
  have differ : (zero : HardToken n E) ≠ success := by simp
  have fail : hardGrade (List.ofFn s) = false := by
    rw [← Bool.not_eq_true, hardGrade_ofFn]
    exact differ
  obtain ⟨χ, best⟩ := Finite.exists_min (badEdges (q := 3) first second)
  refine ⟨hK, certain, fail,
    badEdges first second χ, ⟨⟨χ, rfl⟩, Set.forall_mem_range.mpr best⟩, ?_⟩
  have value : ((8 * k + badEdges first second χ : ℝ) / (2 * (2 ^ (6 * k) - 1))) =
      (((6 * k : ℕ) : ℝ) + (2 * k + badEdges first second χ : ℕ)) /
        (2 * (2 ^ (6 * k) - 1)) := by
    push_cast
    ring
  rw [attainable_eq_image hK hs, value]
  constructor
  · choose y right right' using fun e => exists_pair (χ (first e)) (χ (second e))
    have law : IsProbVec (weightedLaw rank) := isProbVec_weightedLaw rank
    obtain ⟨q, hq, mean⟩ := exists_rows_of_table (j := j) (K := K) differ hardGrade_ofFn certain
      law (f := weightedTable first second rank χ y)
      (fun h => (pushMass_decEq _ _ _ _).trans (pushMass_weightedTable χ y h))
      (weightedTable_replicate χ y)
    exact ⟨q, hq, mean.trans (le_antisymm (weighted_upper (card_claims_eq right right'))
      (weighted_lower best law law law (fun a => pushMass_weightedTable χ y [a])
        (fun a b => pushMass_weightedTable χ y [a, b])
        fun a b d => pushMass_weightedTable χ y [a, b, d]))⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨law₁, law₂, law₃⟩ := answers_of_rows hK certain hq
    exact (weighted_lower best (hq ⟨1, by omega⟩).law (hq ⟨2, by omega⟩).law
      (hq ⟨3, by omega⟩).law (fun a => (pushMass_decEq _ _ _ _).trans (law₁ a))
      (fun a b => (pushMass_decEq _ _ _ _).trans (law₂ a b))
      fun a b d => (pushMass_decEq _ _ _ _).trans (law₃ a b d)).trans_eq
      (rowMean_four differ hardGrade_ofFn hs hq).symm

end WhichStep.Joint
