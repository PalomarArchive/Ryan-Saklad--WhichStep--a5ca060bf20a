module

public import WhichStep.Joint.PassRelativeBounds
public import WhichStep.Joint.QuantileMesh

/-! # Relative approximation with a common denominator

The denominator supplies both geometric scales. The least pass probability and the
program minimum are attained, including when either one vanishes.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability

theorem passRelative : PassRelative := by
  intro V _ _ T K hK s hs g fail D limit d hd lat ε pos small
  let ρ := 1 + ε / 3
  have greater : 1 < ρ := by dsimp [ρ]; linarith
  have sq : ρ ^ 2 ≤ 1 + ε := by dsimp [ρ]; nlinarith [mul_nonneg pos.le (sub_nonneg.mpr small)]
  obtain ⟨m, least, mle, size⟩ := relativeGrid_size hd pos
  refine ⟨m, least, mle, size, ?_⟩
  exact variableDepth_cases hK hs fail D limit (fun r u =>
    RelativeGridEstimate K s r ρ ε m (passProfile K s g D r u) (attainable K s (Pass g D)))
    fun r u lt out fixed between after =>
      passRelativeGrid hK hs fail lt out fixed between after greater sq hd least.1
        (quantileMesh hK hs hd lat g D r u after)

/-- At four steps the record pins the first answer, so every group admits the estimate. -/
theorem passRelative_fourSteps {V : Type} [Fintype V] [Inhabited V] {K : TokenKernel V}
    (hK : IsRowStochastic K) {s : Fin 4 → V} (hs : Observed K s)
    {g : List V → Bool} (fail : g (List.ofFn s) = false) (D : Finset (Fin 4))
    {d : ℕ} (hd : 0 < d) (lat : ∀ h b, ∃ k : ℕ, K h b * (d : ℝ) = k)
    {ε : ℝ} (pos : 0 < ε) (small : ε ≤ 1) : RelativeEstimate K s g D d ε :=
  passRelative hK hs fail D (fourSteps hK hs fail D).1 hd lat pos small

end WhichStep.Joint
