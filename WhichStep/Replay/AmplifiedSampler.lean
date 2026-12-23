module

public import WhichStep.Replay.LongRunsNPHardSampler
public import WhichStep.Replay.RescueAmplifyState

/-! # A state sampler for repeated colour tests

At each round the sampler takes one test and one permutation from the two fresh noises.
The test chooses the vertex on the run side, and the permutation acts on all colours together.
At each step of the final check there is only one coin for all histories.
-/

@[expose] public section

namespace WhichStep.Replay.Amplify

open MeasureTheory
open Basic.Sampling (IsCalibrated)

variable {n : ℕ} {E : List (ℕ × ℕ)}

section Answer

variable [Nonempty (Fin E.length)] (r : ℕ) (ends : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
  (χ : ℕ → Fin 3) (ψ : ∀ i : Fin E.length × Bool, AllowedColours 3 i.2)

/-- The first two registers specify the answer in the claim phase. The two accumulated
codes specify the answer in the coin phase. -/
def answer (t x : ℕ) : RoleNoise 3 (Fin E.length) → Fin (roleTable n E).tokens :=
  let M := roleSize n E
  let B := M ^ r
  roleAnswer ends χ ψ (stage r t)
    (if 2 + 2 * r ≤ t then x / 2 / B % B else x / 2 / B / B / M)
    (if 2 + 2 * r ≤ t then x / 2 % B else x / 2 / B / B % M)

/-- Read the two current registers, or the two complete codes, from the state. -/
noncomputable def sampler (h : List (Fin (roleTable n E).tokens)) :
    RoleNoise 3 (Fin E.length) → Fin (roleTable n E).tokens :=
  answer r ends χ ψ h.length ((table n E r).agent.state h)

theorem reads : (table n E r).agent.ReadsState (sampler r ends χ ψ) :=
  fun h h' len eq => by
    change answer r ends χ ψ h.length ((table n E r).agent.state h) =
      answer r ends χ ψ h'.length ((table n E r).agent.state h')
    rw [len, eq]

/-- Decode the row read by the common sampler at any history. -/
theorem Stores.sampler_eq {r : ℕ} {h : List (Fin (roleTable n E).tokens)}
    {u w a b : ℕ} {failed : Bool} (st : Stores n E r h u w a b failed) :
    sampler r ends χ ψ h = roleAnswer ends χ ψ (stage r h.length)
      (if 2 + 2 * r ≤ h.length then a else u) (if 2 + 2 * r ≤ h.length then b else w) := by
  simp only [sampler, answer, st.first, st.second, st.left, st.right]

variable [MeasurableSpace (RoleNoise 3 (Fin E.length))]
  [MeasurableSingletonClass (RoleNoise 3 (Fin E.length))]

/-- Every state, reachable or otherwise, gives the prescribed row of the table. -/
theorem calibrated (t : ℕ) (x : Fin (table n E r).states) :
    IsCalibrated (roleLaw 3 (Fin E.length)) (answer r ends χ ψ t x)
      ((table n E r).agent.law t x) := by
  unfold answer
  exact isCalibrated_roleAnswer (stage r t) _ _

theorem law (T : ℕ) :
    IsSampler (table n E r).agent.kernel T (roleLaw 3 (Fin E.length)) (sampler r ends χ ψ) :=
  ⟨fun _ => measurableFibres_noise _, fun h _ => calibrated r ends χ ψ h.length _⟩

end Answer

/-- A proper colouring supplies allowed answers that agree at both places of every test. -/
theorem matching_tests (ends : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    {χ : ℕ → Fin 3} (proper : ∀ e ∈ E, χ e.1 ≠ χ e.2) :
    ∃ ψ : ∀ i : Fin E.length × Bool, AllowedColours 3 i.2, ∀ i s,
      placeColour (ψ i).1 s = χ (placeVertex (firstEnd ends) (secondEnd ends) i s) := by
  obtain ⟨ψ, hψ⟩ := exists_testColours (Nat.le_succ 2) (firstEnd ends) (secondEnd ends)
    (fun v => χ v)
  refine ⟨ψ, fun i s => ?_⟩
  cases s
  · exact (hψ i).1
  · exact (hψ i).2.mpr fun bad => proper _ (List.getElem_mem i.1.isLt) bad.2

end WhichStep.Replay.Amplify
