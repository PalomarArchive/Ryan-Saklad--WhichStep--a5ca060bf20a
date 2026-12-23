module

public import WhichStep.Replay.AmplifiedCoins
public import WhichStep.Replay.AmplifiedSampler
public import WhichStep.Replay.RescueAmplifyRounds

/-! # Matching complete claims rule out a rescue

The state sampler reads one shared bit for each distinct coin step.
If the replay needs the run's coin, a successful replay therefore implies
that the run also succeeds.
-/

@[expose] public section

namespace WhichStep.Replay.Amplify

open MeasureTheory

variable {n : ℕ} {E : List (ℕ × ℕ)} {r : ℕ}
  {h k : List (Fin (roleTable n E).tokens)} {u w a b c u' w' : ℕ} {failed : Bool}
  [Nonempty (Fin E.length)]
  (ends : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (χ : ℕ → Fin 3)
  (ψ : ∀ i : Fin E.length × Bool, AllowedColours 3 i.2)

/-- In the coin phase a zero factor occurs exactly at a requested step
whose shared bit is false. -/
theorem Stores.coin_factor (st : Stores n E r h u w a b failed)
    (lh : h.length = 2 + 2 * r) (t : List (Fin (roleTable n E).tokens))
    (z : RoleNoise 3 (Fin E.length)) :
    roleFactor (sampler r ends χ ψ (h ++ t) z) =
      if t.length ∈ ({a, b} : Finset ℕ) ∧ z.1 = false then 0 else 1 := by
  obtain ⟨_, st'⟩ := st.append_late lh.ge t
  have len : 2 + 2 * r ≤ (h ++ t).length := by rw [List.length_append, lh]; omega
  have step : stage r (h ++ t).length = t.length + 4 := by
    rw [stage, ite_eq_left len, List.length_append, lh, Nat.add_sub_cancel_left]
  rw [st'.sampler_eq ends χ ψ, step, ite_eq_left len, ite_eq_left len, roleAnswer,
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]
  by_cases mem : t.length ∈ ({a, b} : Finset ℕ)
  · have coin : t.length + 4 = a + 4 ∨ t.length + 4 = b + 4 := by simpa using mem
    rw [ite_eq_left coin, roleFactor_coin]
    cases z.1 <;> simp [mem]
  · have none : ¬(t.length + 4 = a + 4 ∨ t.length + 4 = b + 4) := by simpa using mem
    rw [ite_eq_right none, ite_eq_right fun both => mem both.1, roleFactor_name]

variable [MeasurableSpace (RoleNoise 3 (Fin E.length))]
  [MeasurableSingletonClass (RoleNoise 3 (Fin E.length))]

/-- Sharing a claim with the replay suffices for zero rescue probability
under the common-bit sampler, for any number of repetitions. -/
theorem tail_zero_stores (sh : Stores n E r h u w a a false)
    (sk : Stores n E r k u' w' b c false) (lh : h.length = 2 + 2 * r)
    (lk : k.length = 2 + 2 * r) (same : a = b ∨ a = c) :
    pairMean (roleLaw 3 (Fin E.length)) (sampler r ends χ ψ)
      (rescues (table n E r).agent.outcome) (roleSize n E ^ r) h k = 0 := by
  have sub : ({a, a} : Finset ℕ) ⊆ {b, c} := by
    rcases same with rfl | rfl <;> simp
  have key := rescue_common_coin (f := sampler r ends χ ψ)
    (good := roleFactor (n := n) (E := E)) (μ := roleLaw 3 (Fin E.length))
    (A := {a, a}) (B := {b, c}) (m := roleSize n E ^ r) (h := h) (h' := k)
    (fun _ => measurableFibres_noise _) (outcome_append n E r) (outcome_nonneg n E r)
    sh.coin_subset sk.coin_subset (β := fun z => z.1) (measurableFibres_noise _) rfl
    (fun t _ z => sh.coin_factor ends χ ψ lh t z) (fun t _ z => sk.coin_factor ends χ ψ lk t z)
  erw [key, sh.outcome_eq, sk.outcome_eq, Finset.union_eq_right.mpr sub]
  simp

/-- After the last round the sampler has zero rescue probability whenever
the sequence in the run agrees with one of the replay's two sequences. -/
theorem tail_zero {s : Bool} (sh : Run n E r r s h a) (sk : Replay n E r r k b c)
    (same : a = b ∨ a = c) :
    pairMean (roleLaw 3 (Fin E.length)) (sampler r ends χ ψ)
      (rescues (table n E r).agent.outcome) (roleSize n E ^ r) h k = 0 := by
  obtain ⟨_, st⟩ := sk.2.2.2
  exact tail_zero_stores ends χ ψ sh.2.2 st sh.1 sk.1 same

end WhichStep.Replay.Amplify
