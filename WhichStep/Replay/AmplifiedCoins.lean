module

public import WhichStep.Replay.RescueAmplifyState
public import WhichStep.Replay.RescueCoins

/-! # The cost of distinct claim sequences

Once the claims are stored, each distinct number requests a fair coin at
its own step. If the run shares neither number with the replay, a rescue
requires tails at its step and heads at each replay step. These constraints
fix the price for every calibrated sampler, including those reading histories.
-/

@[expose] public section

namespace WhichStep.Replay.Amplify

open MeasureTheory
open scoped Finset
open Basic.Probability (pushMass_integral uniformVec_apply)

universe v

variable {n : ℕ} {E : List (ℕ × ℕ)} {r : ℕ}
  {h k : List (Fin (roleTable n E).tokens)} {u w a b c u' w' : ℕ} {failed : Bool}

/-- Both stored claims have a coin step. They may request the same step. -/
theorem Stores.coin_subset (st : Stores n E r h u w a b failed) :
    ({a, b} : Finset ℕ) ⊆ Finset.range (roleSize n E ^ r) := by
  intro j hj
  rw [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · exact Finset.mem_range.mpr st.lt.2.2.1
  · exact Finset.mem_range.mpr st.lt.2.2.2

/-- The mean factor of the next token is one half at a requested step
and one at every other step, regardless of intervening tokens. -/
theorem Stores.coins (st : Stores n E r h u w a b failed) (pos : 0 < E.length)
    (lh : h.length = 2 + 2 * r) (t : List (Fin (roleTable n E).tokens)) :
    ∑ j : Fin (roleTable n E).tokens, (table n E r).agent.kernel (h ++ t) j * roleFactor j =
      if t.length ∈ ({a, b} : Finset ℕ) then 1 / 2 else 1 := by
  obtain ⟨_, st'⟩ := st.append_late lh.ge t
  have len : 2 + 2 * r ≤ (h ++ t).length := by rw [List.length_append, lh]; omega
  have step : stage r (h ++ t).length = t.length + 4 := by
    rw [stage, ite_eq_left len, List.length_append, lh, Nat.add_sub_cancel_left]
  erw [st'.kernel_eq, step, ite_eq_left len, ite_eq_left len]
  by_cases mem : t.length ∈ ({a, b} : Finset ℕ)
  · have coin : t.length + 4 = a + 4 ∨ t.length + 4 = b + 4 := by simpa using mem
    erw [ite_eq_left mem, row_coin pos coin, pushMass_integral, Fintype.sum_bool]
    simp [uniformVec_apply, roleFactor, roleCoin]
  · have none : ¬(t.length + 4 = a + 4 ∨ t.length + 4 = b + 4) := by simpa using mem
    rw [ite_eq_right mem, row_rest pos (by omega) none]
    refine (Finset.sum_eq_single (roleName n E .blank)
      (fun j _ ne => by rw [Pi.single_eq_of_ne ne, zero_mul])
      fun no => absurd (Finset.mem_univ _) no).trans ?_
    rw [Pi.single_eq_same, one_mul, roleFactor_name]

theorem outcome_nonneg (n : ℕ) (E : List (ℕ × ℕ)) (r : ℕ)
    (h : List (Fin (roleTable n E).tokens)) : 0 ≤ (table n E r).agent.outcome h := by
  obtain ⟨_, _, _, _, _, st⟩ := exists_stores n E r h
  rw [st.outcome_eq]
  split_ifs <;> norm_num

variable {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
  {f : List (Fin (roleTable n E).tokens) → U → Fin (roleTable n E).tokens}

/-- A mismatch costs exactly one eighth for distinct replay claims and one
quarter if the two replay claims coincide. -/
theorem price_mismatch (pos : 0 < E.length)
    (hf : IsSampler (table n E r).agent.kernel (2 + 2 * r + roleSize n E ^ r) μ f)
    (sh : Stores n E r h u w a a false) (sk : Stores n E r k u' w' b c false)
    (lh : h.length = 2 + 2 * r) (lk : k.length = 2 + 2 * r) (hb : a ≠ b) (hc : a ≠ c) :
    pairMean μ f (rescues (table n E r).agent.outcome) (roleSize n E ^ r) h k =
      if b = c then 1 / 4 else 1 / 8 := by
  have dis : Disjoint ({a, a} : Finset ℕ) {b, c} := by simp [hb, hc]
  have key := (rescue_coins (good := roleFactor (n := n) (E := E)) (p := 1 / 2)
    (A := {a, a}) (B := {b, c}) (m := roleSize n E ^ r) (h := h) (h' := k) hf
    (outcome_append n E r) (outcome_nonneg n E r)
    (fun j => by rw [roleFactor]; split_ifs <;> norm_num) (by norm_num)
    sh.coin_subset sk.coin_subset (by rw [lh]) (by rw [lk])
    (fun t _ => sh.coins pos lh t) (fun t _ => sk.coins pos lk t)).2 dis
  rw [key, sh.outcome_eq, sk.outcome_eq, ite_eq_right Bool.false_ne_true,
    Finset.card_union_of_disjoint dis, Finset.pair_eq_singleton, Finset.card_singleton]
  by_cases eq : b = c
  · subst c
    norm_num
  · rw [ite_eq_right eq, Finset.card_pair eq]
    norm_num

/-- Every calibrated sampler pays at least one eighth for incompatible claims. -/
theorem price_le (pos : 0 < E.length)
    (hf : IsSampler (table n E r).agent.kernel (2 + 2 * r + roleSize n E ^ r) μ f)
    (sh : Stores n E r h u w a a false) (sk : Stores n E r k u' w' b c false)
    (lh : h.length = 2 + 2 * r) (lk : k.length = 2 + 2 * r) (hb : a ≠ b) (hc : a ≠ c) :
    1 / 8 ≤ pairMean μ f (rescues (table n E r).agent.outcome) (roleSize n E ^ r) h k := by
  rw [price_mismatch pos hf sh sk lh lk hb hc]
  split_ifs <;> norm_num

end WhichStep.Replay.Amplify
