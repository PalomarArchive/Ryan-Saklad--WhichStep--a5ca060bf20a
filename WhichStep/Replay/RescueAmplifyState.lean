module

public import WhichStep.Replay.LongRunsNPHardAgent
public import WhichStep.Replay.RescueAmplifyStatement

/-! # State updates for repeated colour tests

The state holds two current numbers, two accumulated claims and a failure bit.
Decoding uses successive quotients and remainders. A bounded transition is
therefore exact, including in the final phase when only the bit can change.
-/

@[expose] public section

namespace WhichStep.Replay.Amplify

/-- The two numbers for a test and the two accumulated claims after a history.
The low bit records whether a coin has shown tails. -/
structure Stores (n : ℕ) (E : List (ℕ × ℕ)) (r : ℕ)
    (h : List (Fin (roleTable n E).tokens)) (u w a b : ℕ) (failed : Bool) : Prop where
  first : ((table n E r).agent.state h : ℕ) / 2 / roleSize n E ^ r / roleSize n E ^ r /
    roleSize n E = u
  second : ((table n E r).agent.state h : ℕ) / 2 / roleSize n E ^ r / roleSize n E ^ r %
    roleSize n E = w
  left : ((table n E r).agent.state h : ℕ) / 2 / roleSize n E ^ r % roleSize n E ^ r = a
  right : ((table n E r).agent.state h : ℕ) / 2 % roleSize n E ^ r = b
  mark : ((table n E r).agent.state h : ℕ) % 2 = failed.toNat

variable {n : ℕ} {E : List (ℕ × ℕ)} {r : ℕ}
  {h : List (Fin (roleTable n E).tokens)} {u w a b u' w' a' b' : ℕ} {failed : Bool}

local notation "M" => roleSize n E
local notation "B" => roleSize n E ^ r

/-- Every history has a decoded state, even if its probability is zero. -/
theorem exists_stores (n : ℕ) (E : List (ℕ × ℕ)) (r : ℕ) (h : List (Fin (roleTable n E).tokens)) :
    ∃ u w a b failed, Stores n E r h u w a b failed := by
  refine ⟨_, _, _, _, decide (((table n E r).agent.state h : ℕ) % 2 = 1),
    rfl, rfl, rfl, rfl, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one ((table n E r).agent.state h : ℕ) with eq | eq <;> simp [eq]

/-- The current numbers occupy one digit each, and the claims each occupy `r` digits. -/
theorem Stores.lt (st : Stores n E r h u w a b failed) :
    u < M ∧ w < M ∧ a < B ∧ b < B := by
  have lt : ((table n E r).agent.state h : ℕ) < 2 * (B * (B * (M * M))) :=
    ((table n E r).agent.state h).isLt
  have hb : 0 < B := pow_pos roleSize_pos _
  rw [← st.first, ← st.second, ← st.left, ← st.right]
  exact ⟨Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul
      (Nat.div_lt_of_lt_mul lt))), Nat.mod_lt _ roleSize_pos, Nat.mod_lt _ hb, Nat.mod_lt _ hb⟩

theorem stores_nil : Stores n E r [] 0 0 0 0 false := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · change 0 / 2 / B / B / M = 0
    simp
  · change 0 / 2 / B / B % M = 0
    simp
  · change 0 / 2 / B % B = 0
    simp
  · change 0 / 2 % B = 0
    simp

/-- A token applies the memory transition and sets the low bit if it names tails.
The registers are reduced modulo their individual capacities. -/
theorem Stores.append_mod (st : Stores n E r h u w a b failed)
    (t : Fin (roleTable n E).tokens)
    (mem : memory n E r h.length u w a b (t - 1) = (u', w', a', b')) :
    Stores n E r (h ++ [t]) (u' % M) (w' % M) (a' % B) (b' % B)
      (failed || decide ((t : ℕ) = 0)) := by
  let bit := (failed || decide ((t : ℕ) = 0)).toNat
  have small : bit < 2 := Nat.lt_succ_of_le (failed || decide ((t : ℕ) = 0)).toNat_le
  have mp : 0 < M := roleSize_pos
  have bp : 0 < B := pow_pos mp r
  have p := Nat.mod_lt u' mp
  have q := Nat.mod_lt w' mp
  have s := Nat.mod_lt a' bp
  have v := Nat.mod_lt b' bp
  have combine {m k i j : ℕ} (hi : i < k) (hj : j < m) : m * i + j < m * k := by
    have bound := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hi)
    rw [Nat.mul_succ] at bound
    exact (Nat.add_lt_add_left hj _).trans_le bound
  have value : ((table n E r).agent.state (h ++ [t]) : ℕ) =
      2 * (B * (B * (M * (u' % M) + w' % M) + a' % B) + b' % B) + bit := by
    refine (congrArg Fin.val ((table n E r).agent.state_append h t)).trans ?_
    change update n E r h.length ((table n E r).agent.state h) t %
      (2 * (B * (B * (M * M)))) = _
    have mark : (if failed.toNat = 1 ∨ (t : ℕ) = 0 then 1 else 0) = bit := by
      by_cases ht : (t : ℕ) = 0 <;> cases failed <;> simp [bit, ht]
    simp only [update, st.first, st.second, st.left, st.right, st.mark, mem, mark]
    exact Nat.mod_eq_of_lt (combine (combine (combine (combine p q) s) v) small)
  have cut {m j : ℕ} (hj : j < m) (i : ℕ) : (m * i + j) / m = i := by
    rw [Nat.mul_add_div (Nat.zero_lt_of_lt hj), Nat.div_eq_of_lt hj, Nat.add_zero]
  constructor <;>
    simp only [value, cut small, cut v, cut s, cut q, Nat.mul_add_mod, Nat.mod_mod,
      Nat.mod_eq_of_lt small, bit]

/-- A named test token preserves the failure bit. Bounded register updates are exact. -/
theorem Stores.append_name (st : Stores n E r h u w a b failed)
    (t : RoleToken n 3 (Fin E.length))
    (mem : memory n E r h.length u w a b (roleNumber t) = (u', w', a', b'))
    (hu : u' < M) (hw : w' < M) (ha : a' < B) (hb : b' < B) :
    Stores n E r (h ++ [roleName n E t]) u' w' a' b' failed := by
  have step := st.append_mod (roleName n E t) (u' := u') (w' := w') (a' := a') (b' := b') mem
  have pos : ((roleName n E t : Fin _) : ℕ) ≠ 0 := Nat.succ_ne_zero _
  rwa [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    decide_eq_false pos, Bool.or_false] at step

/-- The coin phase preserves both local registers and both complete claim sequences. -/
theorem Stores.append_late (st : Stores n E r h u w a b failed)
    (late : 2 + 2 * r ≤ h.length) (l : List (Fin (roleTable n E).tokens)) :
    ∃ failed', Stores n E r (h ++ l) u w a b failed' := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨failed, by rwa [List.append_nil]⟩
  | append_singleton l t ih =>
    obtain ⟨failed', st'⟩ := ih
    have long : 2 + 2 * r ≤ (h ++ l).length := by rw [List.length_append]; omega
    have high : 4 ≤ stage r (h ++ l).length := by rw [stage, ite_eq_left long]; omega
    have step := st'.append_mod t (u' := u) (w' := w) (a' := a) (b' := b) (by
      simp only [memory, roleMemory, show stage r (h ++ l).length ≠ 0 by omega,
        show stage r (h ++ l).length ≠ 1 by omega, show stage r (h ++ l).length ≠ 2 by omega,
        show stage r (h ++ l).length ≠ 3 by omega, ↓reduceIte])
    obtain ⟨hu, hw, ha, hb⟩ := st.lt
    rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
      List.append_assoc] at step
    exact ⟨_, step⟩

theorem Stores.outcome_eq (st : Stores n E r h u w a b failed) :
    (table n E r).agent.outcome h = if failed = true then 0 else 1 := by
  change (if decide (((table n E r).agent.state h : ℕ) % 2 = 0) = true then (1 : ℝ) else 0) = _
  rw [st.mark]
  cases failed <;> simp

/-- Tails is the only token that turns success into failure. -/
theorem outcome_append (n : ℕ) (E : List (ℕ × ℕ)) (r : ℕ)
    (h : List (Fin (roleTable n E).tokens)) (t : Fin (roleTable n E).tokens) :
    (table n E r).agent.outcome (h ++ [t]) =
      (table n E r).agent.outcome h * roleFactor t := by
  obtain ⟨u, w, a, b, failed, st⟩ := exists_stores n E r h
  rw [st.outcome_eq, (st.append_mod t rfl).outcome_eq, roleFactor]
  by_cases ht : (t : ℕ) = 0 <;> cases failed <;> simp [ht]

/-- Trial rows use the local registers. Coin rows use the accumulated claims. -/
theorem Stores.kernel_eq (st : Stores n E r h u w a b failed) :
    (table n E r).agent.kernel h = roleRow n E (stage r h.length)
      (if 2 + 2 * r ≤ h.length then a else u) (if 2 + 2 * r ≤ h.length then b else w) := by
  funext t
  change (parts n E r h.length ((table n E r).agent.state h) t : ℝ) / (6 * E.length : ℕ) = _
  simp only [parts, st.first, st.second, st.left, st.right, roleRow]

end WhichStep.Replay.Amplify
