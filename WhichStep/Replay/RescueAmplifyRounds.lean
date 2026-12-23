module

public import WhichStep.Replay.RescueAmplifyState

/-! # Registers after complete rounds of the repeated graph test

The run appends the claim at its fixed role to both accumulators. The replay appends
one claim per role. The old sequence is the quotient by the radix and the last claim
is the remainder, even if an earlier claim had code zero.
-/

@[expose] public section

namespace WhichStep.Replay.Amplify

variable {n : ℕ} {E : List (ℕ × ℕ)} {r t a b c : ℕ} {s : Bool}
  {h k : List (Fin (roleTable n E).tokens)}

local notation "M" => roleSize n E

/-- The run has completed `t` rounds, always in role `s`. -/
def Run (n : ℕ) (E : List (ℕ × ℕ)) (r t : ℕ) (s : Bool)
    (h : List (Fin (roleTable n E).tokens)) (a : ℕ) : Prop :=
  h.length = 2 + 2 * t ∧ a < roleSize n E ^ t ∧ Stores n E r h 0 s.toNat a a false

/-- The replay has completed `t` rounds, keeping both sequences. -/
def Replay (n : ℕ) (E : List (ℕ × ℕ)) (r t : ℕ)
    (k : List (Fin (roleTable n E).tokens)) (b c : ℕ) : Prop :=
  k.length = 2 + 2 * t ∧ b < roleSize n E ^ t ∧ c < roleSize n E ^ t ∧
    ∃ w, Stores n E r k 1 w b c false

theorem stage_zero (r : ℕ) : stage r 0 = 0 := by simp [stage]
theorem stage_one (r : ℕ) : stage r 1 = 1 := by simp [stage]; omega

theorem stage_query (lt : t < r) : stage r (2 + 2 * t) = 2 := by
  unfold stage
  split_ifs <;> omega

theorem stage_answer (lt : t < r) : stage r (2 + 2 * t + 1) = 3 := by
  unfold stage
  split_ifs <;> omega

theorem recorded_start (r : ℕ) : Stores n E r [recordedToken n E] 0 0 0 0 false := by
  exact (stores_nil (n := n) (E := E) (r := r)).append_name (.bit false)
    (by rw [memory, List.length_nil, stage_zero]; rfl) roleSize_pos roleSize_pos
      (pow_pos roleSize_pos _) (pow_pos roleSize_pos _)

theorem new_start (r : ℕ) (pos : 0 < E.length) :
    Stores n E r [newToken n E] 1 0 0 0 false := by
  exact (stores_nil (n := n) (E := E) (r := r)).append_name (.bit true)
    (by rw [memory, List.length_nil, stage_zero]; rfl) (by unfold roleSize; omega)
      roleSize_pos (pow_pos roleSize_pos _) (pow_pos roleSize_pos _)

theorem run_start (r : ℕ) (pos : 0 < E.length) (s : Bool) :
    Run n E r 0 s ([recordedToken n E] ++ [roleName n E (.bit s)]) 0 := by
  refine ⟨rfl, by simp, (recorded_start r).append_name (.bit s) ?_ roleSize_pos
    (by have := s.toNat_le; unfold roleSize; omega) (pow_pos roleSize_pos _)
    (pow_pos roleSize_pos _)⟩
  rw [memory, List.length_singleton, stage_one]
  rfl

theorem replay_start (r : ℕ) (pos : 0 < E.length) :
    Replay n E r 0 ([newToken n E] ++ [roleName n E .blank]) 0 0 := by
  refine ⟨rfl, by simp, by simp, 0, (new_start r pos).append_name .blank ?_
    (by unfold roleSize; omega) roleSize_pos (pow_pos roleSize_pos _) (pow_pos roleSize_pos _)⟩
  rw [memory, List.length_singleton, stage_one]
  rfl

theorem Run.query (sh : Run n E r t s h a) (lt : t < r) (v : Fin n) :
    Stores n E r (h ++ [roleName n E (.vertex v)]) 0 (2 * v + s.toNat) a a false := by
  refine sh.2.2.append_name (.vertex v) ?_ roleSize_pos ?_ sh.2.2.lt.2.2.1 sh.2.2.lt.2.2.2
  · rw [memory, sh.1, stage_query lt]
    rfl
  · have := s.toNat_le
    unfold roleSize
    omega

theorem Replay.query (sk : Replay n E r t k b c) (lt : t < r) (i : Fin E.length × Bool) :
    Stores n E r (k ++ [roleName n E (.test i)]) 1 (2 * i.1 + i.2.toNat) b c false := by
  obtain ⟨w, st⟩ := sk.2.2.2
  refine st.append_name (.test i) ?_ st.lt.1 ?_ st.lt.2.2.1 st.lt.2.2.2
  · rw [memory, sk.1, stage_query lt]
    rfl
  · have := i.2.toNat_le
    unfold roleSize
    omega

theorem digit_lt (E : List (ℕ × ℕ)) (s : Bool) (v : Fin n) (x : Fin 3) :
    claimNumber s v x < roleSize n E := by
  have := claimNumber_lt s v x
  unfold roleSize
  omega

private theorem append_lt {d : ℕ} (ha : a < M ^ t) (hd : d < M) :
    M * a + d < M ^ (t + 1) := by
  have h := Nat.mul_le_mul_left M (show a + 1 ≤ M ^ t from ha)
  rw [Nat.mul_succ] at h
  rw [pow_succ']
  omega

private theorem grow (lt : t < r) : M ^ (t + 1) ≤ M ^ r :=
  Nat.pow_le_pow_right roleSize_pos lt

theorem Run.step (sh : Run n E r t s h a) (lt : t < r) (v : Fin n) (x : Fin 3) :
    Run n E r (t + 1) s (h ++ [roleName n E (.vertex v)] ++ [roleName n E (.colour x)])
      (M * a + claimNumber s v x) := by
  have size := append_lt sh.2.1 (digit_lt E s v x)
  refine ⟨by simp [sh.1]; omega, size, (sh.query lt v).append_name (.colour x) ?_
    sh.2.2.lt.1 sh.2.2.lt.2.1 (size.trans_le (grow lt)) (size.trans_le (grow lt))⟩
  rw [memory, List.length_append, List.length_singleton, sh.1, stage_answer lt]
  have mod : (2 * (v : ℕ) + s.toNat) % 2 = s.toNat := by have := s.toNat_le; omega
  rw [mod]
  rfl

private theorem replay_digit (ends : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (i : Fin E.length × Bool)
    (y : Fin 3 × Fin 3) :
    roleMemory E 3 1 (2 * i.1 + i.2.toNat) (3 * y.1 + y.2) =
      (claimNumber false (placeVertex (firstEnd ends) (secondEnd ends) i false) y.1,
       claimNumber true (placeVertex (firstEnd ends) (secondEnd ends) i true) y.2) := by
  obtain ⟨e, t⟩ := i
  obtain ⟨a, b⟩ := y
  have ht := t.toNat_le
  have edge : E.getD ((2 * (e : ℕ) + t.toNat) / 2) (0, 0) = E[e] := by
    rw [show (2 * (e : ℕ) + t.toNat) / 2 = e by omega, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem e.isLt]
    rfl
  have div : (3 * (a : ℕ) + b) / 3 = a := by omega
  have mod : (3 * (a : ℕ) + b) % 3 = b := by omega
  change (6 * (if (2 * (e : ℕ) + t.toNat) % 2 = 0 then
      (E.getD ((2 * (e : ℕ) + t.toNat) / 2) (0, 0)).1
    else (E.getD ((2 * (e : ℕ) + t.toNat) / 2) (0, 0)).2) + (3 * (a : ℕ) + b) / 3,
    6 * (E.getD ((2 * (e : ℕ) + t.toNat) / 2) (0, 0)).2 + 3 + (3 * (a : ℕ) + b) % 3) = _
  rw [edge, div, mod, claimNumber, claimNumber]
  cases t with
  | false =>
    rw [ite_eq_left (by simp)]
    refine Prod.ext ?_ ?_
    · change 6 * E[e].1 + (a : ℕ) = 3 * (2 * E[e].1 + 0) + a
      omega
    · change 6 * E[e].2 + 3 + (b : ℕ) = 3 * (2 * E[e].2 + 1) + b
      omega
  | true =>
    rw [ite_eq_right (by simp [Nat.add_mod])]
    refine Prod.ext ?_ ?_
    · change 6 * E[e].2 + (a : ℕ) = 3 * (2 * E[e].2 + 0) + a
      omega
    · change 6 * E[e].2 + 3 + (b : ℕ) = 3 * (2 * E[e].2 + 1) + b
      omega

theorem Replay.step (sk : Replay n E r t k b c) (lt : t < r)
    (ends : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (i : Fin E.length × Bool) (y : Fin 3 × Fin 3) :
    Replay n E r (t + 1) (k ++ [roleName n E (.test i)] ++ [roleName n E (.colours y)])
      (M * b + claimNumber false (placeVertex (firstEnd ends) (secondEnd ends) i false) y.1)
      (M * c + claimNumber true (placeVertex (firstEnd ends) (secondEnd ends) i true) y.2) := by
  have left := append_lt sk.2.1 (digit_lt E false
    (placeVertex (firstEnd ends) (secondEnd ends) i false) y.1)
  have right := append_lt sk.2.2.1 (digit_lt E true
    (placeVertex (firstEnd ends) (secondEnd ends) i true) y.2)
  have one := (sk.query lt i).lt.1
  refine ⟨by simp [sk.1]; omega, left, right, (2 * (i.1 : ℕ) + i.2.toNat) % 2,
    (sk.query lt i).append_name (.colours y) ?_ one (by omega)
      (left.trans_le (grow lt)) (right.trans_le (grow lt))⟩
  rw [memory, List.length_append, List.length_singleton, sk.1, stage_answer lt, roleNumber,
    replay_digit ends i y]
  rfl

end WhichStep.Replay.Amplify
