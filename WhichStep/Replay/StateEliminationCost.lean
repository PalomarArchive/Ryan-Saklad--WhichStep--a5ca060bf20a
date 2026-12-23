module

public import WhichStep.Replay.StateEliminationStatement

/-! # Row counts, arithmetic steps and integer sizes for Fourier–Motzkin elimination -/

@[expose] public section

namespace WhichStep.Replay.StateElimination

variable {J : Type*}

/-- One step uses one slot per row and one per ordered pair of rows. -/
theorem stage_length (j : J) (xs : List (Row J)) :
    (stage j xs).length = xs.length + xs.length * xs.length := by
  have aux (ys : List (Row J)) :
      (ys.flatMap fun a => xs.map (combine j a)).length = ys.length * xs.length := by
    induction ys with
    | nil => simp
    | cons a ys ih => simp [ih, Nat.add_mul, Nat.add_comm]
  simp [stage, aux]

theorem project_length (j : J) (xs : List (Row J)) :
    (project j xs).length = xs.length + xs.length * xs.length := by
  simp [project, stage_length]

private theorem rows_step (n : ℕ) (j : J) (xs : List (Row J)) :
    rowsBound n (project j xs).length ≤ rowsBound (n+1) xs.length := by
  rw [rowsBound, rowsBound, project_length, pow_succ, mul_comm (2^n) 2, pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith) _

private theorem rows_ge (n m : ℕ) : m ≤ rowsBound n m :=
  (Nat.le_succ _).trans (Nat.le_self_pow (by positivity) _)

private theorem cell_bound {B : ℕ} (j : J) (xs : List (Row J))
    (h : ∀ a ∈ xs, ∀ k, (a k).natAbs < 2 ^ B)
    (r : Option J → Counted ℤ) (hr : r ∈ stage j xs) (k : Option J) :
    (r k).value.natAbs < 2 ^ (B+B+1) ∧ (r k).largest < 2 ^ (B+B+1) := by
  simp only [stage, List.mem_append, List.mem_map, List.mem_flatMap] at hr
  rcases hr with ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
  · have hk : (a k).natAbs < 2 ^ (B+B+1) :=
      (h a ha k).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp only [keep]
    split_ifs
    · exact ⟨hk, hk⟩
    · simp
  · have prod (x y : ℤ) (hx : x.natAbs < 2^B) (hy : y.natAbs < 2^B) :
        (x * y).natAbs < 2^B * 2^B := by
      rw [Int.natAbs_mul]
      exact (Nat.mul_le_mul_right _ hx.le).trans_lt
        (Nat.mul_lt_mul_of_pos_left hy (by positivity))
    have hp := prod _ _ (h a ha (some j)) (h b hb k)
    have hq := prod _ _ (h b hb (some j)) (h a ha k)
    have hd : (a (some j) * b k - b (some j) * a k).natAbs ≤
        (a (some j) * b k).natAbs + (b (some j) * a k).natAbs := by
      simpa [sub_eq_add_neg] using Int.natAbs_add_le (a (some j) * b k) (-(b (some j) * a k))
    rw [pow_succ, pow_add]
    simp only [combine, max_lt_iff]
    split_ifs <;> omega

variable [Fintype J]

private theorem ops_le (j : J) (xs : List (Row J)) :
    ((stage j xs).map fun r => ∑ k, (r k).steps).sum ≤
      6 * (Fintype.card J + 1) * (project j xs).length := by
  have aux (tab : List (Option J → Counted ℤ)) (h : ∀ r ∈ tab, ∀ k, (r k).steps ≤ 6) :
      (tab.map fun r => ∑ k, (r k).steps).sum ≤ 6 * (Fintype.card J + 1) * tab.length := by
    induction tab with
    | nil => simp
    | cons r tab ih =>
      have hc : ∑ k, (r k).steps ≤ ∑ _ : Option J, (6 : ℕ) :=
        Finset.sum_le_sum fun k _ => h r List.mem_cons_self k
      have ht := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, smul_eq_mul] at hc
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [Nat.mul_succ, Nat.add_comm]
      exact Nat.add_le_add ht (by simpa only [Nat.mul_comm] using hc)
  rw [project, List.length_map]
  apply aux
  intro r hr k
  simp only [stage, List.mem_append, List.mem_map, List.mem_flatMap] at hr
  rcases hr with ⟨a, _, rfl⟩ | ⟨a, _, b, _, rfl⟩
  · exact show 2 ≤ 6 by decide
  · exact le_rfl

/-- Total number of integer operations and comparisons, including the final tests. -/
theorem steps_le (js : List J) (xs : List (Row J)) :
    (eliminateRows js xs).steps ≤
      (6 * (Fintype.card J + 1) * js.length + 1) * rowsBound js.length xs.length := by
  induction js generalizing xs with
  | nil => simp [eliminateRows, rowsBound]
  | cons j js ih =>
    have hr := rows_step js.length j xs
    have h₁ := (ops_le j xs).trans (Nat.mul_le_mul_left _ ((rows_ge _ _).trans hr))
    have h₂ := (ih (project j xs)).trans (Nat.mul_le_mul_left _ hr)
    rw [eliminateRows, List.length_cons]
    exact (Nat.add_le_add h₁ h₂).trans (by ring_nf; exact le_rfl)

private theorem peak_lt {n : ℕ} (tab : List (Option J → Counted ℤ))
    (h : ∀ r ∈ tab, ∀ k, (r k).largest < 2^n) :
    (tab.map fun r => Finset.univ.sup fun k => (r k).largest).foldr max 0 < 2^n := by
  induction tab with
  | nil => simp
  | cons r tab ih =>
    simp only [List.map_cons, List.foldr_cons, max_lt_iff]
    exact ⟨(Finset.sup_lt_iff (show (⊥ : ℕ) < 2^n from Nat.pow_pos (by decide))).mpr
        (fun k _ => h r List.mem_cons_self k),
      ih (fun s hs => h s (List.mem_cons_of_mem _ hs))⟩

/-- In each step, an input magnitude of fewer than `2^B` allows both intermediate
products and the subtraction result to be stored with at most `2*B+1` magnitude bits. -/
theorem run_size (js : List J) (xs : List (Row J)) {B : ℕ}
    (h : ∀ a ∈ xs, ∀ k, (a k).natAbs < 2 ^ B) :
    (eliminateRows js xs).largest.size ≤ (B+1) * 2 ^ js.length := by
  induction js generalizing xs B with
  | nil => simp [eliminateRows]
  | cons j js ih =>
    have bound := cell_bound j xs h
    have hp := peak_lt (n := B+B+1) (stage j xs) (fun r hr k => (bound r hr k).2)
    have ht := ih (project j xs) (B := B+B+1) (by
      intro a ha k
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
      exact (bound r hr k).1)
    have eq : (B+1) * 2 ^ (js.length+1) = (B+B+1+1) * 2 ^ js.length := by
      rw [pow_succ]
      ring
    rw [eliminateRows, List.length_cons, eq, Nat.size_le]
    refine max_lt_iff.mpr ⟨hp.trans_le (Nat.pow_le_pow_right (by decide) ?_), Nat.size_le.mp ht⟩
    have he : 0 < 2^js.length := by positivity
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ he)

end WhichStep.Replay.StateElimination
