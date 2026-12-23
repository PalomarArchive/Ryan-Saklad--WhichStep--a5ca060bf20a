module

public import WhichStep.Replay.FewTimeSearchStatement

/-! # Integer leaf removal agrees with real leaf removal -/

@[expose] public section

namespace WhichStep.Replay.CouplingSearch

open scoped Finset

variable {V : Type} [Fintype V] [DecidableEq V] {D : ℕ}

omit [Fintype V] in
private theorem scale_deduct (p : V → ℕ) (i : V) {w : ℕ} (hw : w ≤ p i) :
    (fun x => (deduct p i w x : ℝ) / D) =
      remove (fun x => (p x : ℝ) / D) i ((w : ℝ) / D) := by
  funext x
  by_cases h : x = i
  · subst x
    simp [deduct, remove, Nat.cast_sub hw, sub_div]
  · simp [deduct, remove, h]

omit [Fintype V] in
private theorem scale_restore (J : V → V → ℕ) (c : V × V) (w : ℕ) :
    (fun i j => (restore c w J i j : ℝ) / D) =
      (fun i j => (J i j : ℝ) / D) + point c ((w : ℝ) / D) := by
  funext i j
  by_cases h : (i,j) = c <;> simp [restore, point, h, add_div]

theorem integerPeel_map (r : ℕ) (S : Finset (V × V)) (p q : V → ℕ) (D : ℕ) :
    (integerPeel r S p q).value.map (fun J i j => (J i j : ℝ) / D) =
      peel r S (fun i => (p i : ℝ) / D) (fun j => (q j : ℝ) / D) := by
  induction r generalizing S p q with
  | zero => simp [integerPeel, peel, funext_iff]
  | succ r ih =>
    cases h : leaf S with
    | none => simp [integerPeel, peel, h]
    | some c =>
      let w := min (p c.1) (q c.2)
      have hw : min ((p c.1 : ℝ) / D) ((q c.2 : ℝ) / D) = (w : ℝ) / D := by
        unfold w
        rw [Nat.cast_min]
        have hm : Monotone (fun x : ℝ => x / D) := fun _ _ h =>
          div_le_div_of_nonneg_right h (Nat.cast_nonneg D)
        exact hm.map_min.symm
      simp only [integerPeel, peel, h, hw]
      rw [← scale_deduct p c.1 (w := w) (min_le_left _ _),
        ← scale_deduct q c.2 (w := w) (min_le_right _ _), ← ih]
      simp only [Option.map_map]
      congr 1
      funext J
      exact scale_restore J c w

omit [DecidableEq V] in
private theorem scale_eq (hD : 0 < D) (f : V → ℕ) (n : ℕ) :
    (∑ j, (f j : ℝ) / D) = (n : ℝ) / D ↔ ∑ j, f j = n := by
  rw [← Finset.sum_div, div_left_inj₀ (by exact_mod_cast hD.ne' : (D : ℝ) ≠ 0)]
  norm_cast

theorem integerTrial_image (p q : V → ℕ) (S : Finset (V × V)) (hD : 0 < D) :
    (integerTrial p q S).value.image (fun J i j => (J i j : ℝ) / D) =
      candidate (fun i => (p i : ℝ) / D) (fun j => (q j : ℝ) / D) S := by
  simp only [integerTrial, candidate]
  rw [← integerPeel_map]
  cases h : (integerPeel #S S p q).value with
  | none => simp
  | some J =>
    have nz : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    have nn (x y : V) : 0 ≤ (J x y : ℝ) / D := by positivity
    simp only [Option.map_some, nn, implies_true, true_and, scale_eq hD, div_eq_zero_iff,
      nz, or_false, Nat.cast_eq_zero]
    split_ifs <;> simp

omit [DecidableEq V] in
theorem cells_eq (p q : V → ℕ) (hD : 0 < D) : (cells p q).powerset =
    supports (fun x => (p x : ℝ) / D) (fun y => (q y : ℝ) / D) := by
  simp [cells, supports, lt_div_iff₀ (Nat.cast_pos.mpr hD : (0 : ℝ) < D)]

/-- The integer result agrees with the real search for every pair of integer
margins, even if their totals are different. -/
theorem integerEnumeration_image (p q : V → ℕ) (hD : 0 < D) :
    (integerEnumeration p q).value.image (fun J i j => (J i j : ℝ) / D) =
      couplingSearch (fun x => (p x : ℝ) / D) (fun y => (q y : ℝ) / D) := by
  unfold integerEnumeration couplingSearch
  simp only [Finset.biUnion_image, integerTrial_image p q _ hD, cells_eq p q hD]

end WhichStep.Replay.CouplingSearch
