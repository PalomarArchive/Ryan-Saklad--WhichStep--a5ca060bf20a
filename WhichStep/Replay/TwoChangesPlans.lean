module

public import WhichStep.Replay.RescueProgramCount
public import WhichStep.Replay.TwoChangesTables

/-! # Two changes in one run: plans and the program

A run is replayed twice on its own noise, each time with one changed token. The least and the
greatest probability, given the run, that the first replay fails and the second succeeds are the two
ends of the means under laws of answer tables below the bounds of the replays
(`pairBlameValues_eq_tableValues`). So the results on plans for such bounds apply.

* `plansGiveTheReplayRange`: finitely many plans give both ends up to `4 * m / M`.
* `euclidGcd_value`, `euclidGcd_steps_le`: Euclid's algorithm, and its number of divisions.
* `replayTree_value`: the program computes the right tables for the two replays.
* `replayEndsCorrect`: the program `replayEnds` finds both ends up to this error.
* `replayEndsCount`: the number of steps of the program, and the length of its numbers.
-/

@[expose] public section

namespace WhichStep.Replay

open Set Counted
open Basic.Sequence (TokenKernel before)

universe u

/-! ### Plans -/

section Plans

variable {V : Type u} [Fintype V] [DecidableEq V] {T : ℕ} {s : Fin T → V} {t t' : Fin T} {a a' : V}
  {K : TokenKernel V} {q : ℕ → ℕ} {g : List V → ℝ} {η : ℝ} {l : ℕ}

/-- For the first replay the bounds of both replays together are its own bounds. -/
theorem follows_first_replay_iff {x : Plan q l} :
    Follows q (twoReplayBounds K s t a t' a') g η l (replayStart s t t a) x ↔
      Follows q (replayBounds K s t a) g η l (replayStart s t t a) x := by
  have same {w : List V} (hw : replayStart s t t a <+: w) (b : V) :
      twoReplayBounds K s t a t' a' w b = replayBounds K s t a w b := ite_eq_left hw
  exact ⟨fun h => h.mono fun w hw _ b => (same hw b).le,
    fun h => h.mono fun w hw _ b => (same hw b).ge⟩

/-- For the second replay the bounds of both replays together are its own bounds. -/
theorem follows_second_replay_iff (ha : a ≠ s t) (ne : (t, a) ≠ (t', a')) {x : Plan q l} :
    Follows q (twoReplayBounds K s t a t' a') g η l (replayStart s t t' a') x ↔
      Follows q (replayBounds K s t' a') g η l (replayStart s t t' a') x := by
  have same {w : List V} (hw : replayStart s t t' a' <+: w) (b : V) :
      twoReplayBounds K s t a t' a' w b = replayBounds K s t' a' w b :=
    ite_eq_right fun h => replayStart_ne ha ne
      ((List.prefix_of_prefix_length_le h hw (by simp)).eq_of_length (by simp))
  exact ⟨fun h => h.mono fun w hw _ b => (same hw b).le,
    fun h => h.mono fun w hw _ b => (same hw b).ge⟩

end Plans

/-- **Plans give both ends for two changes in one run**, up to `4 * m / M`. -/
theorem plansGiveTheReplayRange : PlansGiveTheReplayRange := by
  intro m M hM V _ _ K hK g hg T s pos t t' a a' ha ha' ne le hm A A' hA hA2 hA' hA2'
  rw [pairBlameValues_eq_tableValues hK pos ha ha' ne le hm]
  exact exists_ends_near_plans m hM (twoReplayBounds_nonneg fun h => (hK h).nonneg)
    (one_le_sum_twoReplayBounds hK pos) hg (by simp) (replayStart_ne ha ne)
    (fun x hx => hA (follows_first_replay_iff.mp hx))
    (fun x hx => follows_first_replay_iff.mpr (hA2 hx))
    (fun x hx => hA' ((follows_second_replay_iff ha ne).mp hx))
    (fun x hx => (follows_second_replay_iff ha ne).mpr (hA2' hx))

/-! ### Quotients of fractions -/

section Quotients

/-- Euclid's algorithm finds the greatest common divisor. -/
theorem euclidGcd_value (a b : ℕ) : (euclidGcd a b).value = Nat.gcd a b := by
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    rw [euclidGcd]
    split
    · next h => simp [h]
    · next h =>
      rw [bind_value, ih _ (Nat.mod_lt _ (Nat.pos_of_ne_zero h)), ← Nat.gcd_rec]

/-- Euclid's algorithm takes at most two divisions for each binary digit of the first number, since
two divisions make this number less than half as large. -/
theorem euclidGcd_steps_le (a b : ℕ) : (euclidGcd a b).steps ≤ 2 * a.size + 1 := by
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    rw [euclidGcd]
    split
    · exact Nat.le_add_left _ _
    · next h =>
      have a0 := Nat.pos_of_ne_zero h
      have lt : b % a < a := Nat.mod_lt _ a0
      rw [bind_steps, number_steps, euclidGcd]
      split
      · have := Nat.size_pos.mpr a0
        rw [look_steps]
        omega
      · next h' =>
        have r0 := Nat.pos_of_ne_zero h'
        have lt' : a % (b % a) < b % a := Nat.mod_lt _ r0
        have half : 2 * (a % (b % a)) < a := by
          have parts := Nat.mod_add_div a (b % a)
          have := Nat.le_mul_of_pos_right (b % a) (Nat.div_pos lt.le r0)
          omega
        have digits : (a % (b % a)).size ≤ a.size - 1 := by
          rw [Nat.size_le]
          have top := Nat.lt_size_self a
          have split : 2 ^ a.size = 2 * 2 ^ (a.size - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel (Nat.size_pos.mpr a0)]
          omega
        have := Nat.size_pos.mpr a0
        have := ih _ (lt'.trans lt) (b % a)
        rw [bind_steps, number_steps]
        omega

/-- Euclid's algorithm writes down no number that is larger than the first one. -/
theorem euclidGcd_largest_le (a b : ℕ) : (euclidGcd a b).largest ≤ a := by
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    rw [euclidGcd]
    split
    · exact Nat.zero_le _
    · next h =>
      have lt := Nat.mod_lt b (Nat.pos_of_ne_zero h)
      exact max_le lt.le ((ih _ lt a).trans lt.le)

/-- The quotient of two fractions that are not negative, cut at `1`. -/
theorem cutQuotient_value {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (cutQuotient x y).value = min 1 (x / y) := by
  set a := x.num.toNat * y.den with ha
  set b := x.den * y.num.toNat with hb
  have value : (cutQuotient x y).value =
      ((min a b / (euclidGcd (min a b) b).value : ℕ) : ℚ) /
        ((b / (euclidGcd (min a b) b).value : ℕ) : ℚ) := rfl
  have numx : ((x.num.toNat : ℕ) : ℚ) = x.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx)
  have numy : ((y.num.toNat : ℕ) : ℚ) = y.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hy)
  have quotient : (a : ℚ) / b = x / y := by
    rw [ha, hb, Nat.cast_mul, Nat.cast_mul, numx, numy, ← div_div_div_eq, Rat.num_div_den,
      Rat.num_div_den]
  rw [value, euclidGcd_value, Nat.cast_div_div_div_cancel_right (Nat.gcd_dvd_right _ _)
    (Nat.gcd_dvd_left _ _), Nat.cast_min, ← min_div_div_right (Nat.cast_nonneg b), quotient]
  rcases Nat.eq_zero_or_pos b with zero | pos
  · have : x / y = 0 := by rw [← quotient, zero, Nat.cast_zero, div_zero]
    simp [zero, this]
  · rw [div_self (by exact_mod_cast pos.ne'), min_comm]

/-- The length of a product of two numbers that are at most `D`. -/
theorem size_mul_self_le (D : ℕ) : (D * D).size ≤ 2 * D.size := by
  rw [Nat.size_le, two_mul, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self D) (Nat.lt_size_self D)

variable {x y : ℚ} {D : ℕ}

/-- The steps for the quotient of two fractions with numerators and denominators up to `D`. -/
theorem cutQuotient_steps_le (hx : x.num.toNat ≤ D) (hy : y.den ≤ D) :
    (cutQuotient x y).steps ≤ 8 + 4 * D.size := by
  have steps : (cutQuotient x y).steps = 1 + (1 + (1 + (1 + (1 +
      ((euclidGcd (min (x.num.toNat * y.den) (x.den * y.num.toNat)) (x.den * y.num.toNat)).steps +
        (1 + (1 + 0))))))) := rfl
  have gcd := euclidGcd_steps_le (min (x.num.toNat * y.den) (x.den * y.num.toNat))
    (x.den * y.num.toNat)
  have digits := (Nat.size_le_size ((min_le_left _ (x.den * y.num.toNat)).trans
    (Nat.mul_le_mul hx hy))).trans (size_mul_self_le D)
  omega

/-- The numbers for the quotient of two fractions with numerators and denominators up to `D`. -/
theorem cutQuotient_largest_le (hx : x.num.toNat ≤ D ∧ x.den ≤ D)
    (hy : y.num.toNat ≤ D ∧ y.den ≤ D) : (cutQuotient x y).largest ≤ D * D := by
  have a := Nat.mul_le_mul hx.1 hy.2
  have b := Nat.mul_le_mul hx.2 hy.1
  have c := (min_le_left (x.num.toNat * y.den) (x.den * y.num.toNat)).trans a
  exact max_le (Nat.zero_le _) (max_le (Nat.zero_le _) (max_le a (max_le b (max_le c
    (max_le ((euclidGcd_largest_le _ _).trans c) (max_le ((Nat.div_le_self _ _).trans c)
      (max_le ((Nat.div_le_self _ _).trans b) (Nat.zero_le _))))))))

/-- The numerator and the denominator of a quotient of two fractions are at most `D * D`, if those
of the two fractions are at most `D`. -/
theorem num_den_div_le {x y : ℚ} {D : ℕ} (hx : 0 ≤ x ∧ x.num.toNat ≤ D ∧ x.den ≤ D)
    (hy : 0 ≤ y ∧ y.num.toNat ≤ D ∧ y.den ≤ D) :
    (x / y).num.toNat ≤ D * D ∧ (x / y).den ≤ D * D := by
  have D0 : 1 ≤ D := x.den_pos.trans_le hx.2.2
  have numx : 0 ≤ x.num := Rat.num_nonneg.mpr hx.1
  have numy : 0 ≤ y.num := Rat.num_nonneg.mpr hy.1
  rcases eq_or_ne y 0 with rfl | y0
  · simpa using D0
  rcases eq_or_ne x 0 with rfl | x0
  · simpa using D0
  have numx' : 0 < x.num := lt_of_le_of_ne numx (Rat.num_ne_zero.mpr x0).symm
  have numy' : 0 < y.num := lt_of_le_of_ne numy (Rat.num_ne_zero.mpr y0).symm
  have denx : (0 : ℤ) < x.den := by exact_mod_cast x.den_pos
  have deny : (0 : ℤ) < y.den := by exact_mod_cast y.den_pos
  have hxn : x.num ≤ D := by have := hx.2.1; omega
  have hyn : y.num ≤ D := by have := hy.2.1; omega
  have hxd : (x.den : ℤ) ≤ D := by exact_mod_cast hx.2.2
  have hyd : (y.den : ℤ) ≤ D := by exact_mod_cast hy.2.2
  rw [Rat.div_def']
  constructor
  · have le := (Int.le_of_dvd (mul_pos numx' deny)
      (Rat.num_dvd (x.num * y.den) (mul_pos denx numy').ne')).trans
        (mul_le_mul hxn hyd deny.le (by positivity))
    rw [Int.toNat_le]
    exact_mod_cast le
  · have le := (Int.le_of_dvd (mul_pos denx numy') (Rat.den_dvd (x.num * y.den)
      (x.den * y.num))).trans (mul_le_mul hxd hyn numy (by positivity))
    exact_mod_cast le

end Quotients

/-! ### The tables of a replay -/

section Tables

variable {n T D : ℕ} {K : List (Fin n) → Fin n → ℚ} {g : List (Fin n) → Bool} {s : Fin T → Fin n}
  {t t' : Fin T} {a a' : Fin n}

/-- The numbers that the program finds are the bounds on the next token. -/
theorem replayEntry_value (nonneg : ∀ h b, 0 ≤ K h b) (h : List (Fin n)) (b : Fin n) :
    (replayEntry K s t a h b).value = replayBounds K s t a h b := by
  unfold replayEntry replayBounds
  simp only [bind_value]
  split
  · rfl
  · split
    · rfl
    · split
      · exact cutQuotient_value (nonneg _ _) (nonneg _ _)
      · rfl

/-- The tables that the program fills are the tables of the bounds. -/
theorem replayTree_value (nonneg : ∀ h b, 0 ≤ K h b) (l : ℕ) (h : List (Fin n)) :
    (replayTree K g s t a l h).value = historyTree (replayBounds K s t a) g l h := by
  induction l generalizing h with
  | zero => rfl
  | succ l ih =>
    funext b
    exact Prod.ext (replayEntry_value nonneg h b) (ih (h ++ [b]))

/-- The program for two changes returns what `rescueEnds` returns for the tables of the bounds. -/
theorem replayEnds_value (nonneg : ∀ h b, 0 ≤ K h b) (m M : ℕ) :
    (replayEnds m M K g s t a t' a').value =
      (rescueEnds m M (historyTree (replayBounds K s t a) g m (replayStart s t t a))
        (historyTree (replayBounds K s t' a') g m (replayStart s t t' a'))).value := by
  rw [← replayTree_value nonneg, ← replayTree_value nonneg]
  rfl

/-- The numbers in the tables of a replay are at most `D * D`, if those of the kernel are at most
`D`. -/
theorem numbersAtMost_replayBounds (small : ∀ h b, 0 ≤ K h b ∧ (K h b).num.toNat ≤ D ∧
    (K h b).den ≤ D) (l : ℕ) (h : List (Fin n)) :
    HistoryTree.NumbersAtMost (D * D) l (historyTree (replayBounds K s t a) g l h) := by
  have entry (h : List (Fin n)) (b : Fin n) :
      (replayBounds K s t a h b).num.toNat ≤ D * D ∧ (replayBounds K s t a h b).den ≤ D * D := by
    have D0 : 1 ≤ D := (K h b).den_pos.trans_le (small h b).2.2
    have D1 : D ≤ D * D := Nat.le_mul_of_pos_left D D0
    have one : (1 : ℚ).num.toNat ≤ D * D ∧ (1 : ℚ).den ≤ D * D := by simpa using D0
    have zero : (0 : ℚ).num.toNat ≤ D * D ∧ (0 : ℚ).den ≤ D * D := by simpa using D0
    unfold replayBounds
    split
    · split
      · exact one
      · exact zero
    · split
      · split
        · exact one
        · exact zero
      · split
        · rcases min_choice (1 : ℚ) (K h b / K (before [] s ⟨h.length, ‹_›⟩) (s ⟨h.length, ‹_›⟩))
            with eq | eq
          · rw [eq]
            exact one
          · rw [eq]
            exact num_den_div_le (small _ _) (small _ _)
        · exact ⟨(small h b).2.1.trans D1, (small h b).2.2.trans D1⟩
  induction l generalizing h with
  | zero => exact trivial
  | succ l ih => exact fun b => ⟨(entry h b).1, (entry h b).2, ih _⟩

/-- The steps for one number of the tables. -/
theorem replayEntry_steps_le (small : ∀ h b, (K h b).num.toNat ≤ D ∧ (K h b).den ≤ D)
    (h : List (Fin n)) (b : Fin n) : (replayEntry K s t a h b).steps ≤ 11 + 4 * D.size := by
  unfold replayEntry
  simp only [bind_steps, look_steps]
  split
  · rw [look_steps]
    omega
  · split
    · rw [look_steps]
      omega
    · split
      · have := cutQuotient_steps_le (small h b).1
          (small (before [] s ⟨h.length, ‹_›⟩) (s ⟨h.length, ‹_›⟩)).2
        omega
      · rw [look_steps]
        omega

/-- The steps for all numbers of the tables. -/
theorem replayTree_steps_le {W : ℕ} (entry : ∀ h b, (replayEntry K s t a h b).steps ≤ W) (l : ℕ)
    (h : List (Fin n)) :
    (replayTree K g s t a l h).steps + (W + 1) ≤ (W + 2) * (n + 1) ^ l := by
  induction l generalizing h with
  | zero =>
    have : (replayTree K g s t a 0 h).steps = 1 := rfl
    rw [this, pow_zero]
    omega
  | succ l ih =>
    have steps : (replayTree K g s t a (l + 1) h).steps = ∑ b : Fin n,
        ((replayEntry K s t a h b).steps + ((replayTree K g s t a l (h ++ [b])).steps + 0) + 1) :=
      rfl
    have sum : (replayTree K g s t a (l + 1) h).steps ≤ n * ((W + 2) * (n + 1) ^ l) := by
      rw [steps]
      calc _ ≤ ∑ _b : Fin n, (W + 2) * (n + 1) ^ l := Finset.sum_le_sum fun b _ => by
            have := entry h b
            have := ih (h ++ [b])
            omega
        _ = _ := by simp
    have pos : W + 2 ≤ (W + 2) * (n + 1) ^ l := Nat.le_mul_of_pos_right _ (by positivity)
    calc _ ≤ n * ((W + 2) * (n + 1) ^ l) + (W + 2) * (n + 1) ^ l := by omega
      _ = _ := by ring

/-- The numbers written down for one number of the tables. -/
theorem replayEntry_largest_le (small : ∀ h b, (K h b).num.toNat ≤ D ∧ (K h b).den ≤ D)
    (h : List (Fin n)) (b : Fin n) : (replayEntry K s t a h b).largest ≤ D * D := by
  unfold replayEntry
  refine max_le (Nat.zero_le _) (max_le (Nat.zero_le _) (max_le (Nat.zero_le _) ?_))
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · split
      · exact cutQuotient_largest_le (small _ _) (small _ _)
      · exact Nat.zero_le _

/-- The numbers written down for the tables. -/
theorem replayTree_largest_le {B : ℕ} (tokens : n ≤ B)
    (entry : ∀ h b, (replayEntry K s t a h b).largest ≤ B) (l : ℕ) (h : List (Fin n)) :
    (replayTree K g s t a l h).largest ≤ B := by
  induction l generalizing h with
  | zero => exact Nat.zero_le _
  | succ l ih =>
    exact table_largest_le ((Fintype.card_fin n).trans_le tokens) fun b =>
      max_le (entry h b) (max_le (ih _) (Nat.zero_le _))

/-- The bounds of a rational kernel are the bounds of the same kernel with real numbers. -/
theorem cast_replayBounds (K : List (Fin n) → Fin n → ℚ) (h : List (Fin n)) (b : Fin n) :
    ((replayBounds K s t a h b : ℚ) : ℝ) = replayBounds (fun h b => (K h b : ℝ)) s t a h b := by
  unfold replayBounds
  split_ifs <;> simp

end Tables

/-! ### The program -/

/-- **The program finds both ends for two changes in one run**, up to `4 * m / M`. -/
theorem replayEndsCorrect : ReplayEndsCorrect := by
  intro m M hM n K hK g T s pos t t' a a' ha ha' ne le hm
  have n0 : 0 < n := Fin.pos_iff_nonempty.mpr (hK []).nonempty
  have places := draws_succ_pos m (by omega : 0 < M)
  have nonneg (h : List (Fin n)) (b : Fin n) : 0 ≤ K h b := by
    have low : (0 : ℝ) ≤ (K h b : ℝ) := (hK h).nonneg b
    exact_mod_cast low
  have pos' (r : Fin T) : (0 : ℝ) < (K (before [] s r) (s r) : ℝ) := by exact_mod_cast pos r
  have bounds (t : Fin T) (a : Fin n) (h : List (Fin n)) (b : Fin n) :
      replayBounds K s t a h b ∈ Icc (0 : ℚ) 1 := by
    have low := replayBounds_nonneg (s := s) (t := t) (a := a) (fun h => (hK h).nonneg) h b
    have high := replayBounds_le_one (s := s) (t := t) (a := a) (fun h => (hK h).le_one) h b
    rw [← cast_replayBounds] at low high
    exact ⟨by exact_mod_cast low, by exact_mod_cast high⟩
  have accepted (t : Fin T) (a : Fin n) (h : List (Fin n)) (x : Plan (draws m M) m) :=
    acceptedPlansCorrect places (by omega : 0 < M) n0 (bounds t a) g m h x
  simp only [cast_replayBounds] at accepted
  obtain ⟨low, high, least, greatest, isLow, isHigh, isLeast, isGreatest, close, close'⟩ :=
    plansGiveTheReplayRange m M hM hK (g := fun h => if g h then 1 else 0)
      (fun h => by cases g h <;> simp) s pos' t t' a a' ha ha' ne le hm
      {x | (acceptedPlans (draws m M) M m
        (historyTree (replayBounds K s t a) g m (replayStart s t t a))).value x = true}
      {x | (acceptedPlans (draws m M) M m
        (historyTree (replayBounds K s t' a') g m (replayStart s t t' a'))).value x = true}
      (fun x hx => (accepted _ _ _ x).1 hx) (fun x hx => (accepted _ _ _ x).2 hx)
      (fun x hx => (accepted _ _ _ x).1 hx) (fun x hx => (accepted _ _ _ x).2 hx)
  have nonempty := (⟨least, isLeast.1⟩ : Set.Nonempty _)
  refine ⟨low, high, isLow, isHigh, ?_, ?_⟩
  · rw [replayEnds_value nonneg, rescueEnds_value,
      (isLeast_fold_planHits places nonempty).unique isLeast]
    exact close
  · rw [replayEnds_value nonneg, rescueEnds_value,
      (isGreatest_sup_planHits places nonempty).unique isGreatest]
    exact close'

/-- **The number of steps for two changes in one run**, and the length of the numbers. -/
theorem replayEndsCount : ReplayEndsCount := by
  intro m M hM n D K small g T s t t' a a'
  have D0 : 1 ≤ D := (K [] (s t)).den_pos.trans_le (small [] (s t)).2.2
  have small' (h : List (Fin n)) (b : Fin n) := (small h b).2
  have numbers (t : Fin T) (a : Fin n) (h : List (Fin n)) :
      HistoryTree.NumbersAtMost (D * D) m (replayTree K g s t a m h).value := by
    rw [replayTree_value fun h b => (small h b).1]
    exact numbersAtMost_replayBounds small m h
  obtain ⟨steps, digits⟩ := rescueEndsCount m M hM (Nat.mul_pos D0 D0) _ _
    (numbers t a (replayStart s t t a)) (numbers t' a' (replayStart s t t' a'))
  constructor
  · have total : (replayEnds m M K g s t a t' a').steps =
        (replayTree K g s t a m (replayStart s t t a)).steps +
          ((replayTree K g s t' a' m (replayStart s t t' a')).steps +
            (rescueEnds m M (replayTree K g s t a m (replayStart s t t a)).value
              (replayTree K g s t' a' m (replayStart s t t' a')).value).steps) := rfl
    have one := replayTree_steps_le (g := g)
      (replayEntry_steps_le (s := s) (t := t) (a := a) small') m (replayStart s t t a)
    have two := replayTree_steps_le (g := g)
      (replayEntry_steps_le (s := s) (t := t') (a := a') small') m (replayStart s t t' a')
    have parts : (26 + 8 * D.size) * (n + 1) ^ m = (11 + 4 * D.size + 2) * (n + 1) ^ m +
        (11 + 4 * D.size + 2) * (n + 1) ^ m := by ring
    omega
  · have tables (t : Fin T) (a : Fin n) (h : List (Fin n)) :
        (replayTree K g s t a m h).largest ≤ max (D * D) n :=
      replayTree_largest_le (le_max_right _ _)
        (fun h b => (replayEntry_largest_le small' h b).trans (le_max_left _ _)) m h
    have tokens : (n + 1).size ≤ planCount (draws m M) (m - 1) * (n + 1).size :=
      Nat.le_mul_of_pos_left _ (planCount_pos _ _)
    have bound : max (D * D) n < 2 ^ (2 * D.size +
        planCount (draws m M) (m - 1) * (n + 1).size + (stepFactor m M).size) :=
      max_lt (Nat.size_le.mp ((size_mul_self_le D).trans (by omega)))
        (Nat.size_le.mp ((Nat.size_le_size (Nat.le_add_right n 1)).trans (by omega)))
    rw [Nat.size_le]
    exact max_lt ((tables _ _ _).trans_lt bound) (max_lt ((tables _ _ _).trans_lt bound)
      (Nat.size_le.mp (digits.trans (by have := size_mul_self_le D; omega))))

end WhichStep.Replay
