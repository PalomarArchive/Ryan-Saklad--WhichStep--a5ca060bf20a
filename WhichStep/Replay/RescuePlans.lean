module

public import WhichStep.Replay.RescuePlansStatement
public import WhichStep.Replay.TwoWorldsShort

/-! # From plans to laws of answer tables

Two histories can follow two plans up to `η` at every step. Then under some laws of answer tables
the first run fails and the second succeeds with a probability that differs from the cost of the two
plans by at most `2 * m * η`, where `m` is the number of steps that are left.

* `IsBelow`: laws of answer tables in which every answer `b` to a history `h` has at most the
  probability `k h b`.
* `exists_rows_of_cover`: one step for one history. A place of the plan is drawn, and the next token
  gets a law for every place, such that the token leads to the plan at this place except with
  probability `η`.
* `placeTable`: one step for all histories. All of them read the same place and draw their answers
  independently after that.
* `exists_tables_of_follows`: all steps for all histories that have a plan.
* `exists_tables_near_planCost`: the statement for two histories.
-/

@[expose] public section

namespace WhichStep.Replay

open Set
open Basic.Probability (IsProbVec IsRowStochastic isProbVec_pushMass isProbVec_tensor pushMass
  pushMass_eval_tensor_of_normalized pushMass_integral tensor)
open Basic.Sequence (TokenKernel)
open Basic.Compatibility (pairMass)
open scoped Finset

universe u

/-! ### One step for one history -/

section Rows

variable {V X : Type*} [Fintype V] [Fintype X] [DecidableEq X]

/-- **One place, then one token.** The next token may have every law below `k`, some tokens have a
plan `β b`, and the list `a` has `n` places. For each plan `x` take the smaller of two numbers: the
bound on the tokens with the plan `x`, and the share of the places with the plan `x`. If these
numbers have a sum of at least `1 - η`, then every place `j` can be given a law `R j` of the next
token with two properties. If the place is drawn first, all places equally likely, then the token
has a law below `k`. And the token has the plan at the drawn place with probability at least
`1 - η`. -/
theorem exists_rows_of_cover {n : ℕ} (hn : 0 < n) {k : V → ℝ} (nonneg : ∀ b, 0 ≤ k b)
    (mass : 1 ≤ ∑ b, k b) (β : V → Option X) (a : Fin n → X) {η : ℝ}
    (cover : 1 - η ≤ ∑ x, min (∑ b with β b = some x, k b) ((#{j | a j = x} : ℝ) / n)) :
    ∃ R : Fin n → V → ℝ, IsRowStochastic R ∧ (∀ b, (∑ j, R j b) / n ≤ k b) ∧
      1 - η ≤ (∑ j, ∑ b with β b = some (a j), R j b) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let κ (x : X) : ℝ := ∑ b with β b = some x, k b
  let N (x : X) : ℝ := #{j | a j = x}
  have κ0 (x : X) : 0 ≤ κ x := Finset.sum_nonneg fun b _ => nonneg b
  have N0 (x : X) : 0 ≤ N x := Nat.cast_nonneg _
  let w (x : X) : ℝ := min 1 (N x / n / κ x) / N x
  have w0 (x : X) : 0 ≤ w x :=
    div_nonneg (le_min zero_le_one (div_nonneg (div_nonneg (N0 x) hn'.le) (κ0 x))) (N0 x)
  have spent (x : X) : N x * w x ≤ 1 := by
    rcases (N0 x).eq_or_lt with h | h
    · rw [← h, zero_mul]
      exact zero_le_one
    · rw [mul_div_cancel₀ _ h.ne']
      exact min_le_left _ _
  have covered (x : X) : N x * (κ x * w x) = min (κ x) (N x / n) := by
    rcases (N0 x).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_div, min_eq_right (κ0 x)]
    · rw [mul_left_comm, mul_div_cancel₀ _ h.ne', mul_min_of_nonneg _ _ (κ0 x), mul_one]
      rcases (κ0 x).eq_or_lt with h' | h'
      · rw [← h', zero_mul, min_eq_left le_rfl, min_eq_left (div_nonneg h.le hn'.le)]
      · rw [mul_div_cancel₀ _ h'.ne']
  have room (j : Fin n) : κ (a j) * w (a j) ≤ 1 / n := by
    have pos : 0 < N (a j) := by
      simp only [N]
      exact_mod_cast Finset.card_pos.mpr ⟨j, by simp⟩
    have key := (covered (a j)).trans_le (min_le_right _ _)
    rw [← mul_one_div] at key
    exact le_of_mul_le_mul_left key pos
  let J (j : Fin n) (b : V) : ℝ := if β b = some (a j) then k b * w (a j) else 0
  have J0 (j : Fin n) (b : V) : 0 ≤ J j b := by
    simp only [J]
    split
    · exact mul_nonneg (nonneg b) (w0 _)
    · exact le_rfl
  have row (j : Fin n) : ∑ b, J j b = κ (a j) * w (a j) := by
    simp only [J, κ, Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
  have rowPart (j : Fin n) : ∑ b with β b = some (a j), J j b = κ (a j) * w (a j) := by
    rw [← row j, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [J]
    split <;> rfl
  have col (b : V) : ∑ j, J j b ≤ k b := by
    rcases h : β b with _ | x
    · simp [J, h, nonneg b]
    · have eq : ∑ j, J j b = N x * w x * k b := by
        have term (j : Fin n) : J j b = if a j = x then k b * w x else 0 := by
          simp only [J, h, Option.some.injEq]
          by_cases hj : a j = x
          · simp [hj]
          · simp [hj, Ne.symm hj]
        simp only [term, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [eq]
      exact mul_le_of_le_one_left (nonneg b) (spent x)
  have total : ∑ j, κ (a j) * w (a j) = ∑ x, min (κ x) (N x / n) := by
    rw [← Finset.sum_fiberwise Finset.univ a]
    refine Finset.sum_congr rfl fun x _ => ?_
    have same : ∀ j ∈ Finset.univ.filter (fun j => a j = x),
        κ (a j) * w (a j) = κ x * w x := fun j hj => by rw [(Finset.mem_filter.mp hj).2]
    rw [Finset.sum_congr rfl same, Finset.sum_const, nsmul_eq_mul, ← covered]
  let r (j : Fin n) : ℝ := 1 / n - κ (a j) * w (a j)
  let s (b : V) : ℝ := k b - ∑ j, J j b
  let S : ℝ := ∑ b, s b
  have r0 (j : Fin n) : 0 ≤ r j := sub_nonneg.mpr (room j)
  have s0 (b : V) : 0 ≤ s b := sub_nonneg.mpr (col b)
  have S0 : 0 ≤ S := Finset.sum_nonneg fun b _ => s0 b
  have sums : ∑ j, r j ≤ S := by
    have left : ∑ j, r j = 1 - ∑ j, κ (a j) * w (a j) := by
      simp [r, Finset.sum_sub_distrib, hn'.ne']
    have right : S = ∑ b, k b - ∑ j, κ (a j) * w (a j) := by
      simp only [S, s, Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      simp only [row]
    linarith
  have rest (j : Fin n) : r j * (S / S) = r j := by
    rcases eq_or_ne S 0 with h | h
    · have zero : r j = 0 := le_antisymm
        ((Finset.single_le_sum (fun i _ => r0 i) (Finset.mem_univ j)).trans (sums.trans h.le))
        (r0 j)
      rw [zero, zero_mul]
    · rw [div_self h, mul_one]
  refine ⟨fun j b => n * (J j b + r j * (s b / S)), fun j => ⟨fun b => ?_, ?_⟩, fun b => ?_, ?_⟩
  · exact mul_nonneg hn'.le (add_nonneg (J0 j b) (mul_nonneg (r0 j) (div_nonneg (s0 b) S0)))
  · rw [← Finset.mul_sum, Finset.sum_add_distrib, row, ← Finset.mul_sum, ← Finset.sum_div, rest]
    simp only [r]
    rw [add_sub_cancel, mul_one_div_cancel hn'.ne']
  · rw [← Finset.mul_sum, mul_div_cancel_left₀ _ hn'.ne', Finset.sum_add_distrib, ← Finset.sum_mul]
    have small : (∑ j, r j) * (s b / S) ≤ s b := by
      rcases eq_or_ne S 0 with h | h
      · rw [h, div_zero, mul_zero]
        exact s0 b
      · rw [mul_div_assoc', div_le_iff₀ (lt_of_le_of_ne S0 h.symm), mul_comm]
        exact mul_le_mul_of_nonneg_left sums (s0 b)
    calc _ ≤ ∑ j, J j b + s b := by gcongr
      _ = k b := by simp only [s]; ring
  · have low (j : Fin n) : n * (κ (a j) * w (a j)) ≤
        ∑ b with β b = some (a j), n * (J j b + r j * (s b / S)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, rowPart]
      refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) hn'.le
      exact Finset.sum_nonneg fun b _ => mul_nonneg (r0 j) (div_nonneg (s0 b) S0)
    rw [le_div_iff₀ hn']
    calc (1 - η) * n ≤ (∑ x, min (κ x) (N x / n)) * n := by gcongr
      _ = ∑ j, n * (κ (a j) * w (a j)) := by rw [← total, ← Finset.mul_sum, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun j _ => low j

end Rows

/-! ### One step for all histories -/

section Places

variable {I V X : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [DecidableEq X]
  {n : ℕ} {R : I → Fin n → V → ℝ}

/-- Draw one of `n` places, all equally likely. Then draw the answers to all indices independently,
the answer to `i` with the law `R i j` if `j` is the place. This is the law of all answers. -/
noncomputable def placeTable (R : I → Fin n → V → ℝ) (w : I → V) : ℝ :=
  (∑ j, tensor (fun i => R i j) w) / n

omit [DecidableEq V] in
/-- A mean over the answers is an average over the places. -/
theorem sum_placeTable_mul (R : I → Fin n → V → ℝ) (F : (I → V) → ℝ) :
    ∑ w, placeTable R w * F w = (∑ j, ∑ w, tensor (fun i => R i j) w * F w) / n := by
  simp only [placeTable, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The mean of a function of one answer, for independent answers. -/
theorem sum_tensor_mul_eval {p : I → V → ℝ} (hp : ∀ i, IsProbVec (p i)) (i : I) (F : V → ℝ) :
    ∑ w, tensor p w * F (w i) = ∑ b, p i b * F b := by
  rw [← pushMass_integral (fun w : I → V => w i) (tensor p) F,
    pushMass_eval_tensor_of_normalized p i fun j _ => (hp j).sum_eq_one]

omit [DecidableEq V] in
/-- The law of all answers is a law. -/
theorem isProbVec_placeTable (hn : 0 < n) (hR : ∀ i, IsRowStochastic (R i)) :
    IsProbVec (placeTable R) := by
  have law (j : Fin n) : IsProbVec (tensor fun i => R i j) := isProbVec_tensor fun i => hR i j
  refine ⟨fun w => div_nonneg (Finset.sum_nonneg fun j _ => (law j).nonneg w) n.cast_nonneg, ?_⟩
  have key := sum_placeTable_mul R fun _ => 1
  simp only [mul_one, (law _).sum_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at key
  rw [key, div_self (by exact_mod_cast hn.ne')]

/-- The law of one answer. -/
theorem pushMass_placeTable (hR : ∀ i, IsRowStochastic (R i)) (i : I) (b : V) :
    pushMass (fun w => w i) (placeTable R) b = (∑ j, R i j b) / n := by
  have place (j : Fin n) :
      ∑ w : I → V, (if w i = b then tensor (fun i => R i j) w else 0) = R i j b :=
    congrFun (pushMass_eval_tensor_of_normalized (fun i => R i j) i
      fun l _ => (hR l j).sum_eq_one) b
  have key := sum_placeTable_mul R fun w => if w i = b then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, place] at key
  exact key

/-- **Two answers that read the same place.** If `j` is the place, then the answer to `i` has the
plan `a j` and the answer to `i'` has the plan `a' j`, each of them except with probability `η` on
average over the places. If both have these plans, then the number `F` of the two answers is within
`δ` of `c j`. So the mean of `F` is within `δ + 2 * η` of the average of `c`. -/
theorem abs_placeTable_mean_sub_le (hn : 0 < n) (hR : ∀ i, IsRowStochastic (R i))
    {β β' : V → Option X} {a a' : Fin n → X} {i i' : I} {η δ : ℝ} (hδ : 0 ≤ δ)
    (cover : 1 - η ≤ (∑ j, ∑ b with β b = some (a j), R i j b) / n)
    (cover' : 1 - η ≤ (∑ j, ∑ b with β' b = some (a' j), R i' j b) / n)
    {F : V → V → ℝ} (hF : ∀ b b', F b b' ∈ Icc (0 : ℝ) 1) {c : Fin n → ℝ}
    (hc : ∀ j, c j ∈ Icc (0 : ℝ) 1)
    (close : ∀ j b b', β b = some (a j) → β' b' = some (a' j) → |F b b' - c j| ≤ δ) :
    |∑ w, placeTable R w * F (w i) (w i') - (∑ j, c j) / n| ≤ δ + 2 * η := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have law (j : Fin n) : IsProbVec (tensor fun i => R i j) := isProbVec_tensor fun i => hR i j
  let off (γ : V → Option X) (x : X) (b : V) : ℝ := if γ b = some x then 0 else 1
  have offSum (i : I) (j : Fin n) (γ : V → Option X) (x : X) :
      ∑ b, R i j b * off γ x b = 1 - ∑ b with γ b = some x, R i j b := by
    rw [← (hR i j).sum_eq_one, eq_sub_iff_add_eq, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : γ b = some x <;> simp [off, h]
  have pointwise (j : Fin n) (b b' : V) :
      |F b b' - c j| ≤ δ + off β (a j) b + off β' (a' j) b' := by
    have one : |F b b' - c j| ≤ 1 := abs_le.mpr
      ⟨by linarith [(hF b b').1, (hc j).2], by linarith [(hF b b').2, (hc j).1]⟩
    by_cases h : β b = some (a j)
    · by_cases h' : β' b' = some (a' j)
      · simpa [off, h, h'] using close j b b' h h'
      · simp only [off, h, h', ite_true, ite_false]
        linarith
    · by_cases h' : β' b' = some (a' j)
      · simp only [off, h, h', ite_true, ite_false]
        linarith
      · simp only [off, h, h', ite_false]
        linarith
  have place (j : Fin n) :
      |∑ w, tensor (fun i => R i j) w * F (w i) (w i') - c j| ≤
        δ + (1 - ∑ b with β b = some (a j), R i j b) +
          (1 - ∑ b with β' b = some (a' j), R i' j b) := by
    have centre : ∑ w, tensor (fun i => R i j) w * F (w i) (w i') - c j =
        ∑ w, tensor (fun i => R i j) w * (F (w i) (w i') - c j) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (law j).sum_eq_one, one_mul]
    have split : ∑ w, tensor (fun i => R i j) w *
        (δ + off β (a j) (w i) + off β' (a' j) (w i')) =
        δ + (1 - ∑ b with β b = some (a j), R i j b) +
          (1 - ∑ b with β' b = some (a' j), R i' j b) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (law j).sum_eq_one, one_mul]
      rw [sum_tensor_mul_eval (fun i => hR i j) i, sum_tensor_mul_eval (fun i => hR i j) i',
        offSum, offSum]
    rw [centre, ← split]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
    rw [abs_mul, abs_of_nonneg ((law j).nonneg w)]
    exact mul_le_mul_of_nonneg_left (pointwise j _ _) ((law j).nonneg w)
  rw [sum_placeTable_mul R fun w => F (w i) (w i'), ← sub_div, ← Finset.sum_sub_distrib, abs_div,
    abs_of_pos hn', div_le_iff₀ hn']
  rw [le_div_iff₀ hn'] at cover cover'
  calc _ ≤ ∑ j, |∑ w, tensor (fun i => R i j) w * F (w i) (w i') - c j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (δ + (1 - ∑ b with β b = some (a j), R i j b) +
          (1 - ∑ b with β' b = some (a' j), R i' j b)) := Finset.sum_le_sum fun j _ => place j
    _ = (δ + 1 + 1) * n - ∑ j, ∑ b with β b = some (a j), R i j b -
          ∑ j, ∑ b with β' b = some (a' j), R i' j b := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      ring
    _ ≤ (δ + 2 * η) * n := by linarith

end Places

/-! ### Laws of answer tables below given bounds -/

section Tables

variable {V : Type u} [Fintype V] [DecidableEq V] {K k : TokenKernel V}

/-- The weights of every step are a law on tables of answers, and in this law every answer `b` to a
history `h` has at most the probability `k h b`. -/
def IsBelow (k : TokenKernel V) (M : AnswerTables V) : Prop :=
  ∀ r, IsProbVec (M r) ∧ ∀ (g : List.Vector V r) (b : V), pushMass (fun w => w g) (M r) b ≤ k g.1 b

/-- Bounds with row sums of at least `1` leave room for a law of answers. -/
theorem exists_isBelow (nonneg : ∀ h b, 0 ≤ k h b) (mass : ∀ h, 1 ≤ ∑ b, k h b) :
    ∃ M : AnswerTables V, IsBelow k M := by
  have pos (h : List V) : 0 < ∑ b, k h b := zero_lt_one.trans_le (mass h)
  have law : IsRowStochastic fun h b => k h b / ∑ c, k h c := fun h =>
    ⟨fun b => div_nonneg (nonneg h b) (pos h).le, by rw [← Finset.sum_div, div_self (pos h).ne']⟩
  obtain ⟨M, hM⟩ := exists_hasKernel law
  exact ⟨M, fun r => ⟨⟨(hM r).1, (hM r).2.1⟩, fun g b =>
    ((hM r).2.2 g b).trans_le (div_le_self (nonneg _ _) (mass _))⟩⟩

/-- If the bounds are a kernel, then a law of answers below them has this kernel. -/
theorem IsBelow.hasKernel (hK : IsRowStochastic K) {M : AnswerTables V} (hM : IsBelow K M) :
    HasKernel K M := by
  refine fun r => ⟨(hM r).1.nonneg, (hM r).1.sum_eq_one, fun g b => ?_⟩
  have total : ∑ b, pushMass (fun w => w g) (M r) b = ∑ b, K g.1 b := by
    rw [Basic.Probability.pushMass_sum, (hM r).1.sum_eq_one, (hK g.1).sum_eq_one]
  exact (Finset.sum_eq_sum_iff_of_le fun b _ => (hM r).2 g b).mp total b (Finset.mem_univ b)

/-- A law of answers below the bounds `k` has a kernel, and this kernel is below `k`. -/
theorem IsBelow.exists_kernel {M : AnswerTables V} (hM : IsBelow k M) :
    ∃ K : TokenKernel V, IsRowStochastic K ∧ HasKernel K M ∧ ∀ h b, K h b ≤ k h b := by
  refine ⟨fun h b => pushMass (fun w : List.Vector V h.length → V => w ⟨h, rfl⟩) (M h.length) b,
    fun h => isProbVec_pushMass _ (hM _).1, fun r => ⟨(hM r).1.nonneg, (hM r).1.sum_eq_one,
      fun g b => ?_⟩, fun h b => (hM _).2 ⟨h, rfl⟩ b⟩
  obtain ⟨g, rfl⟩ := g
  rfl

/-- With at least one step left the mean is an average over the table of the present step. -/
theorem tableMean_succ_eq_sum (M : AnswerTables V) (c : List V → List V → ℝ) (m : ℕ) {r : ℕ}
    (g g' : List.Vector V r) :
    tableMean M c (m + 1) g.1 g'.1 =
      ∑ w, M r w * tableMean M c m (g.1 ++ [w g]) (g'.1 ++ [w g']) := by
  simp only [tableMean_succ, tablePair_apply, pairMass]
  rw [← Fintype.sum_prod_type' (f := fun b b' => pushMass (fun w => (w g, w g')) (M r) (b, b') *
    tableMean M c m (g.1 ++ [b]) (g'.1 ++ [b']))]
  exact pushMass_integral (fun w => (w g, w g')) (M r)
    fun p => tableMean M c m (g.1 ++ [p.1]) (g'.1 ++ [p.2])

/-- The mean of a question with values between `0` and `1` lies between `0` and `1`. -/
theorem tableMean_mem_Icc_zero_one {M : AnswerTables V} (hM : ∀ r, IsProbVec (M r))
    {c : List V → List V → ℝ} (hc : ∀ h h', c h h' ∈ Icc (0 : ℝ) 1) (m : ℕ) {h h' : List V}
    (len : h.length = h'.length) : tableMean M c m h h' ∈ Icc (0 : ℝ) 1 := by
  induction m generalizing h h' with
  | zero =>
    rw [tableMean_zero]
    exact hc h h'
  | succ m ih =>
    have next (w : List.Vector V h.length → V) :=
      ih (h := h ++ [w ⟨h, rfl⟩]) (h' := h' ++ [w ⟨h', len.symm⟩]) (by simp [len])
    rw [tableMean_succ_eq_sum M c m (⟨h, rfl⟩ : List.Vector V h.length) ⟨h', len.symm⟩]
    refine ⟨Finset.sum_nonneg fun w _ => mul_nonneg ((hM _).nonneg w) (next w).1, ?_⟩
    calc _ ≤ ∑ w, M h.length w * 1 := Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (next w).2 ((hM _).nonneg w)
      _ = 1 := by simp only [mul_one, (hM _).sum_eq_one]

end Tables

/-! ### All steps -/

section Steps

variable {V : Type u} [Fintype V] {q : ℕ → ℕ}

/-- There is a plan of every depth. -/
theorem nonempty_plan (q : ℕ → ℕ) (l : ℕ) : Nonempty (Plan q l) := by
  induction l with
  | zero => exact ⟨false⟩
  | succ l ih => exact ih.elim fun x => ⟨fun _ => x⟩

/-- The cost of two plans lies between `0` and `1`. -/
theorem planCost_mem_Icc (l : ℕ) (a b : Plan q l) : planCost q l a b ∈ Icc (0 : ℝ) 1 := by
  induction l with
  | zero =>
    simp only [planCost]
    split
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
  | succ l ih =>
    simp only [planCost]
    refine ⟨div_nonneg (Finset.sum_nonneg fun j _ => (ih _ _).1) (Nat.cast_nonneg _), ?_⟩
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    calc _ ≤ ∑ _j : Fin (q (l + 1)), (1 : ℝ) := Finset.sum_le_sum fun j _ => (ih _ _).2
      _ = _ := by simp

omit [Fintype V] in
/-- The question whether the first run fails and the second succeeds has values between `0` and
`1`. -/
theorem rescues_mem_Icc {g : List V → ℝ} (hg : ∀ h, g h = 0 ∨ g h = 1) (h h' : List V) :
    rescues g h h' ∈ Icc (0 : ℝ) 1 := by
  rcases hg h with e | e <;> rcases hg h' with e' | e' <;> simp [rescues, e, e']

variable [DecidableEq V] {k : TokenKernel V}

/-- **All histories follow their plans at once.** Some histories of length `r` have a plan of depth
`l` that they can follow up to `η`, when the next token may have every law below `k`. Then one
family of laws of answer tables below `k` serves all pairs of them. For two histories with the plans
`x` and `x'` the probability that the first run fails and the second succeeds differs from the cost
of `x` and `x'` by at most `2 * l * η`. -/
theorem exists_tables_of_follows (hq : ∀ l, 0 < q (l + 1)) (nonneg : ∀ h b, 0 ≤ k h b)
    (mass : ∀ h, 1 ≤ ∑ b, k h b) {g : List V → ℝ} (hg : ∀ h, g h = 0 ∨ g h = 1) {η : ℝ}
    (hη : 0 ≤ η) (l : ℕ) : ∀ (r : ℕ) (P : List V → Option (Plan q l)),
      (∀ h x, h.length = r → P h = some x → Follows q k g η l h x) →
      ∃ M : AnswerTables V, IsBelow k M ∧ ∀ h h' x x', h.length = r → h'.length = r →
        P h = some x → P h' = some x' →
        |tableMean M (rescues g) l h h' - planCost q l x x'| ≤ 2 * l * η := by
  induction l with
  | zero =>
    intro r P hP
    obtain ⟨M, hM⟩ := exists_isBelow nonneg mass
    refine ⟨M, hM, fun h h' x x' len len' hx hx' => ?_⟩
    have one := hP h x len hx
    have two := hP h' x' len' hx'
    simp only [Follows] at one two
    rw [tableMean_zero, rescues, one, two, planCost]
    cases x.outcome <;> cases x'.outcome <;> simp
  | succ l ih =>
    intro r P hP
    have choice (h : List V) : ∃ β : V → Option (Plan q l), h.length = r →
        (∀ b y, β b = some y → Follows q k g η l (h ++ [b]) y) ∧
        ∀ x, P h = some x → 1 - η ≤ ∑ y, min (∑ b with β b = some y, k h b)
          ((#{j | x.place j = y} : ℝ) / q (l + 1)) := by
      rcases hx : P h with _ | x
      · exact ⟨fun _ => none, fun _ => ⟨fun b y hy => by simp at hy, fun x hx => by simp at hx⟩⟩
      · by_cases len : h.length = r
        · obtain ⟨β, hβ, cover⟩ := hP h x len hx
          refine ⟨β, fun _ => ⟨hβ, fun x' hx' => ?_⟩⟩
          rw [← Option.some.inj hx']
          exact cover
        · exact ⟨fun _ => none, fun h => absurd h len⟩
    choose β hβ using choice
    let P' : List V → Option (Plan q l) := fun w => w.getLast?.bind (β w.dropLast)
    have P'_append (h : List V) (b : V) : P' (h ++ [b]) = β h b := by simp [P']
    obtain ⟨N, hN, near⟩ := ih (r + 1) P' fun w y len hy => by
      obtain ⟨h, b, rfl⟩ : ∃ h b, w = h ++ [b] :=
        ⟨w.dropLast, w.getLast (by rintro rfl; simp at len),
          (List.dropLast_append_getLast _).symm⟩
      rw [P'_append] at hy
      exact (hβ h (by simpa using len)).1 b y hy
    have places := hq l
    have rows (h : List.Vector V r) : ∃ R : Fin (q (l + 1)) → V → ℝ, IsRowStochastic R ∧
        (∀ b, (∑ j, R j b) / q (l + 1) ≤ k h.1 b) ∧ ∀ x, P h.1 = some x →
          1 - η ≤ (∑ j, ∑ b with β h.1 b = some (x.place j), R j b) / q (l + 1) := by
      rcases hx : P h.1 with _ | x
      · obtain ⟨R, one, two, -⟩ := exists_rows_of_cover places (nonneg h.1) (mass h.1)
          (fun _ => (none : Option (Plan q l))) (fun _ => Classical.choice (nonempty_plan q l))
          (η := 1)
          (by rw [sub_self]; exact Finset.sum_nonneg fun y _ => le_min
                (Finset.sum_nonneg fun b _ => nonneg h.1 b) (by positivity))
        exact ⟨R, one, two, fun x hx => by simp at hx⟩
      · obtain ⟨R, one, two, three⟩ := exists_rows_of_cover places (nonneg h.1) (mass h.1)
          (β h.1) x.place ((hβ h.1 h.2).2 x hx)
        refine ⟨R, one, two, fun x' hx' => ?_⟩
        rw [← Option.some.inj hx']
        exact three
    choose R stochastic below covered using rows
    let M : AnswerTables V := Function.update N r (placeTable R)
    have here : M r = placeTable R := Function.update_self ..
    have hM : IsBelow k M := fun s => by
      rcases eq_or_ne s r with rfl | ne
      · rw [here]
        exact ⟨isProbVec_placeTable places stochastic, fun h b =>
          (pushMass_placeTable stochastic h b).trans_le (below h b)⟩
      · rw [show M s = N s from Function.update_of_ne ne ..]
        exact hN s
    refine ⟨M, hM, fun h h' x x' len len' hx hx' => ?_⟩
    have later (b b' : V) : tableMean M (rescues g) l (h ++ [b]) (h' ++ [b']) =
        tableMean N (rescues g) l (h ++ [b]) (h' ++ [b']) :=
      tableMean_congr _ fun s hs _ => Function.update_of_ne (by
        simp only [List.length_append, List.length_singleton] at hs
        omega) ..
    have eq := tableMean_succ_eq_sum M (rescues g) l (⟨h, len⟩ : List.Vector V r) ⟨h', len'⟩
    simp only [here, later] at eq
    rw [eq]
    have key := abs_placeTable_mean_sub_le places stochastic (δ := 2 * l * η) (by positivity)
      (covered ⟨h, len⟩ x hx) (covered ⟨h', len'⟩ x' hx')
      (F := fun b b' => tableMean N (rescues g) l (h ++ [b]) (h' ++ [b']))
      (fun b b' => tableMean_mem_Icc_zero_one (fun s => (hN s).1) (rescues_mem_Icc hg) l
        (by simp [len, len']))
      (c := fun j => planCost q l (x.place j) (x'.place j)) (fun j => planCost_mem_Icc l _ _)
      fun j b b' hb hb' => near _ _ _ _ (by simp [len]) (by simp [len'])
        ((P'_append h b).trans hb) ((P'_append h' b').trans hb')
    refine key.trans_eq ?_
    push_cast
    ring

/-- **Two plans give a value that occurs.** The next token may have every law below `k`. Two
different histories of equal length can follow the plans `a` and `a'` of depth `m` up to `η`. Then
for some laws of answer tables below `k` the probability that the first run fails and the second
succeeds differs from the cost of the two plans by at most `2 * m * η`. -/
theorem exists_tables_near_planCost (hq : ∀ l, 0 < q (l + 1)) (nonneg : ∀ h b, 0 ≤ k h b)
    (mass : ∀ h, 1 ≤ ∑ b, k h b) {g : List V → ℝ} (hg : ∀ h, g h = 0 ∨ g h = 1) {η : ℝ}
    (hη : 0 ≤ η) {m : ℕ} {h h' : List V} (len : h.length = h'.length) (ne : h ≠ h')
    {a a' : Plan q m} (ha : Follows q k g η m h a) (ha' : Follows q k g η m h' a') :
    ∃ M : AnswerTables V, IsBelow k M ∧
      |tableMean M (rescues g) m h h' - planCost q m a a'| ≤ 2 * m * η := by
  obtain ⟨M, hM, near⟩ := exists_tables_of_follows hq nonneg mass hg hη m h.length
    (fun w => if w = h then some a else if w = h' then some a' else none) fun w x _ hw => by
      by_cases e : w = h
      · subst e
        simp only [ite_true, Option.some.injEq] at hw
        exact hw ▸ ha
      · by_cases e' : w = h'
        · subst e'
          simp only [e, ite_true, ite_false, Option.some.injEq] at hw
          exact hw ▸ ha'
        · simp [e, e'] at hw
  exact ⟨M, hM, near h h' a a' rfl len.symm (by simp) (by simp [ne.symm])⟩

omit [DecidableEq V] in
/-- **Larger bounds allow more plans.** A history that can follow a plan under some bounds can
follow it under larger bounds. Only the bounds at the histories that start with it and are reached
within `l` steps matter. -/
theorem Follows.mono {k' : TokenKernel V} {g : List V → ℝ} {η : ℝ} {l : ℕ} {h : List V}
    {a : Plan q l} (ha : Follows q k g η l h a)
    (le : ∀ w, h <+: w → w.length < h.length + l → ∀ b, k w b ≤ k' w b) :
    Follows q k' g η l h a := by
  induction l generalizing h with
  | zero => exact ha
  | succ l ih =>
    obtain ⟨β, hβ, cover⟩ := ha
    refine ⟨β, fun b x hx => ih (hβ b x hx) fun w hw lw =>
      le w ((List.prefix_append h [b]).trans hw) ?_, cover.trans ?_⟩
    · simp only [List.length_append, List.length_singleton] at lw
      omega
    · exact Finset.sum_le_sum fun x _ => min_le_min_right _
        (Finset.sum_le_sum fun b _ => le h (List.prefix_refl h) (by omega) b)

end Steps

end WhichStep.Replay
