module

public import WhichStep.Replay.LooksLeaning

/-! # What a blame costs at every agent

Take any agent, any outcome, any run and any change of a step `t`. If the coin of `LooksLeaning`
leans by `x` at one later step `r`, in the direction that raises the expected outcome, the blame
grows by `x / 2` times the mean move of this step (`blame_lean_single`). A method that is right for
all samplers has to notice this leaning, for every later step that moves the expected outcome and
was not certain. So it has to show enough noises of every such step to the history of the run. The
least price of a mix of looks that does this is the bound.

* `leastPrice_le_lintegral`: from the needs of the single steps to the price of the whole method.
* `value_lean_single`: how far leaning at one step moves the blame.
* `neededForEveryAgent`: the price of a blame at every agent, with the constant `10`.
* `rerunsOrMoves`: either plain reruns settle the blame, or some later step has such a need.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory ProbabilityTheory Set
open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel before traceMass traceMass_nonneg)
open Basic.Feasibility
open Basic.Testing
open scoped ENNReal

universe u w z

/-! ### From the needs of the steps to the price of the method -/

section Price

/-- A sum of lower integrals is at most the lower integral of the sum. The functions need not be
measurable. -/
theorem sum_lintegral_le {β Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} (l : Finset β)
    (F : β → Ω → ℝ≥0∞) : ∑ i ∈ l, ∫⁻ ω, F i ω ∂ν ≤ ∫⁻ ω, ∑ i ∈ l, F i ω ∂ν := by
  classical
  induction l using Finset.induction_on with
  | empty => simp
  | insert i l hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add_right ih _).trans (le_lintegral_add _ _)

variable {ι R : Type*} [Fintype ι] [Fintype R] {c : ι → ℝ} {e : ι → R → ℝ} {ρ : R → ℝ}
  {C Ω : Type*} [MeasurableSpace C] [MeasurableSpace Ω] {κ : Measure C} {ν : Measure Ω}
  {n : C → Ω → ι → ℝ≥0∞} {A : ℝ}

/-- **From the needs of the single goods to the price of a purchase.** A purchase depends on chance:
it buys `n x ω w` pieces of kind `w`. If it brings on average at least `A * ρ r` units of every good
`r` that is needed, then some mix covers the needs `ρ`, and the purchase costs on average at least
`A` times the least price of such a mix. -/
theorem leastPrice_le_lintegral (hc : ∀ w, 0 < c w) (he : ∀ w r, 0 ≤ e w r) (hρ : ∀ r, 0 ≤ ρ r)
    (hA : 0 < A) (need : ∀ r, 0 < ρ r → ENNReal.ofReal (A * ρ r) ≤
      ∫⁻ x, ∫⁻ ω, ∑ w, ENNReal.ofReal (e w r) * n x ω w ∂ν ∂κ) :
    leastPrice c e ρ ≠ ∞ ∧ ENNReal.ofReal A * leastPrice c e ρ ≤
      ∫⁻ x, ∫⁻ ω, ∑ w, ENNReal.ofReal (c w) * n x ω w ∂ν ∂κ := by
  have someKind (r : R) (hr : 0 < ρ r) : ∃ w, 0 < e w r := by
    by_contra none
    push Not at none
    have zero (w : ι) : e w r = 0 := le_antisymm (none w) (he w r)
    have h : ENNReal.ofReal (A * ρ r) ≤ 0 := (need r hr).trans (le_of_eq (by simp [zero]))
    exact (ENNReal.ofReal_pos.mpr (mul_pos hA hr)).not_ge h
  have fin : leastPrice c e ρ ≠ ∞ := by
    have enough (r : R) : ENNReal.ofReal (ρ r) ≤
        ∑ w, (∑ i, ENNReal.ofReal (ρ i / e w i)) * ENNReal.ofReal (e w r) := by
      rcases (hρ r).eq_or_lt with h | h
      · simp [← h]
      · obtain ⟨w, hw⟩ := someKind r h
        calc ENNReal.ofReal (ρ r) = ENNReal.ofReal (ρ r / e w r) * ENNReal.ofReal (e w r) := by
              rw [← ENNReal.ofReal_mul (div_nonneg h.le hw.le), div_mul_cancel₀ _ hw.ne']
          _ ≤ (∑ i, ENNReal.ofReal (ρ i / e w i)) * ENNReal.ofReal (e w r) := by
              gcongr
              exact Finset.single_le_sum (f := fun i => ENNReal.ofReal (ρ i / e w i))
                (fun _ _ => zero_le) (Finset.mem_univ r)
          _ ≤ _ := Finset.single_le_sum
              (f := fun w => (∑ i, ENNReal.ofReal (ρ i / e w i)) * ENNReal.ofReal (e w r))
              (fun _ _ => zero_le) (Finset.mem_univ w)
    refine ((leastPrice_le_sum hc he enough).trans_lt ?_).ne
    exact ENNReal.sum_lt_top.mpr fun w _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.sum_lt_top.mpr fun i _ => ENNReal.ofReal_lt_top)
  refine ⟨fin, ?_⟩
  obtain ⟨y, val, eq⟩ := exists_isValues_eq_leastPrice hc fin
  have worth (w : ι) : ∑ r, ENNReal.ofReal (y r) * ENNReal.ofReal (e w r) ≤ ENNReal.ofReal (c w) :=
    calc _ = ENNReal.ofReal (∑ r, y r * e w r) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun r _ => mul_nonneg (val.1 r) (he w r)]
          exact Finset.sum_congr rfl fun r _ => (ENNReal.ofReal_mul (val.1 r)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (val.2 w)
  calc ENNReal.ofReal A * leastPrice c e ρ
      = ∑ r, ENNReal.ofReal (y r) * ENNReal.ofReal (A * ρ r) := by
        rw [← eq, ← ENNReal.ofReal_mul hA.le, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
          fun r _ => mul_nonneg hA.le (mul_nonneg (val.1 r) (hρ r))]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← ENNReal.ofReal_mul (val.1 r)]
        congr 1
        ring
    _ ≤ ∑ r, ENNReal.ofReal (y r) *
          ∫⁻ x, ∫⁻ ω, ∑ w, ENNReal.ofReal (e w r) * n x ω w ∂ν ∂κ :=
        Finset.sum_le_sum fun r _ => by
          rcases (hρ r).eq_or_lt with h | h
          · simp [← h]
          · gcongr
            exact need r h
    _ ≤ ∑ r, ∫⁻ x, ∫⁻ ω, ENNReal.ofReal (y r) * ∑ w, ENNReal.ofReal (e w r) * n x ω w ∂ν ∂κ :=
        Finset.sum_le_sum fun r _ => (lintegral_const_mul_le _ _).trans
          (lintegral_mono fun x => lintegral_const_mul_le _ _)
    _ ≤ ∫⁻ x, ∫⁻ ω, ∑ r, ENNReal.ofReal (y r) * ∑ w, ENNReal.ofReal (e w r) * n x ω w ∂ν ∂κ :=
        (sum_lintegral_le _ _).trans (lintegral_mono fun x => sum_lintegral_le _ _)
    _ ≤ _ := lintegral_mono fun x => lintegral_mono fun ω => by
        calc _ = ∑ w, (∑ r, ENNReal.ofReal (y r) * ENNReal.ofReal (e w r)) * n x ω w := by
              simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
              exact Finset.sum_comm
          _ ≤ ∑ w, ENNReal.ofReal (c w) * n x ω w :=
              Finset.sum_le_sum fun w _ => mul_le_mul_left (worth w) _

end Price

/-! ### The direction that raises the expected outcome -/

section Direction

variable {V : Type u} [Fintype V] {K : TokenKernel V} {g : List V → ℝ} {T : ℕ}

/-- The number `1` for `x ≥ 0` and `-1` for `x < 0`. -/
noncomputable def signum (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

theorem signum_mul_self (x : ℝ) : signum x * x = |x| := by
  unfold signum
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (not_le.mp h)]

theorem abs_signum (x : ℝ) : |signum x| = 1 := by
  unfold signum
  split_ifs <;> simp

/-- By how much the token `b` after the history `h` moves the expected outcome. The runs have length
`T`. -/
noncomputable def jump (K : TokenKernel V) (g : List V → ℝ) (T : ℕ) (h : List V) (b : V) : ℝ :=
  value K g (T - (h.length + 1)) (h ++ [b]) - value K g (T - h.length) h

/-- The direction that raises the expected outcome: tokens that raise it gain, and tokens that lower
it lose. -/
noncomputable def upward (K : TokenKernel V) (g : List V → ℝ) (T : ℕ) (h : List V) (b : V) : ℝ :=
  1 / 2 * (signum (jump K g T h b) - ∑ b', K h b' * signum (jump K g T h b'))

theorem isDirection_upward (hK : IsRowStochastic K) (g : List V → ℝ) (T : ℕ) :
    IsDirection K (upward K g T) := by
  constructor
  · intro h b
    have mean : |∑ b', K h b' * signum (jump K g T h b')| ≤ 1 :=
      calc _ ≤ ∑ b', |K h b' * signum (jump K g T h b')| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ b', K h b' := Finset.sum_congr rfl fun b' _ => by
            rw [abs_mul, abs_signum, mul_one, abs_of_nonneg ((hK h).nonneg b')]
        _ = 1 := (hK h).sum_eq_one
    have one := abs_signum (jump K g T h b)
    unfold upward
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := abs_sub (signum (jump K g T h b)) (∑ b', K h b' * signum (jump K g T h b'))
    linarith
  · intro h
    have total := (hK h).sum_eq_one
    calc ∑ b, K h b * upward K g T h b = 1 / 2 * (∑ b, K h b * signum (jump K g T h b) -
          (∑ b, K h b) * ∑ b', K h b' * signum (jump K g T h b')) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by rw [upward]; ring
      _ = 0 := by rw [total]; ring

/-- The expected outcome is the mean over the next token, with the number of tokens that are left
written as a difference. -/
theorem value_step (K : TokenKernel V) (g : List V → ℝ) {h : List V} (hh : h.length < T) :
    value K g (T - h.length) h = ∑ b, K h b * value K g (T - (h.length + 1)) (h ++ [b]) := by
  have split : T - h.length = T - (h.length + 1) + 1 := by omega
  rw [split, value_one_step]

/-- On average no token moves the expected outcome. -/
theorem sum_mul_jump (hK : IsRowStochastic K) (g : List V → ℝ) {h : List V} (hh : h.length < T) :
    ∑ b, K h b * jump K g T h b = 0 := by
  simp only [jump, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hK h).sum_eq_one, one_mul]
  rw [← value_step K g hh, sub_self]

/-- A small step in the direction `upward` raises the expected outcome by half of the mean move. -/
theorem sum_mul_upward (hK : IsRowStochastic K) (g : List V → ℝ) {h : List V} (hh : h.length < T) :
    ∑ b, K h b * (upward K g T h b * value K g (T - (h.length + 1)) (h ++ [b])) =
      1 / 2 * ∑ b, K h b * |jump K g T h b| := by
  have zero := sum_mul_jump hK g hh
  have mean := (isDirection_upward hK g T).mean h
  set m := ∑ b', K h b' * signum (jump K g T h b') with hm
  calc _ = ∑ b, (K h b * upward K g T h b * value K g (T - h.length) h +
          1 / 2 * (K h b * |jump K g T h b|) - 1 / 2 * m * (K h b * jump K g T h b)) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        have split : value K g (T - (h.length + 1)) (h ++ [b]) =
            value K g (T - h.length) h + jump K g T h b := by
          unfold jump
          ring
        rw [split, ← signum_mul_self]
        simp only [upward, ← hm]
        ring
    _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          ← Finset.mul_sum, mean, zero]
        ring

/-- **Leaning at one step.** If only the rows at the histories of length `r` move, by `x` in the
direction `upward`, the expected outcome grows by `x / 2` times the mean of the moves at step `r`.
-/
theorem value_lean_single (hK : IsRowStochastic K) (g : List V → ℝ) {r : ℕ} (hr : r < T) (x : ℝ)
    (d : ℕ) (h : List V) (hd : h.length + d = r) :
    value (leanRows K (upward K g T) (Pi.single r x)) g (T - h.length) h =
      value K g (T - h.length) h + x / 2 * value K (fun h => ∑ b, K h b *
        |value K g (T - (r + 1)) (h ++ [b]) - value K g (T - r) h|) d h := by
  induction d generalizing h with
  | zero =>
    obtain rfl : h.length = r := by simpa using hd
    have later (b : V) : value (leanRows K (upward K g T) (Pi.single h.length x)) g
        (T - (h.length + 1)) (h ++ [b]) = value K g (T - (h.length + 1)) (h ++ [b]) := by
      refine value_congr g _ _ fun h' hp _ => ?_
      have len := hp.length_le
      rw [List.length_append, List.length_singleton] at len
      funext c
      simp [leanRows, Pi.single_eq_of_ne (show h'.length ≠ h.length by omega)]
    have up := sum_mul_upward hK g hr
    simp only [jump] at up
    rw [value_step _ g hr, value_step K g hr, value_at_end]
    simp only [later, leanRows, Pi.single_eq_same]
    calc _ = ∑ b, K h b * value K g (T - (h.length + 1)) (h ++ [b]) +
          x * ∑ b, K h b * (upward K g T h b * value K g (T - (h.length + 1)) (h ++ [b])) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun b _ => by ring
      _ = _ := by
          rw [up]
          ring
  | succ d ih =>
    have hh : h.length < T := by omega
    have next (b : V) := ih (h ++ [b]) (by
      rw [List.length_append, List.length_singleton]
      omega)
    simp only [List.length_append, List.length_singleton] at next
    have here (b : V) : leanRows K (upward K g T) (Pi.single r x) h b = K h b := by
      simp [leanRows, Pi.single_eq_of_ne (show h.length ≠ r by omega)]
    rw [value_step _ g hh, value_step K g hh, value_one_step, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [here, next]
    ring

/-- The mean move of a step is not negative. -/
theorem meanMove_nonneg (hK : IsRowStochastic K) (g : List V → ℝ) (s : Fin T → V) (t : Fin T)
    (a : V) (r : Fin T) : 0 ≤ meanMove K g s t a r :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (traceMass_nonneg K hK.nonneg _ _ _)
    (Finset.sum_nonneg fun b _ => mul_nonneg (hK.nonneg _ b) (abs_nonneg _))

end Direction

/-! ### The price at every agent -/

section Every

variable {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V} {T : ℕ} {s : Fin T → V}

omit [DecidableEq V] in
/-- The coin may lean by `x` at a single step `r` if `x ≤ 1 / 4` and
`x ≤ (1 - α r) / (4 * α r)`. -/
theorem isLean_single (hK : IsRowStochastic K) (pos : ∀ r, 0 < K (before [] s r) (s r)) (r : Fin T)
    {x : ℝ} (hx : 0 ≤ x) (small : x ≤ min 1 ((1 - taken K s r) / taken K s r) / 4) :
    IsLean K s (Pi.single (r : ℕ) x) := by
  have hα := taken_pos pos r
  have one := min_le_left 1 ((1 - taken K s r) / taken K s r)
  have ratio := min_le_right 1 ((1 - taken K s r) / taken K s r)
  have other (r' : Fin T) (ne : r' ≠ r) : (Pi.single (r : ℕ) x : ℕ → ℝ) r' = 0 :=
    Pi.single_eq_of_ne (fun h => ne (Fin.ext h)) _
  constructor
  · intro r'
    rcases eq_or_ne r' r with rfl | ne
    · rwa [Pi.single_eq_same]
    · rw [other r' ne]
  · intro r'
    rcases eq_or_ne r' r with rfl | ne
    · rw [Pi.single_eq_same]
      linarith
    · rw [other r' ne]
      norm_num
  · intro r'
    rcases eq_or_ne r' r with rfl | ne
    · rw [Pi.single_eq_same]
      have h : x ≤ (1 - taken K s r') / taken K s r' / 4 := by linarith
      calc x * taken K s r' ≤ (1 - taken K s r') / taken K s r' / 4 * taken K s r' :=
            mul_le_mul_of_nonneg_right h hα.le
        _ = _ := by field_simp
    · rw [other r' ne, zero_mul]
      linarith [taken_le_one hK s r']

variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- **The blame if the coin leans at one later step.** -/
theorem blame_lean_single (hK : IsRowStochastic K) (pos : ∀ r, 0 < K (before [] s r) (s r))
    (g : List V → ℝ) {t r : Fin T} (htr : t < r) {a : V} (ha : a ≠ s t) {x : ℝ}
    (lean : IsLean K s (Pi.single (r : ℕ) x)) :
    blame (leanLaw hK (isDirection_upward hK g T) lean) (twoPart s) g s t a =
      rerunBlame K g s t a + x / 2 * meanMove K g s t a r := by
  have len : (before [] s t ++ [a]).length = t + 1 := by
    rw [List.length_append, List.length_singleton, length_before_nil]
  have h := value_lean_single hK g r.2 x (r - (t + 1)) (before [] s t ++ [a]) (by
    rw [len]
    have : (t : ℕ) < r := htr
    omega)
  rw [len] at h
  rw [blame_leanLaw hK _ lean pos g ha, h]
  rfl

end Every

/-- **Needed for every agent.** -/
theorem neededForEveryAgent : NeededForEveryAgent.{u, w, z} := by
  intro V _ _ K hK g T s pos t a ha
  let _ : MeasurableSpace V := ⊤
  have : DiscreteMeasurableSpace V := ⟨fun _ => trivial⟩
  have dir := isDirection_upward hK g T
  refine ⟨KnownPart V × HiddenPart V T, inferInstance, leanLaw hK dir (isLean_zero hK s), twoPart s,
    inferInstance, isSampler_leanLaw hK dir _, blame_leanLaw_zero hK dir pos g ha, ?_⟩
  intro ι _ menu c hc ε δ hε small hδ C _ κ _ M hM right
  let _ : MeasurableSpace ι := ⊤
  have : DiscreteMeasurableSpace ι := ⟨fun _ => trivial⟩
  have hα (r : Fin T) : 0 < taken K s r := taken_pos pos r
  have hα1 (r : Fin T) : taken K s r ≤ 1 := taken_le_one hK s r
  have nonneg (r : Fin T) : 0 ≤ moveNeed K g s t a r := by
    unfold moveNeed
    split_ifs
    · exact div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hα1 r))) (hα r).le
    · exact le_rfl
  have cost := testingCost_pos hδ
  refine leastPrice_le_lintegral hc
    (fun w r => (menu w).brings_nonneg (fun r => ⟨(hα r).le, hα1 r⟩) r) nonneg
    (div_pos cost (by positivity)) fun r hr => ?_
  have htr : t < r := by
    by_contra h
    simp [moveNeed, h] at hr
  have room := small r hr
  set m := meanMove K g s t a r with hm
  set α := taken K s r with hαr
  set A := (1 - α) / α with hA
  have hA0 : 0 ≤ A := div_nonneg (sub_nonneg.mpr (hα1 r)) (hα r).le
  have hmin : 0 ≤ min 1 A := le_min zero_le_one hA0
  have hm0 : 0 < m := pos_of_mul_pos_left (lt_trans (by positivity) room) hmin
  have hmin0 : 0 < min 1 A := pos_of_mul_pos_right (lt_trans (by positivity) room) hm0.le
  have hApos : 0 < A := hmin0.trans_le (min_le_right _ _)
  have need : moveNeed K g s t a r = m ^ 2 * A := by
    rw [moveNeed, ite_eq_left htr, hA, mul_div_assoc]
  set x := min (101 / 25 * ε / m) (min 1 A / 4) with hx
  have low : 4 * ε / m < x := by
    refine lt_min ?_ ?_
    · rw [div_lt_div_iff_of_pos_right hm0]
      linarith
    · rw [div_lt_iff₀ hm0]
      linarith
  have hx0 : 0 < x := lt_trans (by positivity) low
  have up : x * m ≤ 101 / 25 * ε := (le_div_iff₀ hm0).mp (min_le_left _ _)
  have lean := isLean_single hK pos r hx0.le (min_le_right _ _)
  have moved := blame_lean_single hK pos g htr ha lean
  have far : 2 * ε < |rerunBlame K g s t a -
      blame (leanLaw hK dir lean) (twoPart s) g s t a| := by
    have h : 4 * ε < x * m := (div_lt_iff₀ hm0).mp low
    rw [moved, sub_add_cancel_left, abs_neg, abs_of_pos (by positivity)]
    linarith
  have good := right (isSampler_leanLaw hK dir (isLean_zero hK s))
  rw [blame_leanLaw_zero hK dir pos g ha] at good
  have told := ofReal_testingCost_le_lean hK dir lean far hδ hM good
    (right (isSampler_leanLaw hK dir lean))
  have factor : 0 ≤ moveNeed K g s t a r / (10 * ε ^ 2) :=
    div_nonneg (nonneg r) (by positivity)
  calc ENNReal.ofReal (testingCost δ / (10 * ε ^ 2) * moveNeed K g s t a r)
      = ENNReal.ofReal (moveNeed K g s t a r / (10 * ε ^ 2)) * ENNReal.ofReal (testingCost δ) := by
        rw [← ENNReal.ofReal_mul factor]
        congr 1
        ring
    _ ≤ _ := mul_le_mul_right told _
    _ ≤ _ := (lintegral_const_mul_le _ _).trans
        (lintegral_mono fun x => lintegral_const_mul_le _ _)
    _ ≤ _ := lintegral_mono fun y => lintegral_mono fun ω => by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun w _ => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul factor]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have only : ∑ r' : Fin T, 61 / 100 * ((Pi.single (r : ℕ) x : ℕ → ℝ) r' ^ 2 *
            (taken K s r' / (1 - taken K s r'))) * (menu w).brings (fun r => taken K s r) r' =
            61 / 100 * (x ^ 2 * (α / (1 - α))) * (menu w).brings (fun r => taken K s r) r := by
          rw [Finset.sum_eq_single r, Pi.single_eq_same]
          · intro r' _ ne
            rw [Pi.single_eq_of_ne fun h => ne (Fin.ext h)]
            ring
          · exact fun h => (h (Finset.mem_univ r)).elim
        have inv : α / (1 - α) = A⁻¹ := by rw [hA, inv_div]
        have mean := (menu w).brings_nonneg (α := fun r => taken K s r)
          (fun r => ⟨(hα r).le, hα1 r⟩) r
        rw [only, need, inv]
        have enough : m ^ 2 * A / (10 * ε ^ 2) * (61 / 100 * (x ^ 2 * A⁻¹)) ≤ 1 := by
          have sq : (x * m) ^ 2 ≤ (101 / 25 * ε) ^ 2 := pow_le_pow_left₀ (by positivity) up 2
          have eq : m ^ 2 * A / (10 * ε ^ 2) * (61 / 100 * (x ^ 2 * A⁻¹)) =
              61 / 1000 * (x * m) ^ 2 / ε ^ 2 := by
            field_simp
            ring
          rw [eq, div_le_one (by positivity)]
          nlinarith [sq_nonneg ε]
        calc _ = m ^ 2 * A / (10 * ε ^ 2) * (61 / 100 * (x ^ 2 * A⁻¹)) *
              (menu w).brings (fun r => taken K s r) r := by ring
          _ ≤ 1 * (menu w).brings (fun r => taken K s r) r := mul_le_mul_of_nonneg_right enough mean
          _ = _ := one_mul _

/-- **Either reruns settle the blame, or it has a price.** -/
theorem rerunsOrMoves : RerunsOrMoves.{u} := by
  intro V _ _ K hK g T s pos t a ha
  have hα (r : Fin T) : 0 < taken K s r := taken_pos pos r
  constructor
  · rintro same ⟨r, htr, move, part⟩
    let _ : MeasurableSpace V := ⊤
    have : DiscreteMeasurableSpace V := ⟨fun _ => trivial⟩
    have hx : 0 < min 1 ((1 - taken K s r) / taken K s r) / 4 :=
      div_pos (lt_min one_pos (div_pos (by linarith) (hα r))) (by norm_num)
    have lean := isLean_single hK pos r hx.le le_rfl
    have h := same (isSampler_leanLaw hK (isDirection_upward hK g T) lean)
    rw [blame_lean_single hK pos g htr ha lean] at h
    have := mul_pos (half_pos hx) move
    linarith
  · intro none U _ μ _ f sampler
    push Not at none
    have len : (before [] s t ++ [a]).length = t + 1 := by
      rw [List.length_append, List.length_singleton, length_before_nil]
    have settled : Settled K (taken K s) g (T - (t + 1)) (before [] s t ++ [a]) := by
      intro k y hk hy
      rw [len]
      have hr : t + 1 + k < T := by omega
      rcases (taken_le_one hK s (t + 1 + k)).eq_or_lt with h | h
      · exact .inl h
      right
      have zero := none ⟨t + 1 + k, hr⟩ (by
        rw [Fin.lt_def]
        simp only
        omega)
      let F (h : List V) : ℝ := ∑ b, K h b *
        |value K g (T - (t + 1 + k + 1)) (h ++ [b]) - value K g (T - (t + 1 + k)) h|
      have nonneg (h : List V) : 0 ≤ F h :=
        Finset.sum_nonneg fun b _ => mul_nonneg (hK.nonneg _ b) (abs_nonneg _)
      have move : value K F (t + 1 + k - (t + 1)) (before [] s t ++ [a]) = 0 := by
        refine le_antisymm (not_lt.mp fun pos => ?_) (meanMove_nonneg hK g s t a ⟨t + 1 + k, hr⟩)
        exact (zero pos).not_gt h
      rw [show (t + 1 + k : ℕ) - (t + 1) = k by omega] at move
      have terms : ∑ y : Fin k → V, traceMass K (before [] s t ++ [a]) k y *
          F (before [] s t ++ [a] ++ List.ofFn y) = 0 := move
      have term := (Finset.sum_eq_zero_iff_of_nonneg fun (y : Fin k → V) _ => mul_nonneg
        (traceMass_nonneg K hK.nonneg (before [] s t ++ [a]) k y)
        (nonneg (before [] s t ++ [a] ++ List.ofFn y))).mp terms y (Finset.mem_univ y)
      have here : ∑ b, K (before [] s t ++ [a] ++ List.ofFn y) b *
          |value K g (T - (t + 1 + k + 1)) (before [] s t ++ [a] ++ List.ofFn y ++ [b]) -
            value K g (T - (t + 1 + k)) (before [] s t ++ [a] ++ List.ofFn y)| = 0 :=
        (mul_eq_zero.mp term).resolve_left hy.ne'
      have each (b : V) (hb : 0 < K (before [] s t ++ [a] ++ List.ofFn y) b) :
          value K g (T - (t + 1) - (k + 1)) (before [] s t ++ [a] ++ List.ofFn y ++ [b]) =
            value K g (T - (t + 1 + k)) (before [] s t ++ [a] ++ List.ofFn y) := by
        have h := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => mul_nonneg
          (hK.nonneg _ b) (abs_nonneg _)).mp here b (Finset.mem_univ b)
        have h' := abs_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hb.ne')
        have e : T - (t + 1) - (k + 1) = T - (t + 1 + k + 1) := by omega
        rw [e]
        exact sub_eq_zero.mp h'
      exact fun b b' hb hb' => (each b hb).trans (each b' hb').symm
    have ends := (blameCases hK (taken_pos pos) (taken_le_one hK s) g _ _).1 settled
    have range := blameRange hK g s pos sampler t a ha
    unfold worstBlame bestBlame at range
    rw [ends.1, ends.2] at range
    exact le_antisymm range.2 range.1

end WhichStep.Replay
