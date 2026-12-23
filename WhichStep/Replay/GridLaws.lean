module

public import Mathlib.Data.Pi.Interval
public import WhichStep.Replay.GridAnswers
public import WhichStep.Replay.LongListsStatement

/-! # The laws of a grid and the answers of a sampler to them

`gridLaw h M x` is the law on the set `M` of tokens with the weights `exp (x a * h)`, for integers
`x a`. These are the laws whose log-odds are multiples of `h`.

* `exists_eq_gridLaw`: every law with log-odds on the grid has this form, with small integers. So
  the list of `LongListsStatement` is finite (`gridList_finite`).
* `ae_stableAnswers`: the answers of an exact and stable sampler to the laws of the grid satisfy
  the conditions of `GridAnswers` for almost every noise, for all laws at once.
* `duel_law_fst` and `duel_law_snd`: in a law on two tokens, the chance of each answer is the
  logistic function of the log-odds of that token.
-/

@[expose] public section

namespace WhichStep.Replay

open Finset MeasureTheory
open Basic.Choice (isProbVec_maskedSoftmax maskedSoftmax maskedSoftmax_denom_pos
  maskedSoftmax_of_mem maskedSoftmax_of_not_mem maskedSoftmax_pos_iff log_maskedSoftmax)
open Basic.Probability (IsFullSupport IsProbVec)
open Basic.Sampling (IsCalibratedOn)

section Laws

variable {V : Type*} [DecidableEq V] {k : ℕ} {h : ℝ} {M : Finset V} {x : V → ℤ}

/-- The law on the set `M` of tokens with the weights `exp (x a * h)`. -/
noncomputable def gridLaw (h : ℝ) (M : Finset V) (x : V → ℤ) : V → ℝ :=
  maskedSoftmax M fun a => x a * h

theorem gridLaw_mem_gridList [Fintype V] (hh : 0 < h) (fit : FitsGrid k M x) :
    gridLaw h M x ∈ gridList h (2 * (k * h)) := by
  refine ⟨isProbVec_maskedSoftmax _ fit.1, fun a b ha hb => ?_⟩
  have ma := (maskedSoftmax_pos_iff _ fit.1 a).mp ha
  have mb := (maskedSoftmax_pos_iff _ fit.1 b).mp hb
  have e : Real.log (gridLaw h M x a / gridLaw h M x b) = ((x a - x b : ℤ) : ℝ) * h := by
    rw [Real.log_div ha.ne' hb.ne', gridLaw, log_maskedSoftmax _ fit.1 ma,
      log_maskedSoftmax _ fit.1 mb]
    push_cast
    ring
  refine ⟨⟨_, e⟩, ?_⟩
  have size : |((x a - x b : ℤ) : ℝ)| ≤ 2 * k := by
    have := abs_le.mpr ⟨by linarith [fit.2 b mb a ma], fit.2 a ma b mb⟩
    exact_mod_cast this
  rw [e, abs_mul, abs_of_pos hh]
  nlinarith

/-- A law with log-odds on the grid of size at most `m * h`, and a token `o` of positive
probability: the law has the form `gridLaw` with integers of size at most `m` that are `0` at
`o`. -/
theorem exists_eq_gridLaw [Fintype V] {m : ℕ} (hh : 0 < h) {r : V → ℝ} (hr : IsProbVec r)
    (grid : OddsOnGrid h (m * h) r) {o : V} (ho : 0 < r o) :
    ∃ x : V → ℤ, x o = 0 ∧ (∀ a, |x a| ≤ m) ∧ r = gridLaw h {a | 0 < r a} x := by
  have ex (a : V) : ∃ z : ℤ, (a = o → z = 0) ∧ |z| ≤ m ∧
      (0 < r a → r a = Real.exp (z * h) * r o) := by
    by_cases ao : a = o
    · exact ⟨0, fun _ => rfl, by simp, fun _ => by simp [ao]⟩
    by_cases ha : 0 < r a
    · obtain ⟨⟨z, hz⟩, size⟩ := grid a o ha ho
      refine ⟨z, fun e => absurd e ao, ?_, fun _ => ?_⟩
      · rw [hz, abs_mul, abs_of_pos hh] at size
        have := le_of_mul_le_mul_right size hh
        exact_mod_cast this
      · rw [← hz, Real.exp_log (div_pos ha ho), div_mul_cancel₀ _ ho.ne']
    · exact ⟨0, fun _ => rfl, by simp, fun h => absurd h ha⟩
  choose x base size hx using ex
  refine ⟨x, base o rfl, size, ?_⟩
  have mass : (∑ b with 0 < r b, Real.exp (x b * h)) * r o = 1 := by
    rw [sum_mul, ← hr.2, sum_filter]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : 0 < r b
    · rw [ite_eq_left hb, ← hx b hb]
    · rw [ite_eq_right hb]
      exact le_antisymm (hr.1 b) (not_lt.mp hb)
  have pos : 0 < ∑ b with 0 < r b, Real.exp (x b * h) :=
    sum_pos (fun _ _ => Real.exp_pos _) ⟨o, mem_filter.mpr ⟨mem_univ o, ho⟩⟩
  funext a
  by_cases ha : 0 < r a
  · rw [gridLaw, maskedSoftmax_of_mem _ (mem_filter.mpr ⟨mem_univ a, ha⟩), hx a ha,
      eq_div_iff pos.ne', mul_assoc, mul_comm (r o), mass, mul_one]
  · rw [gridLaw, maskedSoftmax_of_not_mem _ (by simpa using ha)]
    exact le_antisymm (not_lt.mp ha) (hr.1 a)

/-- The same for a law in which every token has positive probability. -/
theorem exists_eq_gridLaw_univ [Fintype V] {m : ℕ} (hh : 0 < h) {r : V → ℝ} (hr : IsProbVec r)
    (full : IsFullSupport r) (grid : OddsOnGrid h (m * h) r) (o : V) :
    ∃ x : V → ℤ, x o = 0 ∧ (∀ a, |x a| ≤ m) ∧ r = gridLaw h univ x := by
  have h := exists_eq_gridLaw hh hr grid (full o)
  simpa only [full.pos, filter_true] using h

/-- There are finitely many laws with log-odds on the grid up to a given size. -/
theorem gridList_finite [Fintype V] (m : ℕ) (hh : 0 < h) :
    (gridList h (m * h) : Set (V → ℝ)).Finite := by
  refine ((Set.finite_univ (α := Finset V)).prod
    (Set.finite_Icc (fun _ : V => -(m : ℤ)) fun _ => (m : ℤ))).image
      (fun z : Finset V × (V → ℤ) => gridLaw h z.1 z.2) |>.subset ?_
  intro r hr
  obtain ⟨o, ho⟩ : ∃ o, 0 < r o := by
    by_contra! none
    have := hr.1.2 ▸ sum_nonpos fun a (_ : a ∈ univ) => none a
    linarith
  obtain ⟨x, -, size, e⟩ := exists_eq_gridLaw hh hr.1 hr.2 ho
  exact ⟨(_, x), ⟨Set.mem_univ _, fun a => (abs_le.mp (size a)).1, fun a => (abs_le.mp (size a)).2⟩,
    e.symm⟩

variable {i j : V}

/-- The first token of a law on two tokens has the logistic function of its log-odds as its
probability. -/
theorem gridLaw_pair_fst (ij : i ≠ j) (t : ℤ) :
    gridLaw h {i, j} (Pi.single i t) i = Real.sigmoid (t * h) := by
  rw [gridLaw, maskedSoftmax_of_mem _ (by simp), sum_pair ij, Pi.single_eq_same,
    Pi.single_eq_of_ne ij.symm, Real.sigmoid_def, Real.exp_neg]
  simp only [Int.cast_zero, zero_mul, Real.exp_zero]
  field_simp

/-- The second token of a law on two tokens. -/
theorem gridLaw_pair_snd (ij : i ≠ j) (t : ℤ) :
    gridLaw h {i, j} (Pi.single i t) j = Real.sigmoid (-(t * h)) := by
  rw [gridLaw, maskedSoftmax_of_mem _ (by simp), sum_pair ij, Pi.single_eq_same,
    Pi.single_eq_of_ne ij.symm, Real.sigmoid_def, neg_neg]
  simp only [Int.cast_zero, zero_mul, Real.exp_zero, one_div]
  rw [add_comm]

end Laws

section Sampler

variable {n k : ℕ} {h : ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)}

/-- The answers of a sampler to the laws of the grid, for one noise. -/
noncomputable def gridAnswers (S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)) (h : ℝ) (ω : Ω)
    (M : Finset (Fin (n + 3))) (x : Fin (n + 3) → ℤ) : Fin (n + 3) := S (gridLaw h M x) ω

/-- Let a sampler be exact and stable on the list. For almost every noise, all its answers to the
laws of the grid lie in the right sets, and they change only to tokens that gain. -/
theorem ae_stableAnswers (hh : 0 < h) (cal : IsCalibratedOn (gridList h (2 * (k * h))) μ S)
    (stab : IsStableOn (gridList h (2 * (k * h))) μ S) :
    ∀ᵐ ω ∂μ, StableAnswers k (gridAnswers S h ω) := by
  have mem (M : Finset (Fin (n + 3))) (x : Fin (n + 3) → ℤ) :
      ∀ᵐ ω ∂μ, FitsGrid k M x → gridAnswers S h ω M x ∈ M := by
    by_cases fit : FitsGrid k M x
    · have each (a : Fin (n + 3)) : ∀ᵐ ω ∂μ, a ∉ M → gridAnswers S h ω M x ≠ a := by
        by_cases ha : a ∈ M
        · exact ae_of_all _ fun _ no => absurd ha no
        · have zero := cal _ (gridLaw_mem_gridList hh fit) a
          rw [gridLaw, maskedSoftmax_of_not_mem _ ha, measureReal_eq_zero_iff] at zero
          exact (measure_eq_zero_iff_ae_notMem.mp zero).mono fun ω hω _ => hω
      filter_upwards [ae_all_iff.mpr each] with ω hω _
      by_contra no
      exact hω _ no rfl
    · exact ae_of_all _ fun _ yes => absurd yes fit
  have rise (M M' : Finset (Fin (n + 3))) (x x' : Fin (n + 3) → ℤ) (i j : Fin (n + 3)) :
      ∀ᵐ ω ∂μ, FitsGrid k M x → FitsGrid k M' x' → gridAnswers S h ω M x = i →
        gridAnswers S h ω M' x' = j → i ≠ j → i ∈ M → i ∈ M' → j ∈ M → j ∈ M' →
          x j - x i < x' j - x' i := by
    by_cases all : (FitsGrid k M x ∧ FitsGrid k M' x') ∧ i ≠ j ∧ (i ∈ M ∧ i ∈ M') ∧
        (j ∈ M ∧ j ∈ M') ∧ x' j - x' i ≤ x j - x i
    · obtain ⟨⟨fit, fit'⟩, ij, ⟨hi, hi'⟩, ⟨hj, hj'⟩, le⟩ := all
      have null := stab _ (gridLaw_mem_gridList hh fit) _ (gridLaw_mem_gridList hh fit') i j ij (by
        have den := maskedSoftmax_denom_pos (fun a => (x a : ℝ) * h) fit.1
        have den' := maskedSoftmax_denom_pos (fun a => (x' a : ℝ) * h) fit'.1
        have le' : (x' j : ℝ) + x i ≤ x' i + x j := by
          have : x' j + x i ≤ x' i + x j := by omega
          exact_mod_cast this
        simp only [gridLaw]
        rw [maskedSoftmax_of_mem _ hi, maskedSoftmax_of_mem _ hj, maskedSoftmax_of_mem _ hi',
          maskedSoftmax_of_mem _ hj', div_mul_div_comm, div_mul_div_comm, ← Real.exp_add,
          ← Real.exp_add]
        refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (mul_pos den' den).le
        nlinarith)
      exact (measure_eq_zero_iff_ae_notMem.mp null).mono fun ω no _ _ hi hj => absurd ⟨hi, hj⟩ no
    · exact ae_of_all _ fun _ fit fit' _ _ ij hi hi' hj hj' =>
        not_le.mp fun le => all ⟨⟨fit, fit'⟩, ij, ⟨hi, hi'⟩, ⟨hj, hj'⟩, le⟩
  have mem' := ae_all_iff.mpr fun M => ae_all_iff.mpr (mem M)
  have rise' := ae_all_iff.mpr fun M => ae_all_iff.mpr fun M' => ae_all_iff.mpr fun x =>
    ae_all_iff.mpr fun x' => ae_all_iff.mpr fun i => ae_all_iff.mpr (rise M M' x x' i)
  filter_upwards [mem', rise'] with ω inside gains
  refine ⟨fun fit => inside _ _ fit, fun {M x M' x' i j} fit fit' hi hj ij hi' hj' => ?_⟩
  exact gains M M' x x' i j fit fit' hi hj ij (hi ▸ inside _ _ fit) hi' hj' (hj ▸ inside _ _ fit')

variable {i j : Fin (n + 3)} {t : ℤ}

omit [IsProbabilityMeasure μ] in
/-- The chance that the first token wins in a law on two tokens. -/
theorem duel_law_fst (hh : 0 < h) (cal : IsCalibratedOn (gridList h (2 * (k * h))) μ S)
    (ij : i ≠ j) (ht : |t| ≤ 2 * k) :
    μ.real {ω | gridDuel (gridAnswers S h ω) i j t = i} = Real.sigmoid (t * h) :=
  (cal _ (gridLaw_mem_gridList hh (fits_pair ij ht)) i).trans (gridLaw_pair_fst ij t)

omit [IsProbabilityMeasure μ] in
/-- The chance that the second token wins in a law on two tokens. -/
theorem duel_law_snd (hh : 0 < h) (cal : IsCalibratedOn (gridList h (2 * (k * h))) μ S)
    (ij : i ≠ j) (ht : |t| ≤ 2 * k) :
    μ.real {ω | gridDuel (gridAnswers S h ω) i j t = j} = Real.sigmoid (-(t * h)) :=
  (cal _ (gridLaw_mem_gridList hh (fits_pair ij ht)) j).trans (gridLaw_pair_snd ij t)

end Sampler

end WhichStep.Replay
