module

public import WhichStep.Basic.Concentration
public import WhichStep.Replay.LongAveragesStatement

/-! # The average score of a long run, alone and given another run

Let `φ` solve the Poisson equation `φ = r - ρ + P φ`. Along a run the sum of `r - ρ` is a sum of
increments `φ (next state) - (P φ) (state)` up to two boundary terms. The increments have mean zero
given the past and lie in an interval of length `D`. So the sum has the exponential moments of
Hoeffding's lemma (`sum_exp_averageScore_le`).

This is a statement about one run alone. Let this run be a replay. The mean of its average score,
given any other observation on the same probability space, has no heavier tails by convexity
(`eventMass_condMean_averageScore_le`, `longAveragesAnyReplay`). If the observation is the run
itself, this is the tail of its own average score (`eventMass_averageScore_lt`).
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open Basic.Decision (centered expectation integral_comp_eq_sum_fibres
  integrable_comp_of_measurableFibres)
open Basic.Probability (IsRowStochastic IsTokenSupermartingale eventMass eventMass_def
  eventMass_empty eventMass_mono hoeffdingProcess hoeffdingProcess_isTokenTestSupermartingale
  pathSum pathSum_eq_sum_before pushMass pushMass_integral toMeasure toMeasure_real_singleton)
open Basic.Sampling (IsCalibrated MeasurableFibres)
open Basic.Sequence (TokenKernel before isProbVec_traceMass sum_cons traceMass traceMass_cons
  traceMass_nonneg traceMass_prod)
open Basic.Concentration (eventMass_abs_condMean_le)
open Basic.Processes (exists_poisson_range)

universe u v w

/-! ### One long run -/

section OneRun

variable {V Z : Type u} [Fintype V] {K : TokenKernel V}

/-- The mean of a token supermartingale after `n` tokens is at most its first value. -/
theorem expectation_supermartingale_le (nonneg : ∀ h v, 0 ≤ K h v) {h : List V} {M : List V → ℝ}
    (hM : IsTokenSupermartingale K h M) (n : ℕ) :
    ∑ y, traceMass K h n y * M (List.ofFn y) ≤ M [] := by
  induction n generalizing h M with
  | zero => simp
  | succ n ih =>
    rw [sum_cons]
    calc ∑ v, ∑ y : Fin n → V, traceMass K h (n + 1) (Fin.cons v y) *
          M (List.ofFn (Fin.cons v y : Fin (n + 1) → V))
        = ∑ v, K h v * ∑ y, traceMass K (h ++ [v]) n y * M (v :: List.ofFn y) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [traceMass_cons, List.ofFn_succ, mul_assoc]
          simp only [Fin.cons_zero, Fin.cons_succ]
      _ ≤ ∑ v, K h v * M [v] := Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left (ih (hM.shift v)) (nonneg h v)
      _ ≤ M [] := by simpa [expectation] using hM.2 []

variable [Fintype Z] [DecidableEq Z] {state : List V → Z} {P : Matrix Z Z ℝ} {S : Set Z}

/-- The mean of a function of the next state. -/
theorem HasStepLaw.expectation_next (law : HasStepLaw K state P) (φ : Z → ℝ) (h : List V) :
    expectation (K h) (fun b => φ (state (h ++ [b]))) = ∑ w, P (state h) w * φ w := by
  rw [← law h, pushMass_integral]
  rfl

omit [Fintype Z] in
/-- A possible run does not leave a set of states that the step law cannot leave. -/
theorem HasStepLaw.state_mem (law : HasStepLaw K state P) (rows : IsRowStochastic K)
    (closed : ∀ z ∈ S, ∀ w, 0 < P z w → w ∈ S) {h : List V} (start : state h ∈ S) {n : ℕ}
    {y : Fin n → V} (pos : 0 < traceMass K h n y) {k : ℕ} (hk : k ≤ n) :
    state (h ++ (List.ofFn y).take k) ∈ S := by
  induction k with
  | zero => simpa using start
  | succ k ih =>
    have hk' : k < n := hk
    rw [List.take_succ_eq_append_getElem (by simpa using hk'), List.getElem_ofFn,
      ← List.append_assoc]
    refine closed _ (ih hk'.le) _ ?_
    rw [← law, pushMass]
    have factor : 0 < K (h ++ (List.ofFn y).take k) (y ⟨k, hk'⟩) := by
      rw [traceMass_prod] at pos
      refine (rows.nonneg _ _).lt_of_ne fun zero => pos.ne' ?_
      exact Finset.prod_eq_zero (i := (⟨k, hk'⟩ : Fin n)) (Finset.mem_univ _) zero.symm
    refine Finset.sum_pos' (fun b _ => by split <;> simp [rows.nonneg]) ⟨y ⟨k, hk'⟩, ?_⟩
    simpa using factor

omit [Fintype V] [Fintype Z] [DecidableEq Z] in
private theorem take_length_add (h l : List V) (i : ℕ) :
    (h ++ l).take (h.length + i) = h ++ l.take i := by
  rw [List.take_append, List.take_of_length_le (l := h) (by omega), Nat.add_sub_cancel_left]

/-- Adding up the Poisson equation along a path. -/
private theorem sum_sub_eq {s φ ψ : ℕ → ℝ} {ρ : ℝ} {k : ℕ} (eq : ∀ i ≤ k, φ i = s i - ρ + ψ i) :
    ∑ i ∈ Finset.range (k + 1), (s i - ρ) =
      φ 0 - ψ k + ∑ i ∈ Finset.range k, (φ (i + 1) - ψ i) := by
  induction k with
  | zero => simp [eq 0 le_rfl]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih fun i hi => eq i (by omega), Finset.sum_range_succ (n := k),
      eq (k + 1) le_rfl]
    ring

/-- A sum over the steps of a run that only counts the steps after `m, …, m + k - 1` tokens. -/
private theorem sum_window (F : ℕ → ℝ) {l n m k : ℕ} (low : l ≤ m) (high : m + k ≤ l + n) :
    ∑ i : Fin n, (if m ≤ l + i ∧ l + i < m + k then F (l + i) else 0) =
      ∑ i ∈ Finset.range k, F (m + i) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if m ≤ l + i ∧ l + i < m + k then F (l + i) else 0) n,
    ← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun i => m + i - l) (fun i => l + i - m) ?_ ?_ ?_ ?_ ?_ <;>
    intro i hi <;> simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
  · omega
  · omega
  · omega
  · omega
  · congr 1
    omega

/-- **Exponential moments of the average score.** Let `φ` solve the Poisson equation on `S`, and let
its values lie in an interval of length `D`. On a run that starts in `S`, the sum of the scores of
`T` states in a row, minus `T * ρ`, has exponential moments of at most
`exp (|l| * D + l ^ 2 * D ^ 2 * T / 8)`. -/
theorem sum_exp_averageScore_le (rows : IsRowStochastic K) (rowsP : IsRowStochastic P)
    (law : HasStepLaw K state P) (closed : ∀ z ∈ S, ∀ w, 0 < P z w → w ∈ S) {r φ : Z → ℝ}
    {ρ lo D : ℝ} (hD : 0 < D)
    (poisson : ∀ z ∈ S, φ z = r z - ρ + ∑ w, P z w * φ w)
    (range : ∀ z, φ z ∈ Set.Icc lo (lo + D)) {h : List V} (start : state h ∈ S) {n m T : ℕ}
    (low : h.length ≤ m) (high : m + T ≤ h.length + n + 1) (hT : 0 < T) (l : ℝ) :
    ∑ y, traceMass K h n y *
        Real.exp (l * (T * (averageScore state r m T (h ++ List.ofFn y) - ρ))) ≤
      Real.exp (|l| * D + l ^ 2 * D ^ 2 * T / 8) := by
  obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
  let g (h' : List V) (v : V) : ℝ := (φ (state (h' ++ [v])) - lo) / D
  let a (h' : List V) : ℝ := if m ≤ h'.length ∧ h'.length < m + k then 1 else 0
  have hg (h' : List V) (v : V) : g h' v ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr (range _).1) hD.le,
      (div_le_one hD).mpr (by linarith [(range (state (h' ++ [v]))).2])⟩
  have ha (h' : List V) : a h' ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [a]
    split <;> simp
  let M := hoeffdingProcess K g a (l * D) h
  have mean : ∑ y, traceMass K h n y * M (List.ofFn y) ≤ 1 := by
    have test := hoeffdingProcess_isTokenTestSupermartingale rows hg ha h (l * D)
    exact (expectation_supermartingale_le rows.nonneg test.1 n).trans test.2
  have stepMean (h' : List V) (v : V) : D * centered (K h') (g h') v =
      φ (state (h' ++ [v])) - ∑ w, P (state h') w * φ w := by
    have : expectation (K h') (g h') = ((∑ w, P (state h') w * φ w) - lo) / D := by
      rw [← law.expectation_next φ h']
      simp only [expectation, g, mul_div_assoc', ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul, rows.sum_eq_one, one_mul]
    rw [centered, this]
    simp only [g]
    field_simp
    ring
  have pointwise (y : Fin n → V) (pos : 0 < traceMass K h n y) :
      Real.exp (l * (((k + 1 : ℕ) : ℝ) *
          (averageScore state r m (k + 1) (h ++ List.ofFn y) - ρ))) ≤
        Real.exp (|l| * D + l ^ 2 * D ^ 2 * ((k + 1 : ℕ) : ℝ) / 8) * M (List.ofFn y) := by
    set z : ℕ → Z := fun j => state ((h ++ List.ofFn y).take j) with hz
    have inside (i : ℕ) (hi : i ≤ k) : z (m + i) ∈ S := by
      have := law.state_mem rows closed start pos (k := m + i - h.length) (by omega)
      rwa [← take_length_add, Nat.add_sub_cancel' (by omega)] at this
    have scores : ((k + 1 : ℕ) : ℝ) * (averageScore state r m (k + 1) (h ++ List.ofFn y) - ρ) =
        ∑ i ∈ Finset.range (k + 1), (r (z (m + i)) - ρ) := by
      rw [averageScore, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_sub, mul_div_cancel₀ _ (by positivity)]
    have split := sum_sub_eq (s := fun i => r (z (m + i))) (φ := fun i => φ (z (m + i)))
      (ψ := fun i => ∑ w, P (z (m + i)) w * φ w) (ρ := ρ) (k := k)
      fun i hi => poisson _ (inside i hi)
    have history (i : Fin n) : before h y i = (h ++ List.ofFn y).take (h.length + i) :=
      (take_length_add h _ i).symm
    have next (i : Fin n) : before h y i ++ [y i] = (h ++ List.ofFn y).take (h.length + i + 1) := by
      rw [add_assoc, take_length_add, List.take_succ_eq_append_getElem (by simp), List.getElem_ofFn,
        ← List.append_assoc]
      rfl
    have length (i : Fin n) : (before h y i).length = h.length + i := by
      simp only [before, List.length_append, List.length_take, List.length_ofFn]
      omega
    have increments : D * pathSum (fun h' v => a h' * centered (K h') (g h') v) h (List.ofFn y) =
        ∑ i ∈ Finset.range k, (φ (z (m + i + 1)) - ∑ w, P (z (m + i)) w * φ w) := by
      rw [pathSum_eq_sum_before, Finset.mul_sum, ← sum_window
        (fun j => φ (z (j + 1)) - ∑ w, P (z j) w * φ w) (l := h.length) (n := n) low (by omega)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [a, length]
      split_ifs
      · rw [one_mul, stepMean, next, history]
      · simp
    have weights : pathSum (fun h' _ => a h') h (List.ofFn y) = k := by
      rw [pathSum_eq_sum_before]
      simp only [a, length]
      rw [sum_window (fun _ => 1) low (by omega)]
      simp
    have average : ∑ w, P (z (m + k)) w * φ w ∈ Set.Icc lo (lo + D) := by
      have weight (c : ℝ) : ∑ w, P (z (m + k)) w * c = c := by
        rw [← Finset.sum_mul, rowsP.sum_eq_one, one_mul]
      constructor
      · rw [← weight lo]
        exact Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (range w).1 (rowsP.nonneg _ w)
      · rw [← weight (lo + D)]
        exact Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (range w).2 (rowsP.nonneg _ w)
    have boundary : l * (φ (z (m + 0)) - ∑ w, P (z (m + k)) w * φ w) ≤ |l| * D := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) (abs_nonneg l) <;>
        linarith [(range (z (m + 0))).1, (range (z (m + 0))).2, average.1, average.2]
    rw [show M (List.ofFn y) = Real.exp (l * D *
        pathSum (fun h' v => a h' * centered (K h') (g h') v) h (List.ofFn y) -
        (l * D) ^ 2 / 8 * pathSum (fun h' _ => a h') h (List.ofFn y)) from rfl,
      ← Real.exp_add, Real.exp_le_exp, scores, split, weights, mul_add, mul_assoc l D, increments]
    have rest : (l * D) ^ 2 / 8 * k ≤ l ^ 2 * D ^ 2 * ((k + 1 : ℕ) : ℝ) / 8 := by
      push_cast
      nlinarith [sq_nonneg (l * D)]
    simp only [← add_assoc] at boundary ⊢
    linarith
  calc ∑ y, traceMass K h n y * Real.exp (l * (((k + 1 : ℕ) : ℝ) *
        (averageScore state r m (k + 1) (h ++ List.ofFn y) - ρ)))
      ≤ ∑ y, Real.exp (|l| * D + l ^ 2 * D ^ 2 * ((k + 1 : ℕ) : ℝ) / 8) *
          (traceMass K h n y * M (List.ofFn y)) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rcases (traceMass_nonneg K rows.nonneg h n y).eq_or_lt with zero | pos
        · simp [← zero]
        · exact (mul_le_mul_of_nonneg_left (pointwise y pos) pos.le).trans_eq (by ring)
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right (Real.exp_pos _).le mean

end OneRun

/-! ### Any run and any replay -/

section AnyReplay

variable {V Z : Type u} [Fintype V] [Fintype Z] [DecidableEq Z] {K : TokenKernel V}
  {state : List V → Z} {P : Matrix Z Z ℝ} {S : Set Z} {Ω : Type v} {R : Type w}
  [MeasurableSpace Ω] [Fintype R] {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- **The tail for any run and any replay.** The replay by itself has the law of `n` tokens of the
agent after `h`. The mean of its average score given the value of `run` differs from `ρ` by
`D * (1 + c * √T) / T` or more with probability at most `2 * exp (-2 * c ^ 2)`. Here `D` is any
positive number that is at least the length of an interval with all values of a solution of the
Poisson equation. -/
theorem eventMass_condMean_averageScore_le (rows : IsRowStochastic K) (rowsP : IsRowStochastic P)
    (law : HasStepLaw K state P) (closed : ∀ z ∈ S, ∀ w, 0 < P z w → w ∈ S) {r φ : Z → ℝ}
    {ρ lo D : ℝ} (hD : 0 < D) (poisson : ∀ z ∈ S, φ z = r z - ρ + ∑ w, P z w * φ w)
    (range : ∀ z, φ z ∈ Set.Icc lo (lo + D)) {run : Ω → R} (hrun : MeasurableFibres run) {n : ℕ}
    {replay : Ω → Fin n → V} (hreplay : MeasurableFibres replay) {h : List V}
    (calibrated : IsCalibrated ν replay (traceMass K h n)) (start : state h ∈ S) {m T : ℕ}
    (low : h.length ≤ m) (high : m + T ≤ h.length + n + 1) (hT : 0 < T) {c : ℝ} (hc : 0 ≤ c) :
    eventMass (fun s => ν.real {ω | run ω = s})
        {s | D * (1 + c * √T) / T ≤
          |∫ ω, averageScore state r m T (h ++ List.ofFn (replay ω))
            ∂ProbabilityTheory.cond ν {ω | run ω = s} - ρ|} ≤
      2 * Real.exp (-2 * c ^ 2) := by
  classical
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have root : 0 < √(T : ℝ) := Real.sqrt_pos.mpr hT'
  have square : √(T : ℝ) * √T = T := Real.mul_self_sqrt hT'.le
  let G (y : Fin n → V) : ℝ := T * (averageScore state r m T (h ++ List.ofFn y) - ρ)
  let l : ℝ := 4 * c / (D * √T)
  have hl : 0 ≤ l := div_nonneg (by linarith) (mul_pos hD root).le
  have moment (l' : ℝ) (abs : |l'| = l) :
      ∫ ω, Real.exp (l' * G (replay ω)) ∂ν ≤ Real.exp (l * D + l ^ 2 * D ^ 2 * T / 8) := by
    rw [integral_comp_eq_sum_fibres hreplay fun y => Real.exp (l' * G y)]
    have key := sum_exp_averageScore_le rows rowsP law closed hD poisson range start low high hT l'
    rw [abs, ← sq_abs l', abs] at key
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)) key
    rw [calibrated y]
  have tail := eventMass_abs_condMean_le (G := fun ω => G (replay ω)) hrun
    (integrable_comp_of_measurableFibres hreplay G) hl
    (integrable_comp_of_measurableFibres hreplay fun y => Real.exp (l * G y))
    (integrable_comp_of_measurableFibres hreplay fun y => Real.exp (-l * G y))
    (moment l (abs_of_nonneg hl)) (moment (-l) (by rw [abs_neg, abs_of_nonneg hl]))
    (D * (1 + c * √T))
  have exponent : l * D + l ^ 2 * D ^ 2 * T / 8 + -l * (D * (1 + c * √T)) = -2 * c ^ 2 := by
    have first : l * D * √T = 4 * c := by
      simp only [l]
      field_simp
    have second : l ^ 2 * D ^ 2 * T = 16 * c ^ 2 := by
      rw [← square]
      calc l ^ 2 * D ^ 2 * (√(T : ℝ) * √T) = (l * D * √T) ^ 2 := by ring
        _ = 16 * c ^ 2 := by rw [first]; ring
    calc _ = l ^ 2 * D ^ 2 * T / 8 - c * (l * D * √T) := by ring
      _ = -2 * c ^ 2 := by rw [first, second]; ring
  rw [mul_assoc, ← Real.exp_add, exponent] at tail
  refine le_trans ?_ tail
  rw [eventMass_def, eventMass_def]
  refine Finset.sum_le_sum fun s _ => ?_
  rcases (measureReal_nonneg (μ := ν) (s := {ω | run ω = s})).eq_or_lt with zero | pos
  · simp [← zero]
  · have : IsProbabilityMeasure (ProbabilityTheory.cond ν {ω | run ω = s}) :=
      ProbabilityTheory.cond_isProbabilityMeasure fun none => pos.ne (by
        rw [measureReal_def, none, ENNReal.toReal_zero])
    have mean : ∫ ω, G (replay ω) ∂ProbabilityTheory.cond ν {ω | run ω = s} =
        T * (∫ ω, averageScore state r m T (h ++ List.ofFn (replay ω))
          ∂ProbabilityTheory.cond ν {ω | run ω = s} - ρ) := by
      simp only [G]
      rw [integral_const_mul, integral_sub (integrable_comp_of_measurableFibres hreplay
        fun y => averageScore state r m T (h ++ List.ofFn y)) (integrable_const ρ)]
      simp
    split_ifs with far far'
    · exact le_rfl
    · refine absurd ?_ far'
      simp only [Set.mem_ofPred_eq] at far ⊢
      rw [mean, abs_mul, abs_of_pos hT']
      rwa [div_le_iff₀' hT'] at far
    · exact pos.le
    · exact le_rfl

/-- The same tail for a number `D ≥ 0`, which can be zero, and for differences that are larger than
`D * (1 + c * √T) / T`. -/
theorem eventMass_condMean_averageScore_lt (rows : IsRowStochastic K) (rowsP : IsRowStochastic P)
    (law : HasStepLaw K state P) (closed : ∀ z ∈ S, ∀ w, 0 < P z w → w ∈ S) {r φ : Z → ℝ}
    {ρ lo D : ℝ} (hD : 0 ≤ D) (poisson : ∀ z ∈ S, φ z = r z - ρ + ∑ w, P z w * φ w)
    (range : ∀ z, φ z ∈ Set.Icc lo (lo + D)) {run : Ω → R} (hrun : MeasurableFibres run) {n : ℕ}
    {replay : Ω → Fin n → V} (hreplay : MeasurableFibres replay) {h : List V}
    (calibrated : IsCalibrated ν replay (traceMass K h n)) (start : state h ∈ S) {m T : ℕ}
    (low : h.length ≤ m) (high : m + T ≤ h.length + n + 1) (hT : 0 < T) {c : ℝ} (hc : 0 ≤ c) :
    eventMass (fun s => ν.real {ω | run ω = s})
        {s | D * (1 + c * √T) / T <
          |∫ ω, averageScore state r m T (h ++ List.ofFn (replay ω))
            ∂ProbabilityTheory.cond ν {ω | run ω = s} - ρ|} ≤
      2 * Real.exp (-2 * c ^ 2) := by
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  let A (s : R) : ℝ := |∫ ω, averageScore state r m T (h ++ List.ofFn (replay ω))
    ∂ProbabilityTheory.cond ν {ω | run ω = s} - ρ|
  let k : ℝ := (1 + c * √T) / T
  have hk : 0 < k := div_pos (by positivity) hT'
  have shape (E : ℝ) : E * (1 + c * √T) / T = E * k := mul_div_assoc _ _ _
  simp only [shape]
  change eventMass _ {s | D * k < A s} ≤ _
  rcases Set.eq_empty_or_nonempty {s | D * k < A s} with none | some
  · rw [none, eventMass_empty]
    positivity
  · obtain ⟨s₀, hs₀, least⟩ := Set.exists_min_image _ A (Set.toFinite {s | D * k < A s}) some
    have larger : D < A s₀ / k := (lt_div_iff₀ hk).mpr hs₀
    have key := eventMass_condMean_averageScore_le rows rowsP law closed (D := A s₀ / k)
      (hD.trans_lt larger) poisson
      (fun z => ⟨(range z).1, (range z).2.trans (by linarith)⟩) hrun hreplay calibrated start low
      high hT hc
    simp only [shape, div_mul_cancel₀ _ hk.ne'] at key
    exact (eventMass_mono (fun s => measureReal_nonneg) fun s hs => least s hs).trans key

omit [Fintype R] in
/-- **The average score of the run itself.** On a run of `n` tokens after `h`, the average score of
`T` states in a row differs from `ρ` by more than `D * (1 + c * √T) / T` with probability at most
`2 * exp (-2 * c ^ 2)`. -/
theorem eventMass_averageScore_lt (rows : IsRowStochastic K) (rowsP : IsRowStochastic P)
    (law : HasStepLaw K state P) (closed : ∀ z ∈ S, ∀ w, 0 < P z w → w ∈ S) {r φ : Z → ℝ}
    {ρ lo D : ℝ} (hD : 0 ≤ D) (poisson : ∀ z ∈ S, φ z = r z - ρ + ∑ w, P z w * φ w)
    (range : ∀ z, φ z ∈ Set.Icc lo (lo + D)) {n : ℕ} {h : List V} (start : state h ∈ S) {m T : ℕ}
    (low : h.length ≤ m) (high : m + T ≤ h.length + n + 1) (hT : 0 < T) {c : ℝ} (hc : 0 ≤ c) :
    eventMass (traceMass K h n)
        {y | D * (1 + c * √T) / T < |averageScore state r m T (h ++ List.ofFn y) - ρ|} ≤
      2 * Real.exp (-2 * c ^ 2) := by
  classical
  let _ : MeasurableSpace (Fin n → V) := ⊤
  let _ : MeasurableSingletonClass (Fin n → V) := ⟨fun _ => trivial⟩
  let ν := toMeasure (traceMass K h n) (isProbVec_traceMass rows h n)
  have point (y : Fin n → V) : ν.real {ω | ω = y} = traceMass K h n y :=
    toMeasure_real_singleton (isProbVec_traceMass rows h n) y
  have key := eventMass_condMean_averageScore_lt (ν := ν) (run := fun ω => ω)
    (replay := fun ω => ω) rows rowsP law closed hD poisson range (fun _ => trivial)
    (fun _ => trivial) point start low high hT hc
  simp only [point] at key
  refine le_trans ?_ key
  rw [eventMass_def, eventMass_def]
  refine Finset.sum_le_sum fun y _ => ?_
  rcases (traceMass_nonneg K rows.nonneg h n y).eq_or_lt with zero | pos
  · simp [← zero]
  · have : IsProbabilityMeasure (ProbabilityTheory.cond ν {ω | ω = y}) :=
      ProbabilityTheory.cond_isProbabilityMeasure fun none => pos.ne (by
        rw [← point y, measureReal_def, none, ENNReal.toReal_zero])
    have same : ∫ ω, averageScore state r m T (h ++ List.ofFn ω)
        ∂ProbabilityTheory.cond ν {ω | ω = y} = averageScore state r m T (h ++ List.ofFn y) := by
      have eq : (fun ω => averageScore state r m T (h ++ List.ofFn ω)) =ᵐ[
          ProbabilityTheory.cond ν {ω | ω = y}] fun _ =>
            averageScore state r m T (h ++ List.ofFn y) := by
        filter_upwards [ProbabilityTheory.ae_cond_mem (μ := ν) (s := {ω | ω = y}) trivial]
          with ω hω
        rw [show ω = y from hω]
      rw [integral_congr_ae eq, integral_const, probReal_univ, one_smul]
    simp only [Set.mem_ofPred_eq, same]
    exact le_rfl

end AnyReplay

/-- **Any run and any replay.** -/
theorem longAveragesAnyReplay : LongAveragesAnyReplay.{u, v, w} := by
  intro V Z _ _ _ K state P r S goal rows rowsP law common score
  obtain ⟨ρ, D, φ, average, greatest, hD, poisson, range⟩ :=
    exists_poisson_range rowsP common score
  refine ⟨ρ, D, average, greatest, ?_⟩
  intro Ω R _ _ ν _ run n replay h hrun hreplay calibrated start m T c low high hT hc
  exact eventMass_condMean_averageScore_lt rows rowsP law common.closed hD poisson range hrun
    hreplay calibrated start low high hT hc.le

end WhichStep.Replay
