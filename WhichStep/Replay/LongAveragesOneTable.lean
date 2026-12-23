module

public import WhichStep.Replay.LongAverages

/-! # Averages over long runs: all samplers with one table at once

A sampler that uses one table at every step answers with `F (state h)`. For the blame only finitely
many numbers of it matter (`TableSampler.table`): the chance that the answers in two states are two
given tokens. Two samplers whose numbers differ by at most `1 / T ^ 2` have almost the same blame
(`TableSampler.abs_blame_sub_le`). So it is enough to look at one sampler from every cell of side
`1 / T ^ 2`. The number of cells is a power of `T`, and for each of them the bound for a single
sampler holds with a probability that makes up for this number.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open Basic.Probability (IsProbVec IsRowStochastic eventMass eventMass_def eventMass_empty
  eventMass_iUnion_le eventMass_union_le isProbVec_pushMass pushMass_apply_pos_iff)
open Basic.Sampling (IsCalibrated MeasurableFibres sharedNoiseTable)
open Basic.Sequence (TokenKernel before traceMass traceMass_nonneg traceMass_prod)
open Basic.Processes (exists_poisson_range)

universe u v

/-! ### Close rows give close values -/

section Close

variable {V : Type u} [Fintype V] {c c' : TokenKernel V} {g : List V → ℝ} {good : List V → Prop}
  {N L : ℕ} {δ : ℝ}

/-- The expected outcome lies between `0` and `1` if this holds for all outcomes that can occur. -/
private theorem value_mem_unit (rows : ∀ h : List V, h.length < N → IsProbVec (c h))
    (step : ∀ h b, good h → h.length < N → 0 < c h b → good (h ++ [b]))
    (unit : ∀ h, good h → g h ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) {h : List V} (hh : good h)
    (len : h.length + n ≤ N) : value c g n h ∈ Set.Icc (0 : ℝ) 1 := by
  induction n generalizing h with
  | zero =>
    rw [value_at_end]
    exact unit h hh
  | succ n ih =>
    have row := rows h (by omega)
    have next (b : V) (pos : 0 < c h b) := ih (step h b hh (by omega) pos) (by simp; omega)
    rw [value_one_step]
    constructor
    · refine Finset.sum_nonneg fun b _ => ?_
      rcases (row.nonneg b).eq_or_lt with none | pos
      · rw [← none, zero_mul]
      · exact mul_nonneg pos.le (next b pos).1
    · rw [← row.sum_eq_one]
      refine Finset.sum_le_sum fun b _ => ?_
      rcases (row.nonneg b).eq_or_lt with none | pos
      · rw [← none, zero_mul]
      · exact mul_le_of_le_one_right pos.le (next b pos).2

/-- If the tokens after the first `L` do not change the outcome, then it is known after `L`
tokens. -/
private theorem value_of_long (rows : ∀ h : List V, h.length < N → IsProbVec (c h))
    (cut : ∀ h b, L ≤ h.length → g (h ++ [b]) = g h) (n : ℕ) {h : List V} (long : L ≤ h.length)
    (len : h.length + n ≤ N) : value c g n h = g h := by
  induction n generalizing h with
  | zero => exact value_at_end c g h
  | succ n ih =>
    have next (b : V) : value c g n (h ++ [b]) = g h := by
      rw [ih (by simp; omega) (by simp; omega), cut h b long]
    rw [value_one_step]
    simp only [next]
    rw [← Finset.sum_mul, (rows h (by omega)).sum_eq_one, one_mul]

/-- **Close rows give close values.** Two agents have rows that differ by at most `δ` in every
entry. All outcomes that can occur lie between `0` and `1`, and the tokens after the first `L` do
not change the outcome. Then the expected outcomes after `h` differ by at most `δ` times the number
of tokens times the number of steps from `h` to `L`. -/
theorem abs_value_sub_le_of_close (rows : ∀ h : List V, h.length < N → IsProbVec (c h))
    (rows' : ∀ h : List V, h.length < N → IsProbVec (c' h))
    (step : ∀ h b, good h → h.length < N → 0 < c h b → good (h ++ [b]))
    (step' : ∀ h b, good h → h.length < N → 0 < c' h b → good (h ++ [b]))
    (unit : ∀ h, good h → g h ∈ Set.Icc (0 : ℝ) 1)
    (cut : ∀ h b, L ≤ h.length → g (h ++ [b]) = g h) (hδ : 0 ≤ δ)
    (close : ∀ h b, h.length < N → |c h b - c' h b| ≤ δ) (n : ℕ) {h : List V} (hh : good h)
    (len : h.length + n ≤ N) :
    |value c g n h - value c' g n h| ≤ (L - h.length : ℕ) * (Fintype.card V * δ) := by
  have size : 0 ≤ Fintype.card V * δ := by positivity
  induction n generalizing h with
  | zero =>
    rw [value_at_end, value_at_end, sub_self, abs_zero]
    positivity
  | succ n ih =>
    by_cases long : L ≤ h.length
    · rw [value_of_long rows cut _ long len, value_of_long rows' cut _ long len, sub_self, abs_zero]
      positivity
    have row := rows h (by omega)
    have row' := rows' h (by omega)
    have next (b : V) : (h ++ [b]).length + n ≤ N := by simp; omega
    have split : ∑ b, c h b * value c g n (h ++ [b]) - ∑ b, c' h b * value c' g n (h ++ [b]) =
        ∑ b, (c h b - c' h b) * value c g n (h ++ [b]) +
          ∑ b, c' h b * (value c g n (h ++ [b]) - value c' g n (h ++ [b])) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    have first : |∑ b, (c h b - c' h b) * value c g n (h ++ [b])| ≤ Fintype.card V * δ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      refine Finset.sum_le_sum fun b _ => ?_
      have inside (hb : good (h ++ [b])) : |(c h b - c' h b) * value c g n (h ++ [b])| ≤ δ := by
        have unit' := value_mem_unit rows step unit n hb (next b)
        rw [abs_mul, abs_of_nonneg unit'.1]
        exact (mul_le_of_le_one_right (abs_nonneg _) unit'.2).trans (close h b (by omega))
      rcases (row.nonneg b).eq_or_lt with none | pos
      · rcases (row'.nonneg b).eq_or_lt with none' | pos'
        · rw [← none, ← none', sub_self, zero_mul, abs_zero]
          exact hδ
        · exact inside (step' h b hh (by omega) pos')
      · exact inside (step h b hh (by omega) pos)
    have second : |∑ b, c' h b * (value c g n (h ++ [b]) - value c' g n (h ++ [b]))| ≤
        (L - (h.length + 1) : ℕ) * (Fintype.card V * δ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← one_mul ((L - (h.length + 1) : ℕ) * (Fintype.card V * δ)), ← row'.sum_eq_one,
        Finset.sum_mul]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [abs_mul, abs_of_nonneg (row'.nonneg b)]
      rcases (row'.nonneg b).eq_or_lt with none | pos
      · rw [← none, zero_mul, zero_mul]
      · have := ih (step' h b hh (by omega) pos) (next b)
        rw [List.length_append, List.length_singleton] at this
        exact mul_le_mul_of_nonneg_left this pos.le
    rw [value_one_step, value_one_step, split]
    refine (abs_add_le _ _).trans ((add_le_add first second).trans_eq ?_)
    rw [show L - h.length = L - (h.length + 1) + 1 by omega]
    push_cast
    ring

end Close

/-! ### The numbers of a sampler with one table -/

section Tables

variable {V Z : Type u} {law : Z → V → ℝ}

/-- A sampler that uses one table at every step, for an agent whose token in the state `z` has the
law `law z`. -/
structure TableSampler (law : Z → V → ℝ) where
  /-- The values of the noise. -/
  U : Type v
  /-- The events of the noise. -/
  [events : MeasurableSpace U]
  /-- The law of the noise. -/
  μ : Measure U
  [prob : IsProbabilityMeasure μ]
  /-- The table: the answer in every state for every noise. -/
  F : Z → U → V
  fibres : ∀ z, MeasurableFibres (F z)
  calibrated : ∀ z, IsCalibrated μ (F z) (law z)

namespace TableSampler

attribute [instance] events prob

/-- The numbers that matter for the blame: the chance that the answer in one state is one token and
that the answer in another state is another token. -/
noncomputable def table (A : TableSampler.{u, v} law) (p : (Z × V) × Z × V) : ℝ :=
  sharedNoiseTable A.μ (A.F p.1.1) (A.F p.2.1) p.1.2 p.2.2

theorem table_nonneg (A : TableSampler.{u, v} law) (p : (Z × V) × Z × V) : 0 ≤ A.table p :=
  measureReal_nonneg

theorem table_le_one (A : TableSampler.{u, v} law) (p : (Z × V) × Z × V) : A.table p ≤ 1 :=
  measureReal_le_one

/-- The cell of side `1 / M` in which the numbers of a sampler lie. -/
noncomputable def cell (M : ℕ) (A : TableSampler.{u, v} law) (p : (Z × V) × Z × V) : Fin (M + 1) :=
  ⟨⌊M * A.table p⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le
    (mul_le_of_le_one_right (Nat.cast_nonneg M) (A.table_le_one p)))⟩

/-- The numbers of two samplers in the same cell differ by at most `1 / M`. -/
theorem abs_table_sub_le {M : ℕ} (hM : 0 < M) {A B : TableSampler.{u, v} law}
    (same : A.cell M = B.cell M) (p : (Z × V) × Z × V) : |A.table p - B.table p| ≤ 1 / M := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have floors : ⌊M * A.table p⌋₊ = ⌊M * B.table p⌋₊ := congrArg Fin.val (congrFun same p)
  have lowA := Nat.floor_le (mul_nonneg hM'.le (A.table_nonneg p))
  have lowB := Nat.floor_le (mul_nonneg hM'.le (B.table_nonneg p))
  have highA := Nat.lt_floor_add_one ((M : ℝ) * A.table p)
  have highB := Nat.lt_floor_add_one ((M : ℝ) * B.table p)
  rw [floors] at lowA highA
  rw [abs_le, ← neg_div, div_le_iff₀ hM', le_div_iff₀ hM']
  constructor <;> linarith

/-- The answers after all histories. -/
def answer (A : TableSampler.{u, v} law) (state : List V → Z) (h : List V) : A.U → V :=
  A.F (state h)

theorem isSampler (A : TableSampler.{u, v} law) (state : List V → Z) (N : ℕ) :
    IsSampler (fun h => law (state h)) N A.μ (A.answer state) :=
  ⟨fun _ => A.fibres _, fun _ _ => A.calibrated _⟩

/-- The numbers of a sampler and the run give the laws of the later answers. -/
theorem posteriorKernel_eq (A : TableSampler.{u, v} law) (state : List V → Z) {N : ℕ}
    (s : Fin N → V) {h : List V} (hh : h.length < N) (b : V) :
    posteriorKernel A.μ (A.answer state) s (A.answer state) h b =
      A.table ((state (before [] s ⟨h.length, hh⟩), s ⟨h.length, hh⟩), state h, b) /
        law (state (before [] s ⟨h.length, hh⟩)) (s ⟨h.length, hh⟩) :=
  posteriorKernel_eq_div (A.isSampler state N) s _ hh b

variable [Fintype V] [DecidableEq Z] {next : Z → V → Z} {state : List V → Z} {r : Z → ℝ}
  {S : Set Z} {N : ℕ}

/-- **Samplers in the same cell have almost the same blame.** Every positive probability of a token
is at least `κ`. If the numbers of two samplers lie in the same cell of side `1 / M`, then their
blames differ by at most the number of tokens over `κ * M`, for every step from the change to the
last state whose score counts. -/
theorem abs_blame_sub_le (rows : IsRowStochastic law)
    (update : ∀ h b, state (h ++ [b]) = next (state h) b)
    (closed : ∀ z ∈ S, ∀ w, 0 < stepLaw law next z w → w ∈ S)
    (score : ∀ z ∈ S, r z ∈ Set.Icc (0 : ℝ) 1) {κ : ℝ} (hκ : 0 < κ)
    (least : ∀ z b, 0 < law z b → κ ≤ law z b) {M : ℕ} (hM : 0 < M) {A B : TableSampler.{u, v} law}
    (same : A.cell M = B.cell M) {s : Fin N → V}
    (pos : ∀ i, 0 < law (state (before [] s i)) (s i)) (t : Fin N) {a : V}
    (start : state (before [] s t ++ [a]) ∈ S) {m T : ℕ} (low : t < m) (hT : 0 < T) :
    |blame A.μ (A.answer state) (averageScore state r m T) s t a -
        blame B.μ (B.answer state) (averageScore state r m T) s t a| ≤
      (m + T - 1 - (t + 1) : ℕ) * (Fintype.card V * (1 / (κ * M))) := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have envelope (A : TableSampler.{u, v} law) {h : List V} (hh : h.length < N) :=
    posteriorKernel_mem_rowEnvelope (fun h => rows (state h)) (A.isSampler state N) pos hh
  have stays (A : TableSampler.{u, v} law) (h : List V) (b : V)
      (good : ∀ i : ℕ, t < i → state (h.take i) ∈ S) (hh : h.length < N)
      (hb : 0 < posteriorKernel A.μ (A.answer state) s (A.answer state) h b) :
      ∀ i : ℕ, t < i → state ((h ++ [b]).take i) ∈ S := by
    intro i hi
    by_cases short : i ≤ h.length
    · rw [List.take_append_of_le_length short]
      exact good i hi
    · have here := good i hi
      rw [List.take_of_length_le (by omega)] at here
      rw [List.take_of_length_le (by simp; omega), update]
      have positive : 0 < law (state h) b := by
        refine ((rows (state h)).nonneg b).lt_of_ne fun zero => ?_
        have := ((envelope A hh).1 b).2
        rw [← zero, zero_div] at this
        exact this.not_gt hb
      exact closed _ here _ ((pushMass_apply_pos_iff (rows (state h)).nonneg _ _).mpr
        ⟨b, positive, rfl⟩)
  rw [blame_eq_value (A.isSampler state N) pos, blame_eq_value (B.isSampler state N) pos]
  have len : (before [] s t ++ [a]).length = t + 1 := by
    rw [List.length_append, length_before_nil, List.length_singleton]
  rw [← len]
  refine abs_value_sub_le_of_close (N := N)
    (good := fun h => ∀ i : ℕ, t < i → state (h.take i) ∈ S)
    (fun h hh => ⟨fun b => ((envelope A hh).1 b).1, (envelope A hh).2⟩)
    (fun h hh => ⟨fun b => ((envelope B hh).1 b).1, (envelope B hh).2⟩) (stays A) (stays B)
    (fun h good => ?_) (fun h b long => ?_) (by positivity) (fun h b hh => ?_) _ (fun i hi => ?_)
    (by have := t.isLt; omega)
  · have each (i : ℕ) := score _ (good (m + i) (by omega))
    refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (each i).1) hT'.le, ?_⟩
    rw [averageScore, div_le_one hT']
    refine (Finset.sum_le_sum fun i _ => (each i).2).trans_eq ?_
    simp
  · rw [averageScore, averageScore]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [List.take_append_of_le_length (by have := Finset.mem_range.mp hi; omega)]
  · have positive := pos ⟨h.length, hh⟩
    rw [A.posteriorKernel_eq state s hh, B.posteriorKernel_eq state s hh, ← sub_div, abs_div,
      abs_of_pos positive, mul_comm κ, ← div_div]
    exact div_le_div₀ (by positivity) (abs_table_sub_le hM same _) hκ (least _ _ positive)
  · rwa [List.take_of_length_le (by omega)]

end TableSampler

end Tables

/-! ### All cells together -/

/-- The numbers of the proof: a union bound over all cells. -/
private theorem cells_le {T q : ℕ} (hT : 2 ≤ T) :
    ((T ^ 2 + 1 : ℕ) : ℝ) ^ q *
      (2 * Real.exp (-2 * √((3 * q + 2) / 2 * Real.log T) ^ 2)) ≤ 1 / T := by
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have pos : (0 : ℝ) < T := by linarith
  have log : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have power : Real.exp (-2 * √((3 * q + 2) / 2 * Real.log T) ^ 2) = ((T : ℝ) ^ (3 * q + 2))⁻¹ := by
    rw [Real.sq_sqrt (by positivity), show -2 * ((3 * q + 2) / 2 * Real.log T) =
      -(((3 * q + 2 : ℕ) : ℝ) * Real.log T) by push_cast; ring, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log pos]
  have base : ((T ^ 2 + 1 : ℕ) : ℝ) ≤ (T : ℝ) ^ 3 := by
    push_cast
    nlinarith [sq_nonneg ((T : ℝ) - 1)]
  rw [power, ← div_eq_mul_inv, mul_div_assoc', div_le_div_iff₀ (by positivity) pos, one_mul]
  calc ((T ^ 2 + 1 : ℕ) : ℝ) ^ q * 2 * T ≤ ((T : ℝ) ^ 3) ^ q * T * T := by gcongr
    _ = (T : ℝ) ^ (3 * q + 2) := by ring

/-- For `T ≥ 2` the number `1 / T` is at most `√(log T / T)`. -/
private theorem inv_le_rate {T : ℕ} (hT : 2 ≤ T) : 1 / (T : ℝ) ≤ √(Real.log T / T) := by
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have pos : (0 : ℝ) < T := by linarith
  refine Real.le_sqrt_of_sq_le ?_
  have log := Real.one_sub_inv_le_log_of_pos pos
  have half : (T : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ two_pos hT'
  rw [div_pow, one_pow, sq, ← div_div]
  refine div_le_div_of_nonneg_right ?_ pos.le
  rw [one_div]
  linarith

/-- **All samplers with one table at once.** -/
theorem longAveragesOneTable : LongAveragesOneTable.{u, v} := by
  classical
  intro V Z _ _ _ law next S goal rows common
  have rowsP : IsRowStochastic (stepLaw law next) := fun z => isProbVec_pushMass _ (rows z)
  obtain ⟨-, D, -, -, greatest, hD, -, -⟩ :=
    exists_poisson_range rowsP common (r := fun _ => 0) fun _ _ => ⟨le_rfl, zero_le_one⟩
  obtain ⟨κ, hκ, least⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ z b, 0 < law z b → κ ≤ law z b := by
    rcases Set.eq_empty_or_nonempty {p : Z × V | 0 < law p.1 p.2} with none | some
    · exact ⟨1, one_pos, fun z b hb => absurd (show (z, b) ∈ {p : Z × V | 0 < law p.1 p.2} from hb)
        (by rw [none]; exact Set.notMem_empty _)⟩
    · obtain ⟨p, hp, small⟩ := Set.exists_min_image _ (fun p : Z × V => law p.1 p.2)
        (Set.toFinite _) some
      exact ⟨_, hp, fun z b hb => small (z, b) hb⟩
  let q : ℕ := Fintype.card ((Z × V) × Z × V)
  refine ⟨D + D * √((3 * q + 2) / 2) + 2 * Fintype.card V / κ, fun r score => ?_⟩
  obtain ⟨ρ, D', φ, average, greatest', -, poisson, range⟩ :=
    exists_poisson_range rowsP common score
  obtain rfl : D = D' := greatest.unique greatest'
  refine ⟨ρ, average, ?_⟩
  intro state update N t a m T low near high two start
  have hT : 0 < T := by omega
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  let K : TokenKernel V := fun h => law (state h)
  have rowsK : IsRowStochastic K := fun h => rows (state h)
  have nonneg := traceMass_nonneg K rowsK.nonneg [] N
  have hM : 0 < T ^ 2 := by positivity
  let x : ℝ := √((3 * q + 2) / 2 * Real.log T)
  let far (A : TableSampler.{u, v} law) : Set (Fin N → V) := {s | D * (1 + x * √T) / T <
    |blame A.μ (A.answer state) (averageScore state r m T) s t a - ρ|}
  have single (A : TableSampler.{u, v} law) :
      eventMass (traceMass K [] N) (far A) ≤ 2 * Real.exp (-2 * x ^ 2) :=
    (A.isSampler state N).eventMass_blame_lt rowsK rowsP (hasStepLaw_of_next update) common.closed
      hD poisson range t start low high hT (Real.sqrt_nonneg _)
  let chosen (cell : (Z × V) × Z × V → Fin (T ^ 2 + 1)) : Set (Fin N → V) :=
    if some : ∃ A : TableSampler.{u, v} law, A.cell (T ^ 2) = cell then far some.choose else ∅
  refine ⟨{s | traceMass K [] N s = 0} ∪ ⋃ cell, chosen cell, ?_, ?_⟩
  · have zero : eventMass (traceMass K [] N) {s | traceMass K [] N s = 0} = 0 := by
      rw [eventMass_def]
      refine Finset.sum_eq_zero fun s _ => ?_
      split_ifs with none
      · exact none
      · rfl
    refine (eventMass_union_le nonneg _ _).trans ?_
    rw [zero, zero_add]
    refine (eventMass_iUnion_le nonneg _).trans ?_
    calc ∑ cell, eventMass (traceMass K [] N) (chosen cell)
        ≤ ∑ _cell : (Z × V) × Z × V → Fin (T ^ 2 + 1), 2 * Real.exp (-2 * x ^ 2) := by
          refine Finset.sum_le_sum fun cell _ => ?_
          simp only [chosen]
          split_ifs with some
          · exact single _
          · rw [eventMass_empty]
            positivity
      _ = ((T ^ 2 + 1 : ℕ) : ℝ) ^ q * (2 * Real.exp (-2 * x ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow]
      _ ≤ 1 / T := cells_le two
  · intro s outside U _ μ _ F fibres calibrated
    let A : TableSampler.{u, v} law := ⟨U, μ, F, fibres, calibrated⟩
    have some : ∃ B : TableSampler.{u, v} law, B.cell (T ^ 2) = A.cell (T ^ 2) := ⟨A, rfl⟩
    have possible : traceMass K [] N s ≠ 0 := fun none => outside (Or.inl none)
    have pos (i : Fin N) : 0 < law (state (before [] s i)) (s i) := by
      refine (rowsK.nonneg _ _).lt_of_ne fun none => possible ?_
      rw [traceMass_prod]
      exact Finset.prod_eq_zero (i := i) (Finset.mem_univ i) none.symm
    have net : |blame some.choose.μ (some.choose.answer state) (averageScore state r m T) s t a -
        ρ| ≤ D * (1 + x * √T) / T := by
      by_contra! big
      refine outside (Or.inr (Set.mem_iUnion.mpr ⟨A.cell (T ^ 2), ?_⟩))
      simp only [chosen]
      rw [dite_eq_left some]
      exact big
    have close := TableSampler.abs_blame_sub_le rows update common.closed score hκ least hM
      some.choose_spec.symm pos t (start s ((nonneg s).lt_of_ne possible.symm)) low hT
    have steps : ((m + T - 1 - (t + 1) : ℕ) : ℝ) ≤ 2 * T := by
      exact_mod_cast (by omega : m + T - 1 - (t + 1) ≤ 2 * T)
    have rate := inv_le_rate two
    have one : ((m + T - 1 - (t + 1) : ℕ) : ℝ) *
        (Fintype.card V * (1 / (κ * ((T ^ 2 : ℕ) : ℝ)))) ≤
          2 * Fintype.card V / κ * √(Real.log T / T) := by
      calc _ ≤ 2 * (T : ℝ) * (Fintype.card V * (1 / (κ * ((T ^ 2 : ℕ) : ℝ)))) :=
            mul_le_mul_of_nonneg_right steps (by positivity)
        _ = 2 * Fintype.card V / κ * (1 / T) := by
            push_cast
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left rate (by positivity)
    have other : D * (1 + x * √T) / T ≤
        (D + D * √((3 * q + 2) / 2)) * √(Real.log T / T) := by
      have root : 0 < √(T : ℝ) := Real.sqrt_pos.mpr hT'
      have shape : x * √T / T = √((3 * q + 2) / 2) * √(Real.log T / T) := by
        simp only [x]
        rw [Real.sqrt_mul (by positivity), Real.sqrt_div' _ hT'.le, mul_div_assoc,
          Real.sqrt_div_self', mul_assoc, mul_one_div]
      calc D * (1 + x * √T) / T = D * (1 / T) + D * (x * √T / T) := by ring
        _ ≤ D * √(Real.log T / T) + D * (√((3 * q + 2) / 2) * √(Real.log T / T)) := by
            rw [shape]
            exact add_le_add_left (mul_le_mul_of_nonneg_left rate hD) _
        _ = _ := by ring
    calc |blame μ (fun h => F (state h)) (averageScore state r m T) s t a - ρ|
        ≤ |blame A.μ (A.answer state) (averageScore state r m T) s t a -
            blame some.choose.μ (some.choose.answer state) (averageScore state r m T) s t a| +
          |blame some.choose.μ (some.choose.answer state) (averageScore state r m T) s t a - ρ| :=
          abs_sub_le _ _ _
      _ ≤ _ := by linarith

end WhichStep.Replay
