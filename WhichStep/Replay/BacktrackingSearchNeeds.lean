module

public import WhichStep.Replay.BacktrackingSearch

/-! # How many reruns every search for the point of no return needs

This file proves `SearchNeeds` and `SearchNeedsWithoutLimit`.

*Two laws of the answers.* Let reruns from the prefix of `m` tokens succeed with probability `p m`
in one world and with probability `q m` in another one.

* If every single answer is at most `1 / s` times as likely in the first world as in the second one,
  then every name of a search with at most `n` reruns is at most `1 / s ^ n` times as likely
  (`pow_mul_nameProb_le`).
* If the logarithm of this ratio is at most `c m` for an answer from the prefix of `m` tokens, take
  `c m` as the price of a rerun. Then the mean price in the first world is at least
  `P (1 + log θ) - θ Q` for every `θ > 0`, where `P` and `Q` are the probabilities of a name in the
  two worlds (`one_add_log_mul_nameProb_le`). For `θ = P / Q` this is `P log (P / Q)`.

*The comparisons.* In the case `j` reruns from fewer than `j` tokens succeed with probability `v`,
and other reruns never do. Compare this case with a world in which every rerun succeeds with
probability `v / (1 + v)`. There every answer is at least `1 / (1 + v)` times as likely. But the `T`
names together have probability at most `1`. Then compare the cases `j` and `j + 1`. They differ
only in the reruns from the prefix of `j` tokens. In the case `j` these always fail. In the case
`j + 1` they fail with probability `1 - v`.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Real Set
open scoped ENNReal
open Basic.Sequence (QueryTree)

universe u

/-! ### Two laws of the answers -/

section Compare

variable {O : Type*} [DecidableEq O] {p q : ℕ → ℝ}

/-- **Two worlds, fixed limit.** Let every answer have probability at least `s` times as large for
the chances `q` as for the chances `p`. Then a search with at most `n` reruns gives every name with
probability at least `s ^ n` times as large for `q` as for `p`. -/
theorem pow_mul_nameProb_le (hp : ∀ m, p m ∈ Icc (0 : ℝ) 1) (hq : ∀ m, q m ∈ Icc (0 : ℝ) 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (yes : ∀ m, s * p m ≤ q m) (no : ∀ m, s * (1 - p m) ≤ 1 - q m) (x : O)
    (search : QueryTree ℕ Bool O) {n : ℕ} (limit : search.maxDepth ≤ n) :
    s ^ n * nameProb p x search ≤ nameProb q x search := by
  induction search generalizing n with
  | done y =>
    have := pow_le_one₀ (n := n) hs.1 hs.2
    simp only [nameProb]
    split_ifs <;> simp [this]
  | ask m next ih =>
    rw [maxDepth_ask] at limit
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have pow : 0 ≤ s ^ n := pow_nonneg hs.1 n
    have h₁ := ih true (n := n) (by omega)
    have h₀ := ih false (n := n) (by omega)
    have P₁ := mul_nonneg pow (nameProb_mem_Icc hp x (next true)).1
    have P₀ := mul_nonneg pow (nameProb_mem_Icc hp x (next false)).1
    simp only [nameProb]
    calc s ^ (n + 1) * (p m * nameProb p x (next true) + (1 - p m) * nameProb p x (next false))
        = s * p m * (s ^ n * nameProb p x (next true)) +
            s * (1 - p m) * (s ^ n * nameProb p x (next false)) := by ring
      _ ≤ q m * (s ^ n * nameProb p x (next true)) +
            (1 - q m) * (s ^ n * nameProb p x (next false)) :=
          add_le_add (mul_le_mul_of_nonneg_right (yes m) P₁) (mul_le_mul_of_nonneg_right (no m) P₀)
      _ ≤ q m * nameProb q x (next true) + (1 - q m) * nameProb q x (next false) :=
          add_le_add (mul_le_mul_of_nonneg_left h₁ (hq m).1)
            (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr (hq m).2))

/-- **Two worlds, mean price.** Let every answer to the question `m` be at most `exp (c m)` times as
likely for the chances `p` as for the chances `q`, and let `c m ≥ 0` be the price of the question.
If a search gives a name with probability `P` for `p` and with probability `Q` for `q`, then its
mean price for `p` is at least `P (1 + log θ) - θ Q`, for every `θ > 0`. -/
theorem one_add_log_mul_nameProb_le (hp : ∀ m, p m ∈ Icc (0 : ℝ) 1)
    (hq : ∀ m, q m ∈ Icc (0 : ℝ) 1) {c : ℕ → ℝ} (hc : ∀ m, 0 ≤ c m)
    (yes : ∀ m, p m ≤ exp (c m) * q m) (no : ∀ m, 1 - p m ≤ exp (c m) * (1 - q m)) (x : O)
    (search : QueryTree ℕ Bool O) {θ : ℝ} (hθ : 0 < θ) :
    (1 + log θ) * nameProb p x search ≤ meanSearchPrice p c search + θ * nameProb q x search := by
  induction search generalizing θ with
  | done y =>
    have := log_le_sub_one_of_pos hθ
    simp only [nameProb, meanSearchPrice]
    split_ifs <;> linarith
  | ask m next ih =>
    have pos : 0 < θ * exp (-c m) := mul_pos hθ (exp_pos _)
    have h₁ := ih true pos
    have h₀ := ih false pos
    rw [log_mul hθ.ne' (exp_pos _).ne', log_exp] at h₁ h₀
    have rest : 0 ≤ 1 - p m := sub_nonneg.mpr (hp m).2
    have undo : exp (-c m) * exp (c m) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    -- the weight of the two answers in the second world
    have w₁ : p m * (θ * exp (-c m) * nameProb q x (next true)) ≤
        θ * (q m * nameProb q x (next true)) := by
      have := mul_le_mul_of_nonneg_left (yes m) (exp_pos (-c m)).le
      rw [← mul_assoc, undo, one_mul] at this
      have := mul_le_mul_of_nonneg_right this
        (mul_nonneg hθ.le (nameProb_mem_Icc hq x (next true)).1)
      linarith
    have w₀ : (1 - p m) * (θ * exp (-c m) * nameProb q x (next false)) ≤
        θ * ((1 - q m) * nameProb q x (next false)) := by
      have := mul_le_mul_of_nonneg_left (no m) (exp_pos (-c m)).le
      rw [← mul_assoc, undo, one_mul] at this
      have := mul_le_mul_of_nonneg_right this
        (mul_nonneg hθ.le (nameProb_mem_Icc hq x (next false)).1)
      linarith
    have m₁ := mul_le_mul_of_nonneg_left h₁ (hp m).1
    have m₀ := mul_le_mul_of_nonneg_left h₀ rest
    have total := mul_le_mul_of_nonneg_left (nameProb_mem_Icc hp x (.ask m next)).2 (hc m)
    simp only [nameProb, meanSearchPrice] at total ⊢
    linarith

/-- A price `b` times as high for every rerun gives a mean price `b` times as high. -/
theorem meanSearchPrice_const_mul {O : Type*} (p c : ℕ → ℝ) (b : ℝ) (search : QueryTree ℕ Bool O) :
    meanSearchPrice p (fun m => b * c m) search = b * meanSearchPrice p c search := by
  induction search with
  | done y => simp [meanSearchPrice]
  | ask m next ih =>
    simp only [meanSearchPrice, ih]
    ring

/-- Higher prices give a higher mean price. -/
theorem meanSearchPrice_mono {O : Type*} (hp : ∀ m, p m ∈ Icc (0 : ℝ) 1) {c c' : ℕ → ℝ}
    (le : ∀ m, c m ≤ c' m) (search : QueryTree ℕ Bool O) :
    meanSearchPrice p c search ≤ meanSearchPrice p c' search := by
  induction search with
  | done y => exact le_rfl
  | ask m next ih =>
    exact add_le_add (le m) (add_le_add (mul_le_mul_of_nonneg_left (ih true) (hp m).1)
      (mul_le_mul_of_nonneg_left (ih false) (sub_nonneg.mpr (hp m).2)))

end Compare

/-! ### A fixed limit -/

section Limit

variable {v : ℝ}

theorem chanceUntil_mem_Icc (hv : v ∈ Icc (0 : ℝ) 1) (j m : ℕ) :
    chanceUntil v j m ∈ Icc (0 : ℝ) 1 := by
  rw [chanceUntil]
  split_ifs
  · exact hv
  · exact ⟨le_rfl, zero_le_one⟩

/-- The chance in the world with which all cases are compared. -/
private theorem middle_mem_Icc (hv : v ∈ Icc (0 : ℝ) 1) : v / (1 + v) ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg hv.1 (by linarith [hv.1]), (div_le_one (by linarith [hv.1])).mpr (by linarith)⟩

private theorem one_sub_middle (hv : v ∈ Icc (0 : ℝ) 1) : 1 - v / (1 + v) = 1 / (1 + v) := by
  have : 1 + v ≠ 0 := by linarith [hv.1]
  field_simp
  ring

/-- A search with at most `n` reruns gives the right names in all cases together with a total
probability of at most `(1 + v) ^ n`. -/
theorem sum_nameProb_chanceUntil_le (hv : v ∈ Icc (0 : ℝ) 1) (S : Finset ℕ)
    {search : QueryTree ℕ Bool ℕ} {n : ℕ} (limit : search.maxDepth ≤ n) :
    ∑ j ∈ S, nameProb (chanceUntil v j) j search ≤ (1 + v) ^ n := by
  have pos : 0 < 1 + v := by linarith [hv.1]
  have each (j : ℕ) : nameProb (chanceUntil v j) j search ≤
      (1 + v) ^ n * nameProb (fun _ => v / (1 + v)) j search := by
    have := pow_mul_nameProb_le (s := (1 + v)⁻¹) (chanceUntil_mem_Icc hv j)
      (fun _ => middle_mem_Icc hv)
      ⟨inv_nonneg.mpr pos.le, inv_le_one_of_one_le₀ (by linarith [hv.1])⟩ (fun m => ?_)
      (fun m => ?_) j search limit
    · rwa [inv_pow, inv_mul_le_iff₀ (pow_pos pos n)] at this
    · rw [inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ pos.le
      rw [chanceUntil]
      split_ifs
      · exact le_rfl
      · exact hv.1
    · rw [one_sub_middle hv, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (by linarith [(chanceUntil_mem_Icc hv j m).1]) pos.le
  calc ∑ j ∈ S, nameProb (chanceUntil v j) j search
      ≤ ∑ j ∈ S, (1 + v) ^ n * nameProb (fun _ => v / (1 + v)) j search :=
        Finset.sum_le_sum fun j _ => each j
    _ = (1 + v) ^ n * ∑ j ∈ S, nameProb (fun _ => v / (1 + v)) j search := by
        rw [Finset.mul_sum]
    _ ≤ (1 + v) ^ n * 1 := mul_le_mul_of_nonneg_left
        (sum_nameProb_le_one (fun _ => middle_mem_Icc hv) S search) (pow_nonneg pos.le n)
    _ = (1 + v) ^ n := mul_one _

/-- The cases `j` and `j + 1` differ only in the reruns from the prefix of `j` tokens. So a search
with at most `n` reruns gives every name in the case `j + 1` with probability at least
`(1 - v) ^ n` times as large as in the case `j`. -/
theorem pow_mul_nameProb_chanceUntil_le (hv : v ∈ Icc (0 : ℝ) 1) {search : QueryTree ℕ Bool ℕ}
    {n : ℕ} (limit : search.maxDepth ≤ n) (j x : ℕ) :
    (1 - v) ^ n * nameProb (chanceUntil v j) x search ≤
      nameProb (chanceUntil v (j + 1)) x search := by
  refine pow_mul_nameProb_le (chanceUntil_mem_Icc hv j) (chanceUntil_mem_Icc hv (j + 1))
    ⟨sub_nonneg.mpr hv.2, by linarith [hv.1]⟩ (fun m => ?_) (fun m => ?_) x search limit
  all_goals
    have := mul_nonneg hv.1 (sub_nonneg.mpr hv.2)
    simp only [chanceUntil]
    split_ifs <;> first | omega | nlinarith [hv.1, hv.2]

/-- **A fixed limit.** -/
theorem searchNeeds : SearchNeeds.{u} := by
  intro T n v δ hv hδ C _ κ _ search limit right
  have int (j : ℕ) (hj : j ∈ Finset.Icc 1 T) :
      Integrable (fun c => nameProb (chanceUntil v j) j (search c)) κ := by
    by_contra none
    have := right j hj
    rw [integral_undef none] at this
    linarith
  constructor
  · calc (1 - δ) * T = ∑ _j ∈ Finset.Icc 1 T, (1 - δ) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, mul_comm]
      _ ≤ ∑ j ∈ Finset.Icc 1 T, ∫ c, nameProb (chanceUntil v j) j (search c) ∂κ :=
          Finset.sum_le_sum right
      _ = ∫ c, ∑ j ∈ Finset.Icc 1 T, nameProb (chanceUntil v j) j (search c) ∂κ :=
          (integral_finsetSum _ int).symm
      _ ≤ ∫ _c, (1 + v) ^ n ∂κ := integral_mono (integrable_finsetSum _ int)
          (integrable_const _) fun c => sum_nameProb_chanceUntil_le hv _ (limit c)
      _ = (1 + v) ^ n := by simp
  · intro hT
    have one : 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have two : 2 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨one_le_two, hT⟩
    have both : (1 - v) ^ n * ∫ c, nameProb (chanceUntil v 1) 1 (search c) ∂κ +
        ∫ c, nameProb (chanceUntil v 2) 2 (search c) ∂κ ≤ 1 := by
      rw [← integral_const_mul, ← integral_add ((int 1 one).const_mul _) (int 2 two)]
      refine (integral_mono (((int 1 one).const_mul _).add (int 2 two)) (integrable_const 1)
        fun c => ?_).trans (by simp)
      have close := pow_mul_nameProb_chanceUntil_le hv (limit c) 1 1
      have sum := sum_nameProb_le_one (chanceUntil_mem_Icc hv 2) {1, 2} (search c)
      rw [Finset.sum_pair (by norm_num)] at sum
      exact (add_le_add_left close _).trans sum
    have := mul_le_mul_of_nonneg_left (right 1 one) (pow_nonneg (sub_nonneg.mpr hv.2) n)
    have := right 2 two
    linarith

end Limit

/-! ### Searches without a limit -/

section Open

variable {p q : ℕ → ℝ}

/-- One more rerun can only bring more names. -/
theorem nameProb_first_le_succ (hp : ∀ m, p m ∈ Icc (0 : ℝ) 1) (x : ℕ) (σ : OpenSearch) (n : ℕ)
    (h : List Bool) :
    nameProb p (some x) (σ.first n h) ≤ nameProb p (some x) (σ.first (n + 1) h) := by
  induction n generalizing h with
  | zero =>
    cases e : σ h with
    | inl m =>
      have zero : nameProb p (some x) (σ.first 0 h) = 0 := by simp [OpenSearch.first, e, nameProb]
      rw [zero]
      exact (nameProb_mem_Icc hp _ _).1
    | inr y => simp [OpenSearch.first, e]
  | succ n ih =>
    cases e : σ h with
    | inl m =>
      rw [OpenSearch.first, OpenSearch.first]
      simp only [e, nameProb]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih _) (hp m).1)
        (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr (hp m).2))
    | inr y => simp [OpenSearch.first, e]

/-- A search without a limit names at most one number. -/
theorem sum_openName_le_one (hp : ∀ m, p m ∈ Icc (0 : ℝ) 1) (S : Finset ℕ) (σ : OpenSearch) :
    ∑ x ∈ S, openName p x σ ≤ 1 := by
  simp only [openName]
  rw [ENNReal.finsetSum_iSup_of_monotone fun x => monotone_nat_of_le_succ fun n =>
    ENNReal.ofReal_le_ofReal (nameProb_first_le_succ hp x σ n [])]
  refine iSup_le fun n => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => (nameProb_mem_Icc hp _ _).1, ENNReal.ofReal_le_one]
  have := sum_nameProb_le_one hp (S.map Function.Embedding.some) (σ.first n [])
  rwa [Finset.sum_map] at this

/-- **Two worlds, mean price, without a limit.** -/
theorem openName_le (hp : ∀ m, p m ∈ Icc (0 : ℝ) 1) (hq : ∀ m, q m ∈ Icc (0 : ℝ) 1) {c : ℕ → ℝ}
    (hc : ∀ m, 0 ≤ c m) (yes : ∀ m, p m ≤ exp (c m) * q m)
    (no : ∀ m, 1 - p m ≤ exp (c m) * (1 - q m)) (x : ℕ) (σ : OpenSearch) {θ : ℝ} (hθ : 0 < θ) :
    ENNReal.ofReal (1 + log θ) * openName p x σ ≤
      openPrice p c σ + ENNReal.ofReal θ * openName q x σ := by
  rw [openName, ENNReal.mul_iSup]
  refine iSup_le fun n => ?_
  rw [← ENNReal.ofReal_mul' (nameProb_mem_Icc hp _ _).1]
  refine (ENNReal.ofReal_le_ofReal (one_add_log_mul_nameProb_le hp hq hc yes no (some x)
    (σ.first n []) hθ)).trans (ENNReal.ofReal_add_le.trans ?_)
  rw [ENNReal.ofReal_mul hθ.le]
  exact add_le_add (le_iSup (fun n => ENNReal.ofReal (meanSearchPrice p c (σ.first n []))) n)
    (mul_le_mul_right (le_iSup (fun n => ENNReal.ofReal (nameProb q (some x) (σ.first n []))) n) _)

theorem openPrice_const_mul (p c : ℕ → ℝ) {b : ℝ} (hb : 0 ≤ b) (σ : OpenSearch) :
    openPrice p (fun m => b * c m) σ = ENNReal.ofReal b * openPrice p c σ := by
  simp only [openPrice, meanSearchPrice_const_mul, ENNReal.ofReal_mul hb, ENNReal.mul_iSup]

theorem openPrice_mono (hp : ∀ m, p m ∈ Icc (0 : ℝ) 1) {c c' : ℕ → ℝ} (le : ∀ m, c m ≤ c' m)
    (σ : OpenSearch) : openPrice p c σ ≤ openPrice p c' σ :=
  iSup_mono fun _ => ENNReal.ofReal_le_ofReal (meanSearchPrice_mono hp le _)

/-- A number that a search computes step by step is a measurable function of the search. -/
private theorem measurable_first {value : QueryTree ℕ Bool (Option ℕ) → ℝ}
    {combine : ℕ → ℝ × ℝ → ℝ} (hc : ∀ m, Measurable (combine m))
    (step : ∀ m next, value (.ask m next) = combine m (value (next true), value (next false)))
    (n : ℕ) (h : List Bool) : Measurable fun σ : OpenSearch => value (σ.first n h) := by
  have : MeasurableSingletonClass (ℕ ⊕ ℕ) :=
    ⟨fun a => measurableSet_sum_iff.mpr ⟨MeasurableSet.of_discrete, MeasurableSet.of_discrete⟩⟩
  induction n generalizing h with
  | zero =>
    exact (measurable_of_countable fun a : ℕ ⊕ ℕ => value (.done a.getRight?)).comp
      (measurable_pi_apply h)
  | succ n ih =>
    let split : (ℕ ⊕ ℕ) × OpenSearch → ℝ := fun z =>
      Sum.elim (fun m => combine m (value (z.2.first n (h ++ [true])),
        value (z.2.first n (h ++ [false])))) (fun x => value (.done (some x))) z.1
    have measurable_split : Measurable split := measurable_from_prod_countable_right fun a => by
      cases a with
      | inl m => exact (hc m).comp ((ih _).prodMk (ih _))
      | inr x => exact measurable_const
    have eq : (fun σ : OpenSearch => value (σ.first (n + 1) h)) = fun σ => split (σ h, σ) := by
      funext σ
      cases e : σ h with
      | inl m => simp only [OpenSearch.first, e, step, split, Sum.elim_inl]
      | inr x => simp only [OpenSearch.first, e, split, Sum.elim_inr]
    rw [eq]
    exact measurable_split.comp ((measurable_pi_apply h).prodMk measurable_id)

theorem measurable_openName (p : ℕ → ℝ) (x : ℕ) : Measurable (openName p x) :=
  Measurable.iSup fun n => (measurable_first
    (combine := fun m z => p m * z.1 + (1 - p m) * z.2) (fun m => by fun_prop)
    (fun _ _ => rfl) n []).ennreal_ofReal

theorem measurable_openPrice (p c : ℕ → ℝ) : Measurable (openPrice p c) :=
  Measurable.iSup fun n => (measurable_first
    (combine := fun m z => c m + (p m * z.1 + (1 - p m) * z.2)) (fun m => by fun_prop)
    (fun _ _ => rfl) n []).ennreal_ofReal

/-- The last step of both bounds. -/
private theorem price_le {a b w : ℝ} {X : ℝ≥0∞} (hb : 0 < b) (hw : 0 ≤ w)
    (h : ENNReal.ofReal (1 + a) * ENNReal.ofReal w ≤ ENNReal.ofReal b * X + ENNReal.ofReal w) :
    ENNReal.ofReal (w * a / b) ≤ X := by
  rcases eq_or_ne X ∞ with rfl | finite
  · exact le_top
  lift X to NNReal using finite
  rw [← ENNReal.ofReal_mul' hw, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hb.le,
    ← ENNReal.ofReal_add (mul_nonneg hb.le X.coe_nonneg) hw,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hb.le X.coe_nonneg) hw)] at h
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hb).mpr ?_)
  linarith

/-- **The mean number of reruns.** -/
theorem searchNeedsWithoutLimit : SearchNeedsWithoutLimit.{u} := by
  intro T v δ hv hδ C _ κ _ search meas right
  have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1.le, hv.2.le⟩
  have hδ' : 0 < 1 - δ := sub_pos.mpr hδ.2
  have name (p : ℕ → ℝ) (x : ℕ) : Measurable fun c => openName p x (search c) :=
    (measurable_openName p x).comp meas
  have price (p c' : ℕ → ℝ) : Measurable fun c => openPrice p c' (search c) :=
    (measurable_openPrice p c').comp meas
  constructor
  · rcases Nat.eq_zero_or_pos T with rfl | T_pos
    · simp
    have w_pos : 0 < (1 - δ) * T := mul_pos hδ' (by exact_mod_cast T_pos)
    have b_pos : 0 < log (1 + v) := log_pos (by linarith [hv.1])
    have pos : 0 < 1 + v := by linarith [hv.1]
    rw [show (T : ℝ) * ((1 - δ) * log ((1 - δ) * T) / log (1 + v)) =
      (1 - δ) * T * log ((1 - δ) * T) / log (1 + v) by ring]
    refine price_le b_pos w_pos.le ?_
    -- one case against the world in between
    have each (j : ℕ) (σ : OpenSearch) :
        ENNReal.ofReal (1 + log ((1 - δ) * T)) * openName (chanceUntil v j) j σ ≤
          ENNReal.ofReal (log (1 + v)) * openPrice (chanceUntil v j) 1 σ +
            ENNReal.ofReal ((1 - δ) * T) * openName (fun _ => v / (1 + v)) j σ := by
      rw [← openPrice_const_mul _ _ b_pos.le]
      refine openName_le (chanceUntil_mem_Icc hv' j) (fun _ => middle_mem_Icc hv')
        (fun _ => by simpa using b_pos.le) (fun m => ?_) (fun m => ?_) j σ w_pos
      · rw [Pi.one_apply, mul_one, exp_log pos, mul_div_cancel₀ _ pos.ne', chanceUntil]
        split_ifs
        · exact le_rfl
        · exact hv.1.le
      · rw [Pi.one_apply, mul_one, exp_log pos, one_sub_middle hv', mul_one_div_cancel pos.ne']
        linarith [(chanceUntil_mem_Icc hv' j m).1]
    calc ENNReal.ofReal (1 + log ((1 - δ) * T)) * ENNReal.ofReal ((1 - δ) * T)
        ≤ ENNReal.ofReal (1 + log ((1 - δ) * T)) *
            ∑ j ∈ Finset.Icc 1 T, ∫⁻ c, openName (chanceUntil v j) j (search c) ∂κ := by
          refine mul_le_mul_right ?_ _
          calc ENNReal.ofReal ((1 - δ) * T) = ∑ _j ∈ Finset.Icc 1 T, ENNReal.ofReal (1 - δ) := by
                rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm,
                  ENNReal.ofReal_mul (Nat.cast_nonneg T), ENNReal.ofReal_natCast]
            _ ≤ _ := Finset.sum_le_sum right
      _ = ∫⁻ c, ∑ j ∈ Finset.Icc 1 T, ENNReal.ofReal (1 + log ((1 - δ) * T)) *
            openName (chanceUntil v j) j (search c) ∂κ := by
          rw [lintegral_finsetSum _ fun j _ => (name _ j).const_mul _, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => (lintegral_const_mul _ (name _ j)).symm
      _ ≤ ∫⁻ c, (ENNReal.ofReal (log (1 + v)) *
            ∑ j ∈ Finset.Icc 1 T, openPrice (chanceUntil v j) 1 (search c)) +
              ENNReal.ofReal ((1 - δ) * T) ∂κ := by
          refine lintegral_mono fun c => (Finset.sum_le_sum fun j _ => each j (search c)).trans ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          refine add_le_add_right ?_ _
          exact (mul_le_mul_right (sum_openName_le_one (fun _ => middle_mem_Icc hv') _ _) _).trans
            (mul_one _).le
      _ = ENNReal.ofReal (log (1 + v)) *
            ∑ j ∈ Finset.Icc 1 T, ∫⁻ c, openPrice (chanceUntil v j) 1 (search c) ∂κ +
              ENNReal.ofReal ((1 - δ) * T) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => price _ _),
            lintegral_finsetSum _ fun j _ => price _ _]
  · intro j hj
    obtain ⟨one, lt⟩ := Finset.mem_Ico.mp hj
    have q_pos : 0 < 1 - v := sub_pos.mpr hv.2
    have l_pos : 0 < log (1 / (1 - v)) := log_pos (one_lt_one_div q_pos (by linarith [hv.1]))
    refine price_le l_pos hδ'.le ?_
    -- the case `j` against the case `j + 1`
    have each (σ : OpenSearch) :
        ENNReal.ofReal (1 + log ((1 - δ) / δ)) * openName (chanceUntil v j) j σ ≤
          ENNReal.ofReal (log (1 / (1 - v))) *
              openPrice (chanceUntil v j) (Pi.single j 1) σ +
            ENNReal.ofReal ((1 - δ) / δ) * openName (chanceUntil v (j + 1)) j σ := by
      rw [← openPrice_const_mul _ _ l_pos.le]
      have ratio : exp (log (1 / (1 - v))) * (1 - v) = 1 := by
        rw [exp_log (one_div_pos.mpr q_pos), one_div_mul_cancel q_pos.ne']
      refine openName_le (chanceUntil_mem_Icc hv' j) (chanceUntil_mem_Icc hv' (j + 1)) (fun m => ?_)
        (fun m => ?_) (fun m => ?_) j σ (div_pos hδ' hδ.1)
      · rcases eq_or_ne m j with rfl | ne
        · simpa using l_pos.le
        · simp [ne]
      · rcases lt_trichotomy m j with lt' | rfl | gt
        · simp [chanceUntil, lt', lt'.ne, lt'.trans (Nat.lt_succ_self j)]
        · simp only [chanceUntil, lt_self_iff_false, ite_false]
          exact mul_nonneg (exp_pos _).le (chanceUntil_mem_Icc hv' (m + 1) m).1
        · simp [chanceUntil, gt.ne', not_lt.mpr gt.le, show ¬m < j + 1 by omega]
      · rcases lt_trichotomy m j with lt' | rfl | gt
        · simp [chanceUntil, lt', lt'.ne, lt'.trans (Nat.lt_succ_self j)]
        · simp only [chanceUntil, lt_self_iff_false, ite_false, Pi.single_eq_same, mul_one,
            Nat.lt_succ_self, ite_true, ratio, sub_zero, le_refl]
        · simp [chanceUntil, gt.ne', not_lt.mpr gt.le, show ¬m < j + 1 by omega]
    -- the wrong name in the case `j + 1`
    have wrong : ∫⁻ c, openName (chanceUntil v (j + 1)) j (search c) ∂κ ≤ ENNReal.ofReal δ := by
      have sum : ∫⁻ c, openName (chanceUntil v (j + 1)) j (search c) ∂κ +
          ∫⁻ c, openName (chanceUntil v (j + 1)) (j + 1) (search c) ∂κ ≤ 1 := by
        rw [← lintegral_add_left (name _ j)]
        calc ∫⁻ c, openName (chanceUntil v (j + 1)) j (search c) +
              openName (chanceUntil v (j + 1)) (j + 1) (search c) ∂κ ≤ ∫⁻ _c, 1 ∂κ := by
              refine lintegral_mono fun c => ?_
              have := sum_openName_le_one (chanceUntil_mem_Icc hv' (j + 1)) {j, j + 1} (search c)
              rwa [Finset.sum_pair (Nat.lt_succ_self j).ne] at this
          _ = 1 := by simp
      have good := right (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have := (add_le_add_right good _).trans sum
      rw [show (1 : ℝ≥0∞) = ENNReal.ofReal δ + ENNReal.ofReal (1 - δ) by
        rw [← ENNReal.ofReal_add hδ.1.le hδ'.le, add_sub_cancel, ENNReal.ofReal_one]] at this
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp this
    calc ENNReal.ofReal (1 + log ((1 - δ) / δ)) * ENNReal.ofReal (1 - δ)
        ≤ ENNReal.ofReal (1 + log ((1 - δ) / δ)) *
            ∫⁻ c, openName (chanceUntil v j) j (search c) ∂κ :=
          mul_le_mul_right (right j (Finset.mem_Icc.mpr ⟨one, lt.le⟩)) _
      _ = ∫⁻ c, ENNReal.ofReal (1 + log ((1 - δ) / δ)) *
            openName (chanceUntil v j) j (search c) ∂κ := (lintegral_const_mul _ (name _ j)).symm
      _ ≤ ∫⁻ c, ENNReal.ofReal (log (1 / (1 - v))) *
              openPrice (chanceUntil v j) (Pi.single j 1) (search c) +
            ENNReal.ofReal ((1 - δ) / δ) * openName (chanceUntil v (j + 1)) j (search c) ∂κ :=
          lintegral_mono fun c => each (search c)
      _ = ENNReal.ofReal (log (1 / (1 - v))) *
              ∫⁻ c, openPrice (chanceUntil v j) (Pi.single j 1) (search c) ∂κ +
            ENNReal.ofReal ((1 - δ) / δ) *
              ∫⁻ c, openName (chanceUntil v (j + 1)) j (search c) ∂κ := by
          rw [lintegral_add_left ((price _ _).const_mul _), lintegral_const_mul _ (price _ _),
            lintegral_const_mul _ (name _ j)]
      _ ≤ ENNReal.ofReal (log (1 / (1 - v))) *
              ∫⁻ c, openPrice (chanceUntil v j) (Pi.single j 1) (search c) ∂κ +
            ENNReal.ofReal (1 - δ) := by
          refine add_le_add_right ((mul_le_mul_right wrong _).trans (le_of_eq ?_)) _
          rw [← ENNReal.ofReal_mul (div_pos hδ' hδ.1).le, div_mul_cancel₀ _ hδ.1.ne']

end Open

end WhichStep.Replay
