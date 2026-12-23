module

public import WhichStep.Replay.BacktrackingSearch

/-! # A search whose reruns use fresh noises

The bounds for searches speak of chances `p m` that a rerun from the prefix of `m` tokens succeeds,
whatever happened before. This file connects them with independent noises. A rerun from the prefix
of `m` tokens on the noise `z` succeeds if `wins m z` holds, and every rerun uses a fresh noise. Let
`p m` be the probability of the noises on which it succeeds.

* A search of at most `n` reruns gives every name with probability `nameProb`
  (`measureReal_searchOn`), and its mean number of reruns is `meanSearchPrice` with the price `1`
  for each (`lintegral_rerunsOn`).
* A search without a limit reads an endless supply of noises. It stops with a given name with
  probability `openName` (`measure_name_eq_openName`), and its mean number of reruns is `openPrice`
  with the price `1` for each (`lintegral_reruns_eq_openPrice`).
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open scoped ENNReal
open Basic.Sequence (QueryTree measurePreserving_infinitePi_prefix tapeLaw tapeLaw_succ)

/-! ### A fixed limit -/

section Fresh

variable {Ω O : Type*} [MeasurableSpace Ω] [DecidableEq O]

omit [DecidableEq O] in
/-- The event that a search names `x` on given noises is measurable. -/
theorem measurableSet_searchOn {wins : ℕ → Ω → Bool} (hw : ∀ m, Measurable (wins m))
    (search : QueryTree ℕ Bool O) (x : O) (n : ℕ) :
    MeasurableSet {ω : Fin n → Ω | searchOn wins search (List.ofFn ω) = some x} := by
  induction search generalizing n with
  | done y =>
    simp only [searchOn]
    exact MeasurableSet.const _
  | ask m next ih =>
    cases n with
    | zero =>
      simp only [List.ofFn_zero, searchOn]
      exact MeasurableSet.const _
    | succ n =>
      have split : {ω : Fin (n + 1) → Ω | searchOn wins (.ask m next) (List.ofFn ω) = some x} =
          ⋃ b : Bool, {ω | wins m (ω 0) = b} ∩
            (fun (ω : Fin (n + 1) → Ω) (i : Fin n) => ω i.succ) ⁻¹'
              {w | searchOn wins (next b) (List.ofFn w) = some x} := by
        ext ω
        simp only [List.ofFn_succ, searchOn, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage]
        refine ⟨fun h => ⟨_, rfl, h⟩, fun ⟨b, eq, h⟩ => ?_⟩
        subst eq
        exact h
      rw [split]
      refine MeasurableSet.iUnion fun b => ?_
      have first : MeasurableSet {ω : Fin (n + 1) → Ω | wins m (ω 0) = b} :=
        measurableSet_eq_fun ((hw m).comp (measurable_pi_apply 0)) measurable_const
      exact first.inter ((measurable_pi_iff.mpr fun i => measurable_pi_apply i.succ) (ih b n))

/-- **Fresh noises give independent answers.** Let every rerun of a search use a fresh noise. If
there are enough noises, then the search names `x` with the probability `nameProb`, where the chance
of a success is the probability of the noises on which the rerun succeeds. -/
theorem measureReal_searchOn {ν : Measure Ω} [IsProbabilityMeasure ν] {wins : ℕ → Ω → Bool}
    (hw : ∀ m, Measurable (wins m)) (search : QueryTree ℕ Bool O) {n : ℕ}
    (limit : search.maxDepth ≤ n) (x : O) :
    (Measure.pi fun _ : Fin n => ν).real {ω | searchOn wins search (List.ofFn ω) = some x} =
      nameProb (fun m => ν.real {z | wins m z = true}) x search := by
  induction search generalizing n with
  | done y =>
    by_cases eq : y = x <;> simp [searchOn, nameProb, eq]
  | ask m next ih =>
    rw [maxDepth_ask] at limit
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    -- the first answer and the rest of the noises
    let A (b : Bool) : Set (Fin n → Ω) := {w | searchOn wins (next b) (List.ofFn w) = some x}
    let S (b : Bool) : Set Ω := {z | wins m z = b}
    have hA (b : Bool) : MeasurableSet (A b) := measurableSet_searchOn hw (next b) x n
    have hS (b : Bool) : MeasurableSet (S b) := hw m (measurableSet_singleton b)
    have cut : {ω : Fin (n + 1) → Ω | searchOn wins (.ask m next) (List.ofFn ω) = some x} =
        MeasurableEquiv.piFinSuccAbove (fun _ => Ω) 0 ⁻¹'
          (S true ×ˢ A true ∪ S false ×ˢ A false) := by
      ext ω
      have join : MeasurableEquiv.piFinSuccAbove (fun _ => Ω) 0 ω = (ω 0, fun i => ω i.succ) :=
        Prod.ext rfl (Fin.removeNth_zero ω)
      rw [mem_preimage, join]
      simp only [List.ofFn_succ, searchOn, mem_ofPred_eq, mem_union, mem_prod, S, A]
      cases wins m (ω 0) <;> simp
    have apart : Disjoint (S true ×ˢ A true) (S false ×ˢ A false) :=
      Set.disjoint_left.mpr fun z h h' => by
        have yes : wins m z.1 = true := h.1
        have no : wins m z.1 = false := h'.1
        simp [yes] at no
    have rest : ν.real (S false) = 1 - ν.real (S true) := by
      rw [← probReal_compl_eq_one_sub (hS true)]
      congr 1
      ext z
      simp [S]
    have h₁ : (tapeLaw ν n).real (A true) =
        nameProb (fun m => ν.real {z | wins m z = true}) x (next true) := ih true (by omega)
    have h₀ : (tapeLaw ν n).real (A false) =
        nameProb (fun m => ν.real {z | wins m z = true}) x (next false) := ih false (by omega)
    have move := (tapeLaw_succ ν n).measure_preimage
      (((hS true).prod (hA true)).union ((hS false).prod (hA false))).nullMeasurableSet
    calc _ = (ν.prod (tapeLaw ν n)).real (S true ×ˢ A true ∪ S false ×ˢ A false) := by
          rw [cut, measureReal_def, move, ← measureReal_def]
      _ = ν.real (S true) * (tapeLaw ν n).real (A true) +
            ν.real (S false) * (tapeLaw ν n).real (A false) := by
          rw [measureReal_union apart ((hS false).prod (hA false)), measureReal_prod_prod,
            measureReal_prod_prod]
      _ = _ := by
          rw [rest, h₁, h₀]
          rfl

end Fresh

/-! ### A search without a limit on an endless supply of noises -/

section Endless

variable {Ω O : Type*} [MeasurableSpace Ω]

/-- The first `n` reruns of a search without a limit are at most `n` reruns. -/
theorem maxDepth_first_le (σ : OpenSearch) (n : ℕ) (h : List Bool) :
    (σ.first n h).maxDepth ≤ n := by
  induction n generalizing h with
  | zero => exact le_rfl
  | succ n ih =>
    cases e : σ h with
    | inl m =>
      have h₁ := ih (h ++ [true])
      have h₀ := ih (h ++ [false])
      simp only [OpenSearch.first, e, maxDepth_ask]
      omega
    | inr x => simp [OpenSearch.first, e, QueryTree.maxDepth]

omit [MeasurableSpace Ω] in
/-- A search that has named a number does not change it on more noises. -/
theorem searchOn_first_succ (wins : ℕ → Ω → Bool) (σ : OpenSearch) {x : ℕ} (z : Ω) (n : ℕ)
    (h : List Bool) (l : List Ω) (named : searchOn wins (σ.first n h) l = some (some x)) :
    searchOn wins (σ.first (n + 1) h) (l ++ [z]) = some (some x) := by
  induction n generalizing h l with
  | zero =>
    cases e : σ h with
    | inl m => simp [OpenSearch.first, e, searchOn] at named
    | inr y => simpa [OpenSearch.first, e, searchOn] using named
  | succ n ih =>
    cases e : σ h with
    | inl m =>
      rw [OpenSearch.first] at named ⊢
      simp only [e] at named ⊢
      cases l with
      | nil => simp [searchOn] at named
      | cons z' l => exact ih _ _ named
    | inr y => simpa [OpenSearch.first, e, searchOn] using named

omit [MeasurableSpace Ω] in
/-- More noises can only bring more reruns. -/
theorem rerunsOn_first_le_succ (wins : ℕ → Ω → Bool) (σ : OpenSearch) (z : Ω) (n : ℕ)
    (h : List Bool) (l : List Ω) :
    rerunsOn wins (σ.first n h) l ≤ rerunsOn wins (σ.first (n + 1) h) (l ++ [z]) := by
  induction n generalizing h l with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases e : σ h with
    | inl m =>
      rw [OpenSearch.first, OpenSearch.first]
      simp only [e]
      cases l with
      | nil => exact Nat.zero_le _
      | cons z' l => exact Nat.succ_le_succ (ih _ _)
    | inr y => simp [OpenSearch.first, e, rerunsOn]

variable {wins : ℕ → Ω → Bool}

theorem measurable_rerunsOn (hw : ∀ m, Measurable (wins m)) (search : QueryTree ℕ Bool O) (n : ℕ) :
    Measurable fun u : Fin n → Ω => (rerunsOn wins search (List.ofFn u) : ℝ≥0∞) := by
  induction search generalizing n with
  | done y =>
    simp only [rerunsOn]
    exact measurable_const
  | ask m next ih =>
    cases n with
    | zero =>
      simp only [List.ofFn_zero, rerunsOn]
      exact measurable_const
    | succ n =>
      have rest : Measurable fun z : Bool × (Fin n → Ω) =>
          (rerunsOn wins (next z.1) (List.ofFn z.2) : ℝ≥0∞) + 1 :=
        measurable_from_prod_countable_right fun b => (ih b n).add_const 1
      have eq : (fun u : Fin (n + 1) → Ω => (rerunsOn wins (.ask m next) (List.ofFn u) : ℝ≥0∞)) =
          fun u => (rerunsOn wins (next (wins m (u 0))) (List.ofFn fun i => u i.succ) : ℝ≥0∞) +
            1 := by
        funext u
        rw [List.ofFn_succ, rerunsOn, Nat.cast_add, Nat.cast_one]
      rw [eq]
      exact rest.comp (((hw m).comp (measurable_pi_apply 0)).prodMk
        (measurable_pi_iff.mpr fun i => measurable_pi_apply i.succ))

private theorem meanSearchPrice_one_nonneg {p : ℕ → ℝ} (hp : ∀ m, p m ∈ Icc (0 : ℝ) 1)
    (search : QueryTree ℕ Bool O) : 0 ≤ meanSearchPrice p 1 search := by
  induction search with
  | done y => exact le_rfl
  | ask m next ih =>
    exact add_nonneg zero_le_one (add_nonneg (mul_nonneg (hp m).1 (ih true))
      (mul_nonneg (sub_nonneg.mpr (hp m).2) (ih false)))

variable {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- **The mean number of reruns.** Let every rerun of a search use a fresh noise. If there are
enough noises, then the mean number of reruns is `meanSearchPrice` with the price `1` for each. -/
theorem lintegral_rerunsOn (hw : ∀ m, Measurable (wins m)) (search : QueryTree ℕ Bool O) {n : ℕ}
    (limit : search.maxDepth ≤ n) :
    ∫⁻ u, (rerunsOn wins search (List.ofFn u) : ℝ≥0∞) ∂tapeLaw ν n =
      ENNReal.ofReal (meanSearchPrice (fun m => ν.real {z | wins m z = true}) 1 search) := by
  have hp (m : ℕ) : ν.real {z | wins m z = true} ∈ Icc (0 : ℝ) 1 :=
    ⟨measureReal_nonneg, measureReal_le_one⟩
  induction search generalizing n with
  | done y => simp [rerunsOn, meanSearchPrice]
  | ask m next ih =>
    rw [maxDepth_ask] at limit
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    let rest (b : Bool) : ℝ≥0∞ := ENNReal.ofReal
      (meanSearchPrice (fun m => ν.real {z | wins m z = true}) 1 (next b))
    have h₁ : ∫⁻ u, (rerunsOn wins (next true) (List.ofFn u) : ℝ≥0∞) ∂tapeLaw ν n = rest true :=
      ih true (by omega)
    have h₀ : ∫⁻ u, (rerunsOn wins (next false) (List.ofFn u) : ℝ≥0∞) ∂tapeLaw ν n = rest false :=
      ih false (by omega)
    have both (b : Bool) : ∫⁻ u, (rerunsOn wins (next b) (List.ofFn u) : ℝ≥0∞) ∂tapeLaw ν n =
      rest b := by cases b; exacts [h₀, h₁]
    let F : Ω × (Fin n → Ω) → ℝ≥0∞ := fun z =>
      (rerunsOn wins (next (wins m z.1)) (List.ofFn z.2) : ℝ≥0∞) + 1
    have hF : Measurable F :=
      (measurable_from_prod_countable_right (f := fun z : Bool × (Fin n → Ω) =>
        (rerunsOn wins (next z.1) (List.ofFn z.2) : ℝ≥0∞) + 1)
        fun b => (measurable_rerunsOn hw (next b) n).add_const 1).comp
          (((hw m).comp measurable_fst).prodMk measurable_snd)
    have cut (u : Fin (n + 1) → Ω) : (rerunsOn wins (.ask m next) (List.ofFn u) : ℝ≥0∞) =
        F (MeasurableEquiv.piFinSuccAbove (fun _ => Ω) 0 u) := by
      have join : MeasurableEquiv.piFinSuccAbove (fun _ => Ω) 0 u = (u 0, fun i => u i.succ) :=
        Prod.ext rfl (Fin.removeNth_zero u)
      rw [join, List.ofFn_succ, rerunsOn, Nat.cast_add, Nat.cast_one]
    have yes : ν (wins m ⁻¹' {true}) = ENNReal.ofReal (ν.real {z | wins m z = true}) := by
      rw [ofReal_measureReal]
      rfl
    have won : MeasurableSet {z | wins m z = true} := hw m (measurableSet_singleton true)
    have no : ν (wins m ⁻¹' {false}) = ENNReal.ofReal (1 - ν.real {z | wins m z = true}) := by
      rw [← probReal_compl_eq_one_sub won, ofReal_measureReal]
      congr 1
      ext z
      simp
    calc ∫⁻ u, (rerunsOn wins (.ask m next) (List.ofFn u) : ℝ≥0∞) ∂tapeLaw ν (n + 1)
        = ∫⁻ z, F z ∂ν.prod (tapeLaw ν n) := by
          simp only [cut]
          exact (tapeLaw_succ ν n).lintegral_comp hF
      _ = ∫⁻ z, (rest (wins m z) + 1) ∂ν := by
          rw [lintegral_prod _ hF.aemeasurable]
          refine lintegral_congr fun z => ?_
          change ∫⁻ w, ((rerunsOn wins (next (wins m z)) (List.ofFn w) : ℝ≥0∞) + 1) ∂tapeLaw ν n = _
          rw [lintegral_add_right _ measurable_const, both, lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ b, rest b ∂ν.map (wins m) + 1 := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_map (measurable_of_countable _) (hw m)]
      _ = rest true * ENNReal.ofReal (ν.real {z | wins m z = true}) +
            rest false * ENNReal.ofReal (1 - ν.real {z | wins m z = true}) + 1 := by
          rw [lintegral_fintype, Fintype.sum_bool,
            Measure.map_apply (hw m) (measurableSet_singleton _),
            Measure.map_apply (hw m) (measurableSet_singleton _), yes, no]
      _ = _ := by
          have p₁ := meanSearchPrice_one_nonneg hp (next true)
          have p₀ := meanSearchPrice_one_nonneg hp (next false)
          have q := sub_nonneg.mpr (hp m).2
          rw [← ENNReal.ofReal_mul p₁, ← ENNReal.ofReal_mul p₀, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add (mul_nonneg p₁ (hp m).1) (mul_nonneg p₀ q),
            ← ENNReal.ofReal_add (add_nonneg (mul_nonneg p₁ (hp m).1) (mul_nonneg p₀ q))
              zero_le_one]
          congr 1
          simp only [meanSearchPrice, Pi.one_apply]
          ring

omit [MeasurableSpace Ω] in
private theorem ofFn_first (ω : ℕ → Ω) (n : ℕ) :
    (List.ofFn fun i : Fin (n + 1) => ω i) = (List.ofFn fun i : Fin n => ω i) ++ [ω n] :=
  List.ofFn_succ_last

/-- **The name of a search without a limit.** On an endless supply of fresh noises, the probability
that the search stops and names `x` is `openName`. -/
theorem measure_name_eq_openName (hw : ∀ m, Measurable (wins m)) (σ : OpenSearch) (x : ℕ) :
    (Measure.infinitePi fun _ : ℕ => ν) {ω | ∃ n, searchOn wins (σ.first n [])
        (List.ofFn fun i : Fin n => ω i) = some (some x)} =
      openName (fun m => ν.real {z | wins m z = true}) x σ := by
  let E (n : ℕ) : Set (ℕ → Ω) :=
    {ω | searchOn wins (σ.first n []) (List.ofFn fun i : Fin n => ω i) = some (some x)}
  have mono : Monotone E := monotone_nat_of_le_succ fun n ω h => by
    change searchOn wins (σ.first (n + 1) []) (List.ofFn fun i : Fin (n + 1) => ω i) = _
    rw [ofFn_first]
    exact searchOn_first_succ wins σ (ω n) n [] _ h
  have all : {ω : ℕ → Ω | ∃ n, searchOn wins (σ.first n []) (List.ofFn fun i : Fin n => ω i) =
      some (some x)} = ⋃ n, E n := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, E]
  rw [all, mono.measure_iUnion, openName]
  refine iSup_congr fun n => ?_
  have meas := measurableSet_searchOn hw (σ.first n []) (some x) n
  rw [← measureReal_searchOn hw (σ.first n []) (maxDepth_first_le σ n []) (some x),
    ofReal_measureReal]
  exact (measurePreserving_infinitePi_prefix ν n).measure_preimage meas.nullMeasurableSet

/-- **The mean number of reruns of a search without a limit.** On an endless supply of fresh noises
it is `openPrice` with the price `1` for each rerun. -/
theorem lintegral_reruns_eq_openPrice (hw : ∀ m, Measurable (wins m)) (σ : OpenSearch) :
    ∫⁻ ω, ⨆ n, (rerunsOn wins (σ.first n []) (List.ofFn fun i : Fin n => ω i) : ℝ≥0∞)
        ∂(Measure.infinitePi fun _ : ℕ => ν) =
      openPrice (fun m => ν.real {z | wins m z = true}) 1 σ := by
  have first (n : ℕ) := measurePreserving_infinitePi_prefix ν n
  have meas (n : ℕ) := measurable_rerunsOn hw (σ.first n []) n
  have meas' (n : ℕ) : Measurable fun ω : ℕ → Ω =>
      (rerunsOn wins (σ.first n []) (List.ofFn fun i : Fin n => ω i) : ℝ≥0∞) :=
    (meas n).comp (first n).measurable
  rw [lintegral_iSup meas', openPrice]
  · refine iSup_congr fun n => ?_
    rw [← lintegral_rerunsOn hw (σ.first n []) (maxDepth_first_le σ n [])]
    exact (first n).lintegral_comp (meas n)
  · refine monotone_nat_of_le_succ fun n ω => ?_
    change (_ : ℝ≥0∞) ≤ (rerunsOn wins (σ.first (n + 1) []) (List.ofFn fun i : Fin (n + 1) => ω i) :
      ℝ≥0∞)
    rw [ofFn_first]
    exact Nat.cast_le.mpr (rerunsOn_first_le_succ wins σ (ω n) n [] _)

end Endless

end WhichStep.Replay
