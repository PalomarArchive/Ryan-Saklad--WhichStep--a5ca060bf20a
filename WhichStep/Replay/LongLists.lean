module

public import WhichStep.Replay.GridLaws

/-! # Long lists of laws nearly force a pairing

This file proves `LongListsComeClose` and its case with Gumbel-max (`longLists_gumbel`).

Fix the token `0`. For every other token count the numbers of the grid at which it beats `0`. The
law of these counts is the same for all samplers that are exact and stable on the list, as long as
no token wins at all numbers, because the chance that no count exceeds given numbers is the
probability of `0` in one law of the list (`gridCounts_law`, `real_eq_of_orthants`). The answer to
`p` is a function of the counts unless two tokens tie. A tie of two tokens has probability at most
`h / 2` (`gridCounts_tie_le`), and a token wins at all numbers with probability at most
`exp (-(k * h))` (`gridCounts_full_le`). So outside an event of small probability the two answers
are the same function of the same random counts for every sampler.
-/

@[expose] public section

namespace WhichStep.Replay

open Finset MeasureTheory
open Basic.Probability (IsFullSupport IsProbVec totalVariation)
open Basic.Sampling (IsCalibratedOn MeasurableFibres clocks draw draw_isCalibratedOn
  draw_measurableFibres draw_respects raceTable raceTable_eq_sharedNoiseTable sharedNoiseTable)

universe u v

/-! ### Laws of counts and distances of tables -/

section Orthants

variable {V : Type*} [Fintype V]

/-- The vectors below `M` that agree with `M` on the set `T`. -/
private def below (T : Finset V) (M : V → ℕ) : Set (V → ℕ) :=
  {v | ∀ a, v a ≤ M a ∧ (a ∈ T → v a = M a)}

private theorem measurableSet_all (B : Set (V → ℕ)) : MeasurableSet B :=
  (Set.to_countable B).measurableSet

omit [Fintype V] in
/-- One more fixed coordinate `c` removes the vectors that are smaller at `c`. -/
private theorem below_insert [DecidableEq V] {T : Finset V} {c : V} (hc : c ∉ T) {M : V → ℕ}
    (pos : 0 < M c) :
    below (insert c T) M = below T M \ below T (Function.update M c (M c - 1)) ∧
      below T (Function.update M c (M c - 1)) ⊆ below T M := by
  have at_c : Function.update M c (M c - 1) c = M c - 1 := Function.update_self ..
  have off {a : V} (ne : a ≠ c) : Function.update M c (M c - 1) a = M a :=
    Function.update_of_ne ne ..
  constructor
  · ext v
    constructor
    · intro h
      refine ⟨fun a => ⟨(h a).1, fun ha => (h a).2 (mem_insert_of_mem ha)⟩, fun h' => ?_⟩
      have h₁ := (h c).2 (mem_insert_self c T)
      have h₂ := (h' c).1
      omega
    · rintro ⟨h, h'⟩ a
      refine ⟨(h a).1, fun ha => ?_⟩
      rcases mem_insert.mp ha with rfl | ha
      · by_contra ne
        refine h' fun b => ?_
        by_cases ba : b = a
        · subst ba
          exact ⟨by have := (h b).1; omega, fun hb => absurd hb hc⟩
        · rw [off ba]
          exact h b
      · exact (h a).2 ha
  · intro v h a
    by_cases ac : a = c
    · subst ac
      exact ⟨by have := (h a).1; omega, fun ha => absurd ha hc⟩
    · rw [← off ac]
      exact h a

/-- Let two finite measures on vectors of natural numbers give the same mass to the vectors below
`M`, for all `M` with entries at most `K`. Then they give the same mass to every set of such
vectors. -/
theorem real_eq_of_orthants {ν ν' : Measure (V → ℕ)} [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    {K : ℕ} (same : ∀ M : V → ℕ, (∀ a, M a ≤ K) → ν.real (Set.Iic M) = ν'.real (Set.Iic M))
    {B : Set (V → ℕ)} (hB : ∀ M ∈ B, ∀ a, M a ≤ K) : ν.real B = ν'.real B := by
  classical
  have cell (T : Finset V) : ∀ M : V → ℕ, (∀ a, M a ≤ K) →
      ν.real (below T M) = ν'.real (below T M) := by
    induction T using Finset.induction_on with
    | empty =>
      intro M hM
      have e : below ∅ M = Set.Iic M := by
        ext v
        simp [below, Pi.le_def]
      rw [e]
      exact same M hM
    | insert c T hc ih =>
      intro M hM
      rcases Nat.eq_zero_or_pos (M c) with zero | pos
      · have e : below (insert c T) M = below T M := by
          ext v
          refine forall_congr' fun a => and_congr_right fun le => ?_
          rw [mem_insert]
          refine ⟨fun h ha => h (.inr ha), ?_⟩
          rintro h (rfl | ha)
          · omega
          · exact h ha
        rw [e]
        exact ih M hM
      · obtain ⟨e, sub⟩ := below_insert hc pos
        have hL (a : V) : Function.update M c (M c - 1) a ≤ K := by
          by_cases ac : a = c
          · rw [ac, Function.update_self]
            exact (Nat.sub_le _ _).trans (hM c)
          · rw [Function.update_of_ne ac]
            exact hM a
        rw [e, measureReal_sdiff sub (measurableSet_all _),
          measureReal_sdiff sub (measurableSet_all _), ih M hM, ih _ hL]
  have point {M : V → ℕ} (hM : ∀ a, M a ≤ K) : ν.real {M} = ν'.real {M} := by
    have e : below univ M = {M} := by
      ext v
      exact ⟨fun h => funext fun a => (h a).2 (mem_univ a),
        fun h a => ⟨(congrFun h a).le, fun _ => congrFun h a⟩⟩
    rw [← e]
    exact cell univ M hM
  have fin : B.Finite := (Set.finite_Iic fun _ : V => K).subset fun M hM a => hB M hM a
  rw [← fin.coe_toFinset, ← sum_measureReal_singleton, ← sum_measureReal_singleton]
  exact sum_congr rfl fun M hM => point (hB M (fin.mem_toFinset.mp hM))

end Orthants

section Distance

variable {Ω Ω' X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}
  {μ' : Measure Ω'} [Fintype X]

private theorem sum_real_diff [IsFiniteMeasure μ] {f : Ω → X} (hf : MeasurableFibres f) {G : Set Ω}
    (hG : MeasurableSet G) : ∑ x, μ.real ({ω | f ω = x} \ G) = μ.real Gᶜ := by
  have apart : Pairwise fun x y => Disjoint ({ω | f ω = x} \ G) ({ω | f ω = y} \ G) :=
    fun x y ne => Set.disjoint_left.mpr fun ω h h' => ne (h.1.symm.trans h'.1)
  rw [← measureReal_iUnion_fintype apart fun x => (hf x).diff hG]
  congr 1
  ext ω
  simp

/-- Two random variables on two probability spaces, with an event for each. If they have the same
law on the events, the distance of their laws is at most the mean probability of the two
complements. -/
theorem totalVariation_le_of_same_on [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    {f : Ω → X} {f' : Ω' → X} (hf : MeasurableFibres f) (hf' : MeasurableFibres f') {G : Set Ω}
    {G' : Set Ω'} (hG : MeasurableSet G) (hG' : MeasurableSet G')
    (same : ∀ x, μ.real ({ω | f ω = x} ∩ G) = μ'.real ({ω | f' ω = x} ∩ G')) :
    totalVariation (fun x => μ.real {ω | f ω = x}) (fun x => μ'.real {ω | f' ω = x}) ≤
      (μ.real Gᶜ + μ'.real G'ᶜ) / 2 := by
  refine div_le_div_of_nonneg_right ?_ two_pos.le
  rw [← sum_real_diff hf hG, ← sum_real_diff hf' hG', ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have h := measureReal_inter_add_sdiff (μ := μ) (s := {ω | f ω = x}) hG
  have h' := measureReal_inter_add_sdiff (μ := μ') (s := {ω | f' ω = x}) hG'
  have n := measureReal_nonneg (μ := μ) (s := {ω | f ω = x} \ G)
  have n' := measureReal_nonneg (μ := μ') (s := {ω | f' ω = x} \ G')
  have := same x
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end Distance

/-! ### The counts of a sampler -/

section Counts

variable {n k : ℕ} {h : ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)}

/-- For every token the number of points of the grid at which it beats the token `0`. -/
noncomputable def gridCounts (S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)) (h : ℝ) (k : ℕ) (ω : Ω) :
    Fin (n + 3) → ℕ := gridWins (gridAnswers S h ω) k 0

theorem measurable_gridCounts (fib : ∀ r, MeasurableFibres (S r)) :
    Measurable (gridCounts S h k) := by
  refine measurable_pi_iff.mpr fun a => ?_
  simp only [gridCounts, gridWins, card_filter]
  refine Finset.measurable_fun_sum _ fun m _ => Measurable.ite ?_ measurable_const measurable_const
  exact (MeasurableSet.const _).inter (fib _ a)

omit [MeasurableSpace Ω] in
theorem gridCounts_zero (ω : Ω) : gridCounts S h k ω 0 = 0 := by simp [gridCounts, gridWins]

/-- The chance that no count exceeds given numbers is the same for all exact and stable
samplers. -/
theorem gridCounts_law (hh : 0 < h) (cal : IsCalibratedOn (gridList h (2 * (k * h))) μ S)
    (stab : IsStableOn (gridList h (2 * (k * h))) μ S) {M : Fin (n + 3) → ℕ}
    (hM : ∀ a, M a ≤ 2 * k) :
    μ.real {ω | gridCounts S h k ω ≤ M} =
      gridLaw h univ (fun a => if a = 0 then 0 else (k : ℤ) - M a) 0 := by
  have size (a : Fin (n + 3)) : |if a = 0 then 0 else (k : ℤ) - M a| ≤ k := by
    split_ifs
    · simp
    · exact abs_le.mpr ⟨by have := hM a; omega, by omega⟩
  refine Eq.trans (measureReal_congr ?_)
    (cal _ (gridLaw_mem_gridList hh (fits_univ 0 size)) 0)
  filter_upwards [ae_stableAnswers hh cal stab] with ω hω
  refine Iff.trans ?_ (hω.answer_eq_base_iff (o := 0) (by simp) size).symm
  refine forall_congr' fun a => ?_
  by_cases ha : a = 0
  · subst ha
    simp [gridCounts_zero]
  · simp only [ha, ite_false, gridCounts]
    omega

/-- A token beats `0` at all numbers with probability at most `exp (-(k * h))`. -/
theorem gridCounts_full_le (hh : 0 < h) (cal : IsCalibratedOn (gridList h (2 * (k * h))) μ S)
    (stab : IsStableOn (gridList h (2 * (k * h))) μ S) (a : Fin (n + 3)) (ha : a ≠ 0) :
    μ.real {ω | 2 * k < gridCounts S h k ω a} ≤ Real.exp (-(k * h)) := by
  have hk : |(k : ℤ)| ≤ 2 * k := abs_le.mpr ⟨by omega, by omega⟩
  have e : μ.real {ω | 2 * k < gridCounts S h k ω a} = Real.sigmoid (-((k : ℤ) * h)) := by
    rw [← duel_law_snd hh cal ha.symm hk]
    refine measureReal_congr ?_
    filter_upwards [ae_stableAnswers hh cal stab] with ω hω
    refine (hω.lt_wins_iff ha.symm le_rfl).trans ?_
    have : ((2 * k : ℕ) : ℤ) - k = k := by push_cast; ring
    rw [this]
  rw [e, Real.sigmoid_def, neg_neg, Int.cast_natCast, Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) (by linarith)

/-- Two tokens tie for a law on the grid with probability at most `h / 2`. -/
theorem gridCounts_tie_le (hh : 0 < h) (fib : ∀ r, MeasurableFibres (S r))
    (cal : IsCalibratedOn (gridList h (2 * (k * h))) μ S)
    (stab : IsStableOn (gridList h (2 * (k * h))) μ S) (y : Fin (n + 3) → ℤ)
    {a b : Fin (n + 3)} (ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b) :
    μ.real {ω | (1 ≤ gridCounts S h k ω a ∧ gridCounts S h k ω a ≤ 2 * k) ∧
      (1 ≤ gridCounts S h k ω b ∧ gridCounts S h k ω b ≤ 2 * k) ∧
        (gridCounts S h k ω a : ℤ) + y a = gridCounts S h k ω b + y b} ≤ h / 2 := by
  by_cases small : |y a - y b| ≤ 2 * k - 1
  · obtain ⟨lo, hi⟩ := abs_le.mp small
    have h₁ : |y a - y b + 1| ≤ 2 * k := abs_le.mpr ⟨by omega, by omega⟩
    have h₂ : |y b - y a + 1| ≤ 2 * k := abs_le.mpr ⟨by omega, by omega⟩
    let E := {ω | gridDuel (gridAnswers S h ω) a b (y a - y b + 1) = a}
    let E' := {ω | gridDuel (gridAnswers S h ω) b a (y b - y a + 1) = b}
    have all : μ.real (E ∪ E') = 1 := by
      rw [← probReal_univ (μ := μ)]
      refine measureReal_congr ?_
      filter_upwards [ae_stableAnswers hh cal stab] with ω hω
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      by_contra none
      obtain ⟨no, no'⟩ := not_or.mp none
      have := hω.duel_sum_neg ab h₁ h₂ ((hω.duel_mem ab h₁).resolve_left no)
        ((hω.duel_mem ab.symm h₂).resolve_left no')
      omega
    have sum := measureReal_union_add_inter (μ := μ) (s := E) (t := E') (fib _ b)
    rw [all, duel_law_fst hh cal ab h₁, duel_law_fst hh cal ab.symm h₂] at sum
    have flip : Real.sigmoid (((y b - y a + 1 : ℤ) : ℝ) * h) =
        1 - Real.sigmoid (((y a - y b - 1 : ℤ) : ℝ) * h) := by
      rw [← Real.sigmoid_neg]
      congr 1
      push_cast
      ring
    have close := (abs_le.mp (Basic.Architecture.abs_sigmoid_sub_le
      (((y a - y b + 1 : ℤ) : ℝ) * h) (((y a - y b - 1 : ℤ) : ℝ) * h))).2
    have width : |((y a - y b + 1 : ℤ) : ℝ) * h - ((y a - y b - 1 : ℤ) : ℝ) * h| = 2 * h := by
      rw [← abs_of_pos (show 0 < 2 * h by positivity)]
      congr 1
      push_cast
      ring
    rw [width] at close
    have le : μ.real {ω | (1 ≤ gridCounts S h k ω a ∧ gridCounts S h k ω a ≤ 2 * k) ∧
        (1 ≤ gridCounts S h k ω b ∧ gridCounts S h k ω b ≤ 2 * k) ∧
          (gridCounts S h k ω a : ℤ) + y a = gridCounts S h k ω b + y b} ≤ μ.real (E ∩ E') := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [ae_stableAnswers hh cal stab] with ω hω
      rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, tie⟩
      exact hω.duels_of_tie ha.symm hb.symm ab a₁ b₁ a₂ b₂ tie
    linarith
  · refine (measureReal_mono_null (s₂ := ∅) ?_ (by simp)).trans_le (by positivity)
    rintro ω ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, tie⟩
    exact small (abs_le.mpr ⟨by omega, by omega⟩)

end Counts

/-! ### The bound -/

section Bound

variable {n k : ℕ} {h : ℝ}

/-- The counts that decide the answers to the laws `y` and `z`. No token wins at all numbers, and no
two tokens tie. -/
def DecidedCounts (k : ℕ) (y z : Fin (n + 3) → ℤ) : Set (Fin (n + 3) → ℕ) :=
  {N | (∀ a, N a ≤ 2 * k) ∧ IsUntied 0 y N ∧ IsUntied 0 z N}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)}

/-- The counts fail to decide the two answers with probability at most
`(n + 2) * exp (-(k * h)) + (n + 2) * (n + 1) / 2 * h`. -/
theorem gridCounts_undecided_le (hh : 0 < h) (fib : ∀ r, MeasurableFibres (S r))
    (cal : IsCalibratedOn (gridList h (2 * (k * h))) μ S)
    (stab : IsStableOn (gridList h (2 * (k * h))) μ S) (y z : Fin (n + 3) → ℤ) :
    μ.real {ω | gridCounts S h k ω ∈ DecidedCounts k y z}ᶜ ≤
      (n + 2) * (n + 1) / 2 * h + (n + 2) * Real.exp (-(k * h)) := by
  let R : Finset (Fin (n + 3)) := univ.erase 0
  have hR : #R = n + 2 := by simp [R]
  let full (a : Fin (n + 3)) : Set Ω := {ω | 2 * k < gridCounts S h k ω a}
  let tie (y : Fin (n + 3) → ℤ) (e : Finset (Fin (n + 3))) : Set Ω :=
    {ω | ∃ a ∈ e, ∃ b ∈ e, a ≠ b ∧ (1 ≤ gridCounts S h k ω a ∧ gridCounts S h k ω a ≤ 2 * k) ∧
      (1 ≤ gridCounts S h k ω b ∧ gridCounts S h k ω b ≤ 2 * k) ∧
        (gridCounts S h k ω a : ℤ) + y a = gridCounts S h k ω b + y b}
  have pairs : (#(powersetCard 2 R) : ℝ) = (n + 2) * (n + 1) / 2 := by
    rw [card_powersetCard, hR, Nat.cast_choose_two]
    push_cast
    ring
  have ties (y : Fin (n + 3) → ℤ) :
      μ.real (⋃ e ∈ powersetCard 2 R, tie y e) ≤ (n + 2) * (n + 1) / 2 * (h / 2) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    rw [← pairs, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun e he => ?_
    obtain ⟨sub, two⟩ := mem_powersetCard.mp he
    obtain ⟨a, b, ab, rfl⟩ := card_eq_two.mp two
    have ha : a ≠ 0 := (mem_erase.mp (sub (by simp))).1
    have hb : b ≠ 0 := (mem_erase.mp (sub (by simp))).1
    refine (measureReal_mono ?_).trans (gridCounts_tie_le hh fib cal stab y ha hb ab)
    rintro ω ⟨c, hc, d, hd, cd, h₁, h₂, h₃⟩
    simp only [mem_insert, mem_singleton] at hc hd
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    · exact absurd rfl cd
    · exact ⟨h₁, h₂, h₃⟩
    · exact ⟨h₂, h₁, h₃.symm⟩
    · exact absurd rfl cd
  have fulls : μ.real (⋃ a ∈ R, full a) ≤ (n + 2) * Real.exp (-(k * h)) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have := sum_le_card_nsmul R (fun a => μ.real (full a)) _ fun a ha =>
      gridCounts_full_le hh cal stab a (mem_erase.mp ha).1
    rw [hR, nsmul_eq_mul] at this
    exact_mod_cast this
  have cover : {ω | gridCounts S h k ω ∈ DecidedCounts k y z}ᶜ ⊆
      (⋃ a ∈ R, full a) ∪
        ((⋃ e ∈ powersetCard 2 R, tie y e) ∪ ⋃ e ∈ powersetCard 2 R, tie z e) := by
    intro ω no
    by_cases few : ∀ a, gridCounts S h k ω a ≤ 2 * k
    · right
      have untied (y : Fin (n + 3) → ℤ) (no : ¬IsUntied 0 y (gridCounts S h k ω)) :
          ω ∈ ⋃ e ∈ powersetCard 2 R, tie y e := by
        simp only [IsUntied, not_forall, not_ne_iff] at no
        obtain ⟨a, b, ha, hb, ab, a₁, b₁, e⟩ := no
        refine Set.mem_iUnion₂.mpr ⟨{a, b}, mem_powersetCard.mpr ⟨?_, card_pair ab⟩, ?_⟩
        · intro c hc
          rcases mem_insert.mp hc with rfl | hc
          · simp [R, ha]
          · simp [R, mem_singleton.mp hc, hb]
        · exact ⟨a, by simp, b, by simp, ab, ⟨a₁, few a⟩, ⟨b₁, few b⟩, e⟩
      by_cases hy : IsUntied 0 y (gridCounts S h k ω)
      · exact .inr (untied z fun hz => no ⟨few, hy, hz⟩)
      · exact .inl (untied y hy)
    · left
      obtain ⟨a, ha⟩ := not_forall.mp few
      refine Set.mem_iUnion₂.mpr ⟨a, mem_erase.mpr ⟨?_, mem_univ a⟩, not_le.mp ha⟩
      rintro rfl
      exact ha (by rw [gridCounts_zero]; omega)
  have := (measureReal_mono (μ := μ) cover).trans ((measureReal_union_le _ _).trans
    (add_le_add fulls ((measureReal_union_le _ _).trans (add_le_add (ties y) (ties z)))))
  linarith

omit [MeasurableSpace Ω] in
/-- Where the counts decide, the answer to a law is the token with the best score. -/
theorem answer_iff_of_decided {ω : Ω} (hω : StableAnswers k (gridAnswers S h ω))
    {y : Fin (n + 3) → ℤ} (y0 : y 0 = 0) (hy : ∀ a, |y a| ≤ k)
    (few : ∀ a, gridCounts S h k ω a ≤ 2 * k) (untied : IsUntied 0 y (gridCounts S h k ω))
    (i : Fin (n + 3)) :
    S (gridLaw h univ y) ω = i ↔
      ∀ j, j ≠ i →
        gridScore k 0 y (gridCounts S h k ω) j < gridScore k 0 y (gridCounts S h k ω) i := by
  have best := fun {i j : Fin (n + 3)} => hω.score_lt_of_answer y0 hy (fun a _ => few a) untied
    (i := i) (j := j)
  refine ⟨fun hi j ji => best hi ji, fun top => ?_⟩
  by_contra ne
  exact lt_asymm (top _ ne) (best rfl (Ne.symm ne))

/-- Where the counts decide, both answers are functions of the counts. -/
theorem decided_law (hh : 0 < h) (cal : IsCalibratedOn (gridList h (2 * (k * h))) μ S)
    (stab : IsStableOn (gridList h (2 * (k * h))) μ S) {y z : Fin (n + 3) → ℤ} (y0 : y 0 = 0)
    (z0 : z 0 = 0) (hy : ∀ a, |y a| ≤ k) (hz : ∀ a, |z a| ≤ k) (x : Fin (n + 3) × Fin (n + 3)) :
    μ.real ({ω | (S (gridLaw h univ y) ω, S (gridLaw h univ z) ω) = x} ∩
        {ω | gridCounts S h k ω ∈ DecidedCounts k y z}) =
      μ.real {ω | gridCounts S h k ω ∈ {N | N ∈ DecidedCounts k y z ∧
        (∀ j, j ≠ x.1 → gridScore k 0 y N j < gridScore k 0 y N x.1) ∧
          ∀ j, j ≠ x.2 → gridScore k 0 z N j < gridScore k 0 z N x.2}} := by
  refine measureReal_congr ?_
  filter_upwards [ae_stableAnswers hh cal stab] with ω hω
  refine and_comm.trans (and_congr_right fun d => ?_)
  exact Prod.ext_iff.trans (and_congr (answer_iff_of_decided hω y0 hy d.1 d.2.1 x.1)
    (answer_iff_of_decided hω z0 hz d.1 d.2.2 x.2))

omit [IsProbabilityMeasure μ] in
private theorem table_eq (r s : Fin (n + 3) → ℝ) :
    (fun x : Fin (n + 3) × Fin (n + 3) => sharedNoiseTable μ (S r) (S s) x.1 x.2) =
      fun x => μ.real {ω | (S r ω, S s ω) = x} := by
  funext x
  rw [sharedNoiseTable]
  congr 1
  ext ω
  exact (Prod.ext_iff (x := (S r ω, S s ω)) (y := x)).symm

end Bound

theorem longListsComeClose : LongListsComeClose.{u, v} := by
  intro n k h hh
  have list : (2 * (k * h) : ℝ) = ((2 * k : ℕ) : ℝ) * h := by push_cast; ring
  refine ⟨by rw [list]; exact gridList_finite _ hh, ?_⟩
  intro p q hp hq pos pos' gp gq Ω Ω' _ _ μ μ' _ _ S S' fib fib' cal cal' stab stab'
  obtain ⟨y, y0, hy, rfl⟩ := exists_eq_gridLaw_univ hh hp pos gp 0
  obtain ⟨z, z0, hz, rfl⟩ := exists_eq_gridLaw_univ hh hq pos' gq 0
  have mc := measurable_gridCounts (h := h) (k := k) fib
  have mc' := measurable_gridCounts (h := h) (k := k) fib'
  have all (B : Set (Fin (n + 3) → ℕ)) : MeasurableSet B := (Set.to_countable B).measurableSet
  rw [table_eq, table_eq]
  refine (totalVariation_le_of_same_on ((fib _).prodMk (fib _)) ((fib' _).prodMk (fib' _))
    (G := {ω | gridCounts S h k ω ∈ DecidedCounts k y z})
    (G' := {ω | gridCounts S' h k ω ∈ DecidedCounts k y z})
    (mc (all _)) (mc' (all _)) fun x => ?_).trans ?_
  · rw [decided_law hh cal stab y0 z0 hy hz x, decided_law hh cal' stab' y0 z0 hy hz x]
    have := real_eq_of_orthants (ν := μ.map (gridCounts S h k)) (ν' := μ'.map (gridCounts S' h k))
      (K := 2 * k) (fun M hM => ?_) (B := {N | N ∈ DecidedCounts k y z ∧
        (∀ j, j ≠ x.1 → gridScore k 0 y N j < gridScore k 0 y N x.1) ∧
          ∀ j, j ≠ x.2 → gridScore k 0 z N j < gridScore k 0 z N x.2}) fun N hN => hN.1.1
    · rwa [map_measureReal_apply mc (all _), map_measureReal_apply mc' (all _)] at this
    · rw [map_measureReal_apply mc (all _), map_measureReal_apply mc' (all _)]
      exact (gridCounts_law hh cal stab hM).trans (gridCounts_law hh cal' stab' hM).symm
  · have := gridCounts_undecided_le hh fib cal stab y z
    have := gridCounts_undecided_le hh fib' cal' stab' y z
    linarith

/-- Gumbel-max is stable on every list of laws. -/
theorem isStableOn_draw {n : ℕ} {F : Set (Fin (n + 3) → ℝ)} (laws : ∀ r ∈ F, IsProbVec r) :
    IsStableOn F (clocks (Fin (n + 3))) draw := by
  intro p hp q hq i j ij le
  refine measure_eq_zero_iff_ae_notMem.mpr ?_
  filter_upwards [Basic.Gumbel.stability p q (laws p hp) (laws q hq)] with ω h both
  exact h i j ij both.1 le both.2

/-- **Long lists come close to Gumbel-max.** A sampler that is exact and stable on the list of
`LongListsComeClose` gives its answers to `p` and `q` nearly the joint law of Gumbel-max. -/
theorem longLists_gumbel {n k : ℕ} {h : ℝ} (hh : 0 < h) {p q : Fin (n + 3) → ℝ} (hp : IsProbVec p)
    (hq : IsProbVec q) (pos : IsFullSupport p) (pos' : IsFullSupport q)
    (gp : OddsOnGrid h (k * h) p) (gq : OddsOnGrid h (k * h) q) {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)}
    (fib : ∀ r, MeasurableFibres (S r)) (cal : IsCalibratedOn (gridList h (2 * (k * h))) μ S)
    (stab : IsStableOn (gridList h (2 * (k * h))) μ S) :
    totalVariation (fun x : Fin (n + 3) × Fin (n + 3) => sharedNoiseTable μ (S p) (S q) x.1 x.2)
        (fun x => raceTable p q x.1 x.2) ≤
      (n + 2) * (n + 1) / 2 * h + (n + 2) * Real.exp (-(k * h)) := by
  have laws : ∀ r ∈ (gridList h (2 * (k * h)) : Set (Fin (n + 3) → ℝ)), IsProbVec r :=
    fun r hr => hr.1
  rw [raceTable_eq_sharedNoiseTable p q hp hq _ _ (draw_respects p) (draw_respects q)]
  exact (longListsComeClose k hh).2 hp hq pos pos' gp gq fib draw_measurableFibres cal
    (draw_isCalibratedOn.mono laws) stab (isStableOn_draw laws)

end WhichStep.Replay
