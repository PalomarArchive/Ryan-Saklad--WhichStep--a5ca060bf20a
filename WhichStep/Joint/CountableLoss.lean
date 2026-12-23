module

public import WhichStep.Joint.CountableChain
public import WhichStep.Joint.CountableSampler
public import WhichStep.Joint.NessRate

/-! # How a value below one is lost

A state of the auxiliary experiment is losing if its value falls short of one by
a fixed amount for every step left. One natural answer can keep every losing
budget losing at once, because the value rises with the budget.

* `spoiled_play` rules out a winning play from a losing state when the table
  always gives such answers.
* `failing_sampler` constructs a sampler with independent steps and gives a lower
  bound on the conditional probability that no subset passes within the budget.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Replay

variable {V : Type} {T : ℕ} {K : TokenKernel V} {s : Fin T → V} {g : List V → Bool}
  {D : Finset (Fin T)} {η : ℝ} {n j k : ℕ} {h : List V}

/-- With `n` steps left the value is below one, and it misses one by at least `n * η`. -/
def Losing (K : TokenKernel V) (s : Fin T → V) (g : List V → Bool) (D : Finset (Fin T)) (η : ℝ)
    (n : ℕ) (h : List V) (j : ℕ) : Prop :=
  bestChance K s g D n h j < 1 ∧ bestChance K s g D n h j ≤ 1 - n * η

/-- An answer that agrees with the run and keeps every losing budget up to `k` losing. -/
def Spoils (K : TokenKernel V) (s : Fin T → V) (g : List V → Bool) (D : Finset (Fin T)) (η : ℝ)
    (k : ℕ) (h : List V) (a : V) : Prop :=
  (∀ i, h = before [] s i → a = s i) ∧
    ∀ j ≤ k, Losing K s g D η (T - h.length) h j →
      Losing K s g D η (T - (h.length + 1)) (h ++ [a]) j

/-- A smaller value with one step less is losing. -/
theorem Losing.child (lose : Losing K s g D η (n + 1) h j) (nonneg : 0 ≤ η) {h' : List V}
    {j' : ℕ} (le : bestChance K s g D n h' j' ≤ bestChance K s g D (n + 1) h j) :
    Losing K s g D η n h' j' := by
  refine ⟨le.trans_lt lose.1, (le.trans lose.2).trans ?_⟩
  push_cast
  linarith

/-- **A table of spoiling answers has no winning play.** -/
theorem spoiled_play [Inhabited V] (hK : CountableRows K) (nonneg : 0 ≤ η) {u : List V → V}
    (spoils : ∀ h : List V, h.length < T → Spoils K s g D η k h (u h)) :
    ∀ (n : ℕ) (h : List V) (j : ℕ), h.length + n = T → j ≤ k → Losing K s g D η n h j →
      ¬ Play u s g D n h j := by
  classical
  intro n
  induction n with
  | zero =>
    intro h j _ _ lose win
    have one : bestChance K s g D 0 h j = 1 := by
      rw [bestChance, ite_eq_left (show g h = true from win)]
    exact lose.1.ne one
  | succ n ih =>
    rintro h j len le lose ⟨i, hi, hold | ⟨mem, paid, a, edit⟩ | natural⟩
    · exact ih _ j (by simp; omega) le (lose.child nonneg (hold_le hi)) hold
    · exact ih _ (j - 1) (by simp; omega) ((Nat.sub_le j 1).trans le)
        (lose.child nonneg (edit_le hK hi mem paid a)) edit
    · have pass := (spoils h (by omega)).2 j le
      rw [show T - h.length = n + 1 by omega, show T - (h.length + 1) = n by omega] at pass
      exact ih _ j (by simp; omega) le (pass lose) natural

/-! ### The probability of a spoiling answer -/

/-- The mass of a set of tokens. -/
private theorem summable_part (hK : CountableRows K) (h : List V) (A : V → Prop)
    [DecidablePred A] : Summable fun a => if A a then K h a else 0 := by
  refine (hK.summable h).of_nonneg_of_le (fun a => ?_) fun a => ?_
  · split_ifs
    exacts [hK.nonneg h a, le_rfl]
  · split_ifs
    exacts [le_rfl, hK.nonneg h a]

/-- A larger set of tokens has larger mass. -/
private theorem part_mono (hK : CountableRows K) (h : List V) {A B : V → Prop}
    [DecidablePred A] [DecidablePred B] (sub : ∀ a, A a → B a) :
    ∑' a, (if A a then K h a else 0) ≤ ∑' a, if B a then K h a else 0 := by
  refine (summable_part hK h A).tsum_le_tsum (fun a => ?_) (summable_part hK h B)
  by_cases ha : A a
  · rw [ite_eq_left ha, ite_eq_left (sub a ha)]
  · rw [ite_eq_right ha]
    split_ifs
    exacts [hK.nonneg h a, le_rfl]

/-- No token has probability above one. -/
theorem CountableRows.le_one (hK : CountableRows K) (h : List V) (a : V) : K h a ≤ 1 :=
  le_hasSum (hK.total h) a fun b _ => hK.nonneg h b

/-- The recorded token spoils at its own prefix. -/
theorem spoils_recorded (nonneg : 0 ≤ η) (i : Fin T) :
    Spoils K s g D η k (before [] s i) (s i) := by
  refine ⟨fun j eq => by rw [before_step eq], fun j _ lose => ?_⟩
  have len := length_before_nil s i
  have lt := i.isLt
  rw [len] at lose ⊢
  obtain ⟨n, hn⟩ : ∃ n, T - i.val = n + 1 := ⟨T - i.val - 1, by omega⟩
  rw [hn] at lose
  rw [show T - (i.val + 1) = n by omega]
  exact lose.child nonneg (hold_le len)

open Classical in
/-- **Spoiling answers off the run have at least the mass `η`.** For the largest losing budget
the mean is at most `1 - (n + 1) * η`. So the children with value below `1 - n * η` have mass at
least `η`. They are losing for every smaller budget as well. -/
theorem atomic_spoiling_mass [Inhabited V] (hK : CountableRows K) (pos : 0 < η)
    (small : T * η ≤ 1) (lt : h.length < T) (off : ∀ i, h ≠ before [] s i) :
    η ≤ ∑' a, if Spoils K s g D η k h a then K h a else 0 := by
  have T_pos : (1 : ℝ) ≤ T := by exact_mod_cast (Nat.zero_le _).trans_lt lt
  have η_le : η ≤ 1 := by nlinarith
  obtain ⟨n, hn⟩ : ∃ n, T - h.length = n + 1 := ⟨T - h.length - 1, by omega⟩
  have hn' : T - (h.length + 1) = n := by omega
  let i : Fin T := ⟨h.length, lt⟩
  have hi : h.length = i.val := rfl
  by_cases some_losing : ∃ j ≤ k, Losing K s g D η (n + 1) h j
  · -- the largest losing budget
    obtain ⟨j, ⟨le, lose⟩, top⟩ : ∃ j, (j ≤ k ∧ Losing K s g D η (n + 1) h j) ∧
        ∀ j' ≤ k, Losing K s g D η (n + 1) h j' → j' ≤ j := by
      let budgets := (Finset.range (k + 1)).filter (Losing K s g D η (n + 1) h)
      have nonempty : budgets.Nonempty := by
        obtain ⟨j, le, lose⟩ := some_losing
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le le), lose⟩⟩
      refine ⟨budgets.max' nonempty, ?_, fun j' le lose => budgets.le_max' j' ?_⟩
      · have mem := Finset.mem_filter.mp (budgets.max'_mem nonempty)
        exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp mem.1), mem.2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le le), lose⟩
    let v : V → ℝ := fun a => bestChance K s g D n (h ++ [a]) j
    let c : ℝ := 1 - n * η
    have c_nonneg : 0 ≤ c := by
      have : (n : ℝ) ≤ T := by exact_mod_cast (by omega : n ≤ T)
      have := mul_le_mul_of_nonneg_right this pos.le
      linarith
    have c_le : c ≤ 1 := by
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) pos.le
      linarith
    -- children with a value below `c` are losing for all losing budgets
    have sub (a : V) (low : v a < c) : Spoils K s g D η k h a := by
      refine ⟨fun i eq => (off i eq).elim, fun j' le' lose' => ?_⟩
      rw [hn] at lose'
      rw [hn']
      have mono := bestChance_mono hK s g D n (h ++ [a]) (top j' le' lose')
      exact ⟨(mono.trans_lt low).trans_le c_le, mono.trans low.le⟩
    refine le_trans ?_ (part_mono hK h sub)
    -- Markov's inequality for the mean
    let G := ∑' a, if v a < c then K h a else 0
    have G_nonneg : 0 ≤ G := tsum_nonneg fun a => by
      split_ifs
      exacts [hK.nonneg h a, le_rfl]
    have mean : c * (1 - G) ≤ ∑' a, K h a * v a := by
      have left : HasSum (fun a => c * (K h a - if v a < c then K h a else 0)) (c * (1 - G)) :=
        ((hK.total h).sub (summable_part hK h fun a => v a < c).hasSum).mul_left c
      refine hasSum_le (fun a => ?_) left (summable_children hK s g D n h j).hasSum
      by_cases low : v a < c
      · rw [ite_eq_left low, sub_self, mul_zero]
        exact mul_nonneg (hK.nonneg h a) (bestChance_mem hK s g D n _ j).1
      · rw [ite_eq_right low, sub_zero, mul_comm]
        exact mul_le_mul_of_nonneg_left (not_lt.mp low) (hK.nonneg h a)
    have value := (mean_le (K := K) (s := s) (g := g) (D := D) (n := n) (k := j) hi).trans lose.2
    rw [pinnedRow_of_ne (off i)] at value
    push_cast at value
    have total : c * (1 - G) ≤ c - η := by
      refine (mean.trans value).trans (le_of_eq ?_)
      ring
    nlinarith [mul_le_of_le_one_left G_nonneg c_le]
  · -- no budget is losing, so every answer spoils
    have all (a : V) : Spoils K s g D η k h a :=
      ⟨fun i eq => (off i eq).elim, fun j le lose => (some_losing ⟨j, le, hn ▸ lose⟩).elim⟩
    simp only [all, ite_true, (hK.total h).tsum_eq]
    exact η_le

/-! ### The sampler that puts spoiling answers first -/

/-- **A sampler that fails with the stated probability.** If the value misses one by `δ > 0`, a
sampler with independent steps has no passing subset within the budget with conditional
probability at least the product of `min 1 (δ / (T * α r))` over the steps. -/
theorem atomic_failing_sampler [Inhabited V] (hK : CountableRows K) (obs : Observed K s)
    (fail : g (List.ofFn s) = false) (D : Finset (Fin T)) (k : ℕ) {δ : ℝ}
    (gap : δ = 1 - bestChance K s g D T [] k) (pos : 0 < δ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (f : List V → Ω → V),
      IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧
        ∃ A : Set (Fin T → Ω), MeasurableSet A ∧
          A ⊆ {w | rollout f [] T w = s} ∩ {w | ¬ Within g D k (response f w)} ∧
          ∏ r : Fin T, min 1 (δ / (T * K (before [] s r) (s r))) ≤
          (ProbabilityTheory.cond (tapeLaw μ T) {w | rollout f [] T w = s}).real A := by
  classical
  let η := δ / T
  let α : Fin T → ℝ := fun i => K (before [] s i) (s i)
  let β : ℕ → ℝ := fun m => if lt : m < T then min (α ⟨m, lt⟩) η else 1
  have δ_le : δ ≤ 1 := by
    have := (bestChance_mem hK s g D T [] k).1
    linarith
  have η_nonneg : 0 ≤ η := div_nonneg pos.le (Nat.cast_nonneg T)
  have η_pos (i : Fin T) : 0 < η := div_pos pos (by exact_mod_cast i.pos)
  have T_mul (i : Fin T) : T * η = δ :=
    mul_div_cancel₀ _ (by exact_mod_cast i.pos.ne')
  have β_at (i : Fin T) : β i.val = min (α i) η := dite_eq_left i.isLt
  have β_pos (m : ℕ) : 0 < β m := by
    by_cases lt : m < T
    · rw [β_at ⟨m, lt⟩]
      exact lt_min (obs _) (η_pos ⟨m, lt⟩)
    · rw [show β m = 1 from dite_eq_right lt]
      exact zero_lt_one
  have β_le (m : ℕ) : β m ≤ 1 := by
    by_cases lt : m < T
    · rw [β_at ⟨m, lt⟩]
      exact (min_le_left _ _).trans (hK.le_one _ _)
    · exact (dite_eq_right lt).le
  have mass (h : List V) (lt : h.length < T) :
      β h.length ≤ ∑' a, if Spoils K s g D η k h a then K h a else 0 := by
    rw [β_at ⟨h.length, lt⟩]
    by_cases fact : ∃ i, h = before [] s i
    · obtain ⟨i, rfl⟩ := fact
      have same : (⟨(before [] s i).length, lt⟩ : Fin T) = i := Fin.ext (length_before_nil s i)
      rw [same]
      refine (min_le_left _ _).trans ?_
      have single := (summable_part hK (before [] s i)
        fun a => Spoils K s g D η k (before [] s i) a).le_tsum (s i) fun a _ => by
          split_ifs
          exacts [hK.nonneg _ a, le_rfl]
      rwa [ite_eq_left (spoils_recorded η_nonneg i)] at single
    · exact (min_le_right _ _).trans (atomic_spoiling_mass hK (η_pos ⟨h.length, lt⟩)
        ((T_mul ⟨h.length, lt⟩).le.trans δ_le) lt (not_exists.mp fact))
  obtain ⟨Ω, _, μ, f, E, prob, hf, size, meas, inside⟩ :=
    atomic_front_sampler hK T (fun h a => Spoils K s g D η k h a) β_pos β_le mass
  refine ⟨Ω, _, μ, f, prob, hf, ?_⟩
  -- one box of noises lies in the run and leaves no passing subset
  let box : Set (Fin T → Ω) := Set.univ.pi fun i => E i.val
  have sub : box ⊆ {w | rollout f [] T w = s} ∩ {w | ¬ Within g D k (response f w)} := by
    intro w hw
    have spoils (h : List V) (lt : h.length < T) : Spoils K s g D η k h (response f w h) := by
      rw [response, dite_eq_left lt]
      exact inside h lt _ (hw ⟨h.length, lt⟩ (Set.mem_univ _))
    have run : rollout f [] T w = s := by
      refine (rollout_eq_iff _ _ _ _ _).mpr fun i => ?_
      rw [← response_at (f := f) w s i]
      exact (spoils _ ((length_before_nil s i).trans_lt i.isLt)).1 i rfl
    refine ⟨run, fun within => ?_⟩
    have root : Losing K s g D η T [] k := by
      refine ⟨by linarith, ?_⟩
      rcases Nat.eq_zero_or_pos T with rfl | T_pos
      · simpa using (bestChance_mem hK s g D 0 [] k).2
      · rw [T_mul ⟨0, T_pos⟩]
        linarith
    exact spoiled_play hK η_nonneg spoils T [] k (Nat.zero_add T) le_rfl root
      ((play_of_run run fail D k).mpr within)
  refine ⟨box, MeasurableSet.pi Set.countable_univ fun i _ => meas _, sub, ?_⟩
  have below : ∏ i : Fin T, min (α i) η ≤
      (tapeLaw μ T).real ({w | rollout f [] T w = s} ∩ box) := by
    rw [Set.inter_eq_self_of_subset_right (sub.trans Set.inter_subset_left), tape_box]
    exact le_of_eq (Finset.prod_congr rfl fun i _ => by rw [size, β_at])
  rw [measureReal_cond_eq_div _ (measurableFibres_rollout f hf.fibres [] T s),
    run_probability hf s, le_div_iff₀ (Finset.prod_pos fun i _ => obs i),
    ← Finset.prod_mul_distrib]
  refine le_trans (le_of_eq (Finset.prod_congr rfl fun i _ => ?_)) below
  have α_pos : 0 < α i := obs i
  change min 1 (δ / (T * α i)) * α i = min (α i) (δ / T)
  rw [min_mul_of_nonneg _ _ α_pos.le, one_mul, ← div_div, div_mul_cancel₀ _ α_pos.ne']

/-- **A sampler that fails with the stated probability.** If the value misses one by `δ > 0`, a
sampler with independent steps has no passing subset within the budget with conditional
probability at least the product of `min 1 (δ / (T * α r))` over the steps. -/
theorem failing_sampler [Countable V] [Inhabited V] (hK : CountableRows K) (obs : Observed K s)
    (fail : g (List.ofFn s) = false) (D : Finset (Fin T)) (k : ℕ) {δ : ℝ}
    (gap : δ = 1 - bestChance K s g D T [] k) (pos : 0 < δ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (f : List V → Ω → V),
      IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧
        ∏ r : Fin T, min 1 (δ / (T * K (before [] s r) (s r))) ≤
          onRun μ f s fun u => ¬ Within g D k u := by
  obtain ⟨Ω, _, μ, f, prob, hf, A, _, sub, lower⟩ :=
    atomic_failing_sampler hK obs fail D k gap pos
  exact ⟨Ω, _, μ, f, prob, hf, lower.trans (measureReal_mono (sub.trans Set.inter_subset_right))⟩

end WhichStep.Joint
