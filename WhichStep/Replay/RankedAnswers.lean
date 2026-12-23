module

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Fin.Tuple.Sort
public import WhichStep.Basic.Bounds

/-! # Answers that list the tokens by a score

An answer reads one uniform number and returns a token with a given law. This file is about
answers that list the tokens by a score, best first (`Ranks`).

* `exists_ranks`: every law has such an answer for every score.
* `Ranks.le_of_tails`: if one law reaches every level of its score at least as often as another
  law, then its answer has the higher score for every number.
* `ranked_mean_le`: take a function of two tokens that depends only on their scores and has
  decreasing differences in them. Two such answers that read the same number have the smallest
  mean of this function among all joint laws of the two tokens.
* `exists_part_of_answer`: an answer that reads only an interval of the numbers draws from a part
  of its law. For the first numbers this is the part with the highest scores, for the last numbers
  the part with the lowest.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Bounds (nominal_mem_envelope rowEnvelope)
open Basic.Combinatorics (IsSupermodularFun)
open Basic.Decision (expectation integrable_comp_of_measurableFibres integral_comp_eq_sum_fibres)
open Basic.Probability (IsCoupling IsProbVec eventMass eventMass_def
  expectation_comp_le_of_monovaryOn isSupermodularFun_prod_iff pushMass pushMass_comp)
open Basic.Sampling (IsCalibrated MeasurableFibres ae_mem_Ico_uniformRank cumulative_eq_eventMass
  inverseCDF inverseCDF_law inverseCDF_measurableFibres inverseCDF_val_lt_iff
  measureReal_mem_eq_eventMass sharedNoiseTable uniformRank)

universe u

variable {V : Type u} [Fintype V]

/-! ### Two answers that read one uniform number -/

section Shared

variable {e e' : ℝ → V} {p q : V → ℝ}

omit [Fintype V] in
private theorem fibres_pair (fibres : MeasurableFibres e) (fibres' : MeasurableFibres e') :
    MeasurableFibres fun u => (e u, e' u) := by
  rintro ⟨b, b'⟩
  have eq : {u | (e u, e' u) = (b, b')} = {u | e u = b} ∩ {u | e' u = b'} := by
    ext u
    simp [Prod.ext_iff]
  rw [eq]
  exact (fibres b).inter (fibres' b')

/-- The mean of a function of two answers that read one uniform number is the integral over this
number. -/
theorem shared_mean_eq_integral (fibres : MeasurableFibres e) (fibres' : MeasurableFibres e')
    (F : V → V → ℝ) : ∑ b, ∑ b', sharedNoiseTable uniformRank e e' b b' * F b b' =
      ∫ u, F (e u) (e' u) ∂uniformRank := by
  rw [integral_comp_eq_sum_fibres (fibres_pair fibres fibres') fun z : V × V => F z.1 z.2,
    Fintype.sum_prod_type]
  simp [sharedNoiseTable, Prod.ext_iff]

/-- A function of two answers that read one uniform number is integrable. -/
theorem integrable_shared (fibres : MeasurableFibres e) (fibres' : MeasurableFibres e')
    (F : V → V → ℝ) : Integrable (fun u => F (e u) (e' u)) uniformRank :=
  integrable_comp_of_measurableFibres (fibres_pair fibres fibres') fun z : V × V => F z.1 z.2

/-- Almost every number gives a token of positive probability. -/
theorem ae_ne_zero_of_isCalibrated (law : IsCalibrated uniformRank e p) :
    ∀ᵐ u ∂uniformRank, p (e u) ≠ 0 := by
  have null (b : V) : ∀ᵐ u ∂uniformRank, p b = 0 → e u ≠ b := by
    by_cases hb : p b = 0
    · have zero : uniformRank.real {u | e u = b} = 0 := (law b).trans hb
      rw [measureReal_eq_zero_iff] at zero
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp zero] with u hu _ eq
      exact hu eq
    · exact Filter.Eventually.of_forall fun u h => (hb h).elim
  filter_upwards [ae_all_iff.mpr null] with u hu zero
  exact hu _ zero rfl

omit [Fintype V] in
/-- Two tokens that occur together occur for a number in `[0, 1)`. -/
private theorem exists_of_shared_ne_zero {b b' : V}
    (ne : sharedNoiseTable uniformRank e e' b b' ≠ 0) :
    ∃ u ∈ Ico (0 : ℝ) 1, e u = b ∧ e' u = b' := by
  by_contra none
  push Not at none
  refine ne ((measureReal_congr (t := ∅) ?_).trans measureReal_empty)
  filter_upwards [ae_mem_Ico_uniformRank] with u hu
  exact ⟨fun h => (none u hu h.1 h.2).elim, fun h => h.elim⟩

private theorem pushMass_fst_comp {A : Type*} [LinearOrder A] {J : V → V → ℝ}
    (hJ : IsCoupling p q J) (f : V → A) :
    pushMass (f ∘ Prod.fst) (Function.uncurry J) = pushMass f p := by
  classical
  rw [← pushMass_comp, hJ.pushMass_fst]

private theorem pushMass_snd_comp {A : Type*} [LinearOrder A] {J : V → V → ℝ}
    (hJ : IsCoupling p q J) (f : V → A) :
    pushMass (f ∘ Prod.snd) (Function.uncurry J) = pushMass f q := by
  classical
  rw [← pushMass_comp, hJ.pushMass_snd]

/-- **Rearrangement for two scores.** Two answers with the laws `p` and `q` read one uniform
number, and their scores `x` and `y` fall as the number grows. The value `F` of a pair of tokens
depends only on the two scores and has decreasing differences in them. Then among all joint laws
of `p` and `q` this pair of answers has the smallest mean of `F`. Tokens of probability zero do
not matter. -/
theorem ranked_mean_le {x y : V → ℝ} (fibres : MeasurableFibres e)
    (law : IsCalibrated uniformRank e p) (anti : AntitoneOn (fun u => x (e u)) (Ico 0 1))
    (fibres' : MeasurableFibres e') (law' : IsCalibrated uniformRank e' q)
    (anti' : AntitoneOn (fun u => y (e' u)) (Ico 0 1)) {F : V → V → ℝ}
    (tie : ∀ b c b', p b ≠ 0 → p c ≠ 0 → q b' ≠ 0 → x b = x c → F b b' = F c b')
    (tie' : ∀ b b' c', p b ≠ 0 → q b' ≠ 0 → q c' ≠ 0 → y b' = y c' → F b b' = F b c')
    (cross : ∀ b c b' c', p b ≠ 0 → p c ≠ 0 → q b' ≠ 0 → q c' ≠ 0 → x b ≤ x c → y b' ≤ y c' →
      F b b' + F c c' ≤ F b c' + F c b') {J : V → V → ℝ} (hJ : IsCoupling p q J) :
    ∑ b, ∑ b', sharedNoiseTable uniformRank e e' b b' * F b b' ≤ ∑ b, ∑ b', J b b' * F b b' := by
  classical
  obtain ⟨b₀, hb₀⟩ := (law.isProbVec fibres).exists_pos
  obtain ⟨c₀, hc₀⟩ := (law'.isProbVec fibres').exists_pos
  -- a token of probability zero is read as a possible token
  let ρ (b : V) : V := if p b = 0 then b₀ else b
  let ρ' (b : V) : V := if q b = 0 then c₀ else b
  have possible (b : V) : p (ρ b) ≠ 0 := by
    by_cases h : p b = 0
    · simp only [ρ, h, ite_true]
      exact hb₀.ne'
    · simp only [ρ, h, ite_false]
      exact h
  have possible' (b : V) : q (ρ' b) ≠ 0 := by
    by_cases h : q b = 0
    · simp only [ρ', h, ite_true]
      exact hc₀.ne'
    · simp only [ρ', h, ite_false]
      exact h
  have own {b : V} (hb : p b ≠ 0) : ρ b = b := ite_eq_right hb
  have own' {b : V} (hb : q b ≠ 0) : ρ' b = b := ite_eq_right hb
  -- the value as a function of the two scores
  let φ : range (x ∘ ρ) × range (y ∘ ρ') → ℝ := fun z =>
    -F (ρ (rangeSplitting (x ∘ ρ) z.1)) (ρ' (rangeSplitting (y ∘ ρ') z.2))
  have score (s : range (x ∘ ρ)) : x (ρ (rangeSplitting (x ∘ ρ) s)) = s :=
    apply_rangeSplitting (x ∘ ρ) s
  have score' (s : range (y ∘ ρ')) : y (ρ' (rangeSplitting (y ∘ ρ') s)) = s :=
    apply_rangeSplitting (y ∘ ρ') s
  have super : IsSupermodularFun φ := isSupermodularFun_prod_iff.mpr fun s t hst s' t' hst' => by
    have key := cross _ _ _ _ (possible (rangeSplitting (x ∘ ρ) s))
      (possible (rangeSplitting (x ∘ ρ) t)) (possible' (rangeSplitting (y ∘ ρ') s'))
      (possible' (rangeSplitting (y ∘ ρ') t')) (by rw [score, score]; exact hst)
      (by rw [score', score']; exact hst')
    simp only [φ]
    linarith
  have read {b b' : V} (hb : p b ≠ 0) (hb' : q b' ≠ 0) :
      φ (rangeFactorization (x ∘ ρ) b, rangeFactorization (y ∘ ρ') b') = -F b b' := by
    refine congrArg Neg.neg ((tie _ b _ (possible _) hb (possible' _) ?_).trans
      (tie' b _ b' hb (possible' _) hb' ?_))
    · rw [score]
      exact congrArg x (own hb)
    · rw [score']
      exact congrArg y (own' hb')
  have mean {L : V → V → ℝ} (hL : IsCoupling p q L) :
      expectation (Function.uncurry L) (fun z => φ (rangeFactorization (x ∘ ρ) z.1,
        rangeFactorization (y ∘ ρ') z.2)) = -∑ b, ∑ b', L b b' * F b b' := by
    simp only [expectation, Fintype.sum_prod_type, Function.uncurry_apply_pair,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    by_cases hb : p b = 0
    · rw [hL.eq_zero_of_left_eq_zero hb b']
      simp
    · by_cases hb' : q b' = 0
      · rw [hL.eq_zero_of_right_eq_zero hb' b]
        simp
      · rw [read hb hb', mul_neg]
  have shared := law.isCoupling law' fibres fibres'
  have key := expectation_comp_le_of_monovaryOn (w := Function.uncurry J)
    (w' := Function.uncurry (sharedNoiseTable uniformRank e e'))
    (f := rangeFactorization (x ∘ ρ) ∘ Prod.fst) (g := rangeFactorization (y ∘ ρ') ∘ Prod.snd)
    (f' := rangeFactorization (x ∘ ρ) ∘ Prod.fst) (g' := rangeFactorization (y ∘ ρ') ∘ Prod.snd)
    (fun z => hJ.nonneg z.1 z.2)
    ((pushMass_fst_comp hJ _).trans (pushMass_fst_comp shared _).symm)
    ((pushMass_snd_comp hJ _).trans (pushMass_snd_comp shared _).symm)
    (fun z hz k hk lt => by
      obtain ⟨u, hu, eu, eu'⟩ := exists_of_shared_ne_zero hz
      obtain ⟨w, hw, ew, ew'⟩ := exists_of_shared_ne_zero hk
      have possibleL (z : V × V) (hz : Function.uncurry (sharedNoiseTable uniformRank e e') z ≠ 0) :
          p z.1 ≠ 0 ∧ q z.2 ≠ 0 :=
        ⟨fun h => hz (shared.eq_zero_of_left_eq_zero h z.2),
          fun h => hz (shared.eq_zero_of_right_eq_zero h z.1)⟩
      have lt' : y (ρ' z.2) < y (ρ' k.2) := lt
      rw [own' (possibleL z hz).2, own' (possibleL k hk).2, ← eu', ← ew'] at lt'
      have order : w ≤ u := le_of_not_ge fun h => absurd (anti' hu hw h) (not_le.mpr lt')
      have goal : x (ρ z.1) ≤ x (ρ k.1) := by
        rw [own (possibleL z hz).1, own (possibleL k hk).1, ← eu, ← ew]
        exact anti hw hu order
      exact goal) super
  have left := mean hJ
  have right := mean shared
  simp only [Function.comp_apply] at key
  rw [left, right] at key
  linarith

end Shared

/-! ### Answers that list the tokens by a score -/

/-- The answer `e` reads one uniform number, has the law `p`, and lists the tokens by the score
`x`, best first: a level `z` of the score is reached exactly for the numbers below the chance of
reaching it. -/
structure Ranks (x p : V → ℝ) (e : ℝ → V) : Prop where
  /-- The answer is measurable in the uniform number. -/
  fibres : MeasurableFibres e
  /-- The answer has the law `p`. -/
  law : IsCalibrated uniformRank e p
  /-- The level `z` is reached exactly for the numbers below its chance. -/
  reach : ∀ u ∈ Ico (0 : ℝ) 1, ∀ z, z ≤ x (e u) ↔ u < eventMass p {b | z ≤ x b}

section Ranks

variable {x y p q : V → ℝ} {e e' : ℝ → V}

/-- Every probability vector is the law of an answer that lists the tokens by a given score. -/
theorem exists_ranks (hp : IsProbVec p) (x : V → ℝ) : ∃ e, Ranks x p e := by
  classical
  have hV : Nonempty V := hp.nonempty
  let σ : Fin (Fintype.card V - 1 + 1) ≃ V :=
    (finCongr (Nat.sub_add_cancel Fintype.card_pos)).trans (Fintype.equivFin V).symm
  let τ : Fin (Fintype.card V - 1 + 1) ≃ V := (Tuple.sortDesc (x ∘ σ)).trans σ
  have anti : Antitone (x ∘ τ) := Tuple.antitone_sortDesc (x ∘ σ)
  have hq : IsProbVec (p ∘ τ) := hp.comp_equiv τ
  have fibre (b : V) : {z | τ (inverseCDF (p ∘ τ) z) = b} =
      {z | inverseCDF (p ∘ τ) z = τ.symm b} := by
    ext z
    exact τ.eq_symm_apply.symm
  refine ⟨fun z => τ (inverseCDF (p ∘ τ) z), fun b => ?_, fun b => ?_, fun u hu z => ?_⟩
  · rw [fibre]
    exact inverseCDF_measurableFibres _ hq.nonneg _
  · rw [fibre, inverseCDF_law _ hq]
    simp
  · -- the tokens that reach the level `z` come first
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ i, z ≤ x (τ i) ↔ i.val < k := by
      by_cases all : ∀ i, z ≤ x (τ i)
      · exact ⟨_, fun i => ⟨fun _ => i.isLt, fun _ => all i⟩⟩
      · obtain ⟨i₀, low, least⟩ := WellFounded.has_min
          (wellFounded_lt (α := Fin (Fintype.card V - 1 + 1))) {i | ¬ z ≤ x (τ i)}
          (not_forall.mp all)
        refine ⟨i₀.val, fun i => ⟨fun h => ?_, fun h => ?_⟩⟩
        · by_contra far
          exact low (h.trans (anti (show i₀ ≤ i from not_lt.mp far)))
        · by_contra out
          exact least i out h
    rw [hk, inverseCDF_val_lt_iff _ hq hu, cumulative_eq_eventMass, eventMass_def, eventMass_def,
      ← Equiv.sum_comp τ]
    simp only [mem_ofPred_eq, hk, Function.comp_apply]

/-- The score falls as the number grows. -/
theorem Ranks.anti (he : Ranks x p e) : AntitoneOn (fun u => x (e u)) (Ico 0 1) :=
  fun u hu w hw le => (he.reach u hu _).mpr (le.trans_lt ((he.reach w hw _).mp le_rfl))

/-- **More likely at every level means better for every number.** If the law `q` reaches every
level of the score `y` with at least the chance with which `p` reaches this level of `x`, then the
answer for `q` has at least the score of the answer for `p`. -/
theorem Ranks.le_of_tails (he : Ranks x p e) (he' : Ranks y q e')
    (tails : ∀ z, eventMass p {b | z ≤ x b} ≤ eventMass q {b | z ≤ y b}) {u : ℝ}
    (hu : u ∈ Ico (0 : ℝ) 1) : x (e u) ≤ y (e' u) :=
  (he'.reach u hu _).mpr (((he.reach u hu _).mp le_rfl).trans_le (tails _))

/-- The chances of the levels are ordered in the other direction for the negative scores. -/
theorem tails_neg (hp : IsProbVec p) (hq : IsProbVec q)
    (tails : ∀ z, eventMass p {b | z ≤ x b} ≤ eventMass q {b | z ≤ y b}) (z : ℝ) :
    eventMass q {b | z ≤ -y b} ≤ eventMass p {b | z ≤ -x b} := by
  obtain ⟨e, he⟩ := exists_ranks hp x
  obtain ⟨e', he'⟩ := exists_ranks hq y
  have left := measureReal_mem_eq_eventMass uniformRank he.fibres {b | z ≤ -x b}
  have right := measureReal_mem_eq_eventMass uniformRank he'.fibres {b | z ≤ -y b}
  rw [show (fun b => uniformRank.real {u | e u = b}) = p from funext he.law] at left
  rw [show (fun b => uniformRank.real {u | e' u = b}) = q from funext he'.law] at right
  rw [← left, ← right]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_mem_Ico_uniformRank] with u hu h
  exact le_trans h (neg_le_neg (he.le_of_tails he' tails hu))

end Ranks

/-! ### Parts of a law -/

section Parts

variable {p r : V → ℝ} {e : ℝ → V} {α : ℝ}

/-- The only part of a law with mass `1` is the law itself. -/
theorem rowEnvelope_one (hp : IsProbVec p) : rowEnvelope p 1 = {p} := by
  ext r
  constructor
  · intro hr
    have le (b : V) (_ : b ∈ Finset.univ) : r b ≤ p b := by simpa using (hr.1 b).2
    have eq := (Finset.sum_eq_sum_iff_of_le le).mp (hr.2.trans hp.sum_eq_one.symm)
    exact funext fun b => eq b (Finset.mem_univ b)
  · rintro rfl
    exact nominal_mem_envelope _ hp one_pos le_rfl

/-- A part of a law of mass `α` gives every event at most its chance divided by `α`. -/
theorem eventMass_le_div_of_mem_rowEnvelope (hr : r ∈ rowEnvelope p α) (A : Set V) :
    eventMass r A ≤ eventMass p A / α := by
  classical
  rw [eventMass_def, eventMass_def, Finset.sum_div]
  refine Finset.sum_le_sum fun b _ => ?_
  split
  · exact (hr.1 b).2
  · simp

omit [Fintype V] in
/-- An answer that reads only the numbers from `s` to `s + α` is measurable, and it gives every
token at most its chance divided by `α`. -/
private theorem part_of_answer (fibres : MeasurableFibres e) {s : ℝ} (pos : 0 < α) (hs : 0 ≤ s)
    (hs' : s + α ≤ 1) : MeasurableFibres (fun u => e (s + α * u)) ∧
      ∀ b, uniformRank.real {u | e (s + α * u) = b} ≤ uniformRank.real {u | e u = b} / α := by
  have affine : Measurable fun u : ℝ => s + α * u := by fun_prop
  refine ⟨fun b => affine (fibres b), fun b => ?_⟩
  have scale : volume ((fun u : ℝ => s + α * u) ⁻¹' ({u | e u = b} ∩ Ico 0 1)) =
      ENNReal.ofReal α⁻¹ * volume ({u | e u = b} ∩ Ico (0 : ℝ) 1) := by
    have split : (fun u : ℝ => s + α * u) ⁻¹' ({u | e u = b} ∩ Ico 0 1) =
        (α * ·) ⁻¹' ((s + ·) ⁻¹' ({u | e u = b} ∩ Ico 0 1)) := rfl
    rw [split, Real.volume_preimage_mul_left pos.ne', measure_preimage_add,
      abs_of_pos (inv_pos.mpr pos)]
  have finite : volume ({u | e u = b} ∩ Ico (0 : ℝ) 1) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt (by simp)).ne
  rw [uniformRank, measureReal_restrict_apply
      (show MeasurableSet {u | e (s + α * u) = b} from affine (fibres b)),
    measureReal_restrict_apply (fibres b), measureReal_def, measureReal_def, div_eq_inv_mul,
    ← ENNReal.toReal_ofReal (inv_pos.mpr pos).le, ← ENNReal.toReal_mul, ← scale]
  refine ENNReal.toReal_mono ?_ (measure_mono fun u hu => ⟨hu.1, ?_, ?_⟩)
  · rw [scale]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top finite
  · have := mul_nonneg pos.le hu.2.1
    linarith
  · have := mul_lt_mul_of_pos_left hu.2.2 pos
    linarith

/-- An answer that reads only the numbers from `s` to `s + α` draws from a part of the law of mass
`α`. -/
theorem exists_part_of_answer (fibres : MeasurableFibres e) (law : IsCalibrated uniformRank e p)
    {s : ℝ} (pos : 0 < α) (hs : 0 ≤ s) (hs' : s + α ≤ 1) :
    MeasurableFibres (fun u => e (s + α * u)) ∧
      ∃ r ∈ rowEnvelope p α, IsCalibrated uniformRank (fun u => e (s + α * u)) r := by
  obtain ⟨fibres', le⟩ := part_of_answer fibres pos hs hs'
  have prob := IsCalibrated.isProbVec (μ := uniformRank) fibres' fun b => rfl
  exact ⟨fibres', _, ⟨fun b => ⟨prob.nonneg b, by rw [← law b]; exact le b⟩, prob.sum_eq_one⟩,
    fun b => rfl⟩

end Parts

end WhichStep.Replay
