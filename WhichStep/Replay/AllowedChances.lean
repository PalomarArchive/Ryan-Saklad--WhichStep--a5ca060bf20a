module

public import WhichStep.Replay.AllowedChancesStatement

/-! # The finite program behind two answers

This file proves `AllowedChancesAreAProgram`. Weights on finitely many stable tables are a sampler
(`mem_allowedChances_of_plan`), and every sampler is of this kind. So the set `allowedChances` is an
interval (`ordConnected_allowedChances`), and numbers that satisfy the inequalities of the dual
program bound it (`le_of_certificate`).
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Probability (isProbVec_measureReal toMeasure toMeasure_measureReal toMeasure_real_setOf)

variable {m n : ℕ} {law : Fin m → Fin (n + 3) → ℝ} {i j : Fin m} {a b : Fin (n + 3)}

/-- Fewer laws leave more room. -/
theorem allowedChances_anti {F F' : Set (Fin (n + 3) → ℝ)} (sub : F ⊆ F') (p q : Fin (n + 3) → ℝ) :
    allowedChances F' p q a b ⊆ allowedChances F p q a b := by
  rintro x ⟨Ω, _, μ, S, prob, fib, cal, stab, eq⟩
  exact ⟨Ω, _, μ, S, prob, fib, fun r hr => cal r (sub hr),
    fun r hr s hs => stab r (sub hr) s (sub hs), eq⟩

/-- Weights on finitely many tables are a sampler: draw a table and read off its answers. -/
theorem mem_allowedChances_of_plan {E : Type} [Fintype E] {T : E → Fin m → Fin (n + 3)} {v : E → ℝ}
    (plan : IsTablePlan law T v) (i j : Fin m) (a b : Fin (n + 3)) :
    ∑ x, (if T x i = a ∧ T x j = b then v x else 0) ∈
      allowedChances (range law) (law i) (law j) a b := by
  classical
  let _ : MeasurableSpace E := ⊤
  have _ : MeasurableSingletonClass E := ⟨fun _ => trivial⟩
  let S : (Fin (n + 3) → ℝ) → E → Fin (n + 3) :=
    fun r x => if h : ∃ k, law k = r then T x h.choose else 0
  have answer (k : Fin m) {x : E} (hx : 0 < v x) : S (law k) x = T x k := by
    have h : ∃ l, law l = law k := ⟨k, rfl⟩
    have value : S (law k) x = T x h.choose := dite_eq_left h
    rw [value]
    by_contra ne
    have lt := plan.stable x hx h.choose k ne
    rw [h.choose_spec, mul_comm] at lt
    exact lt_irrefl _ lt
  have pos : ∀ᵐ x ∂toMeasure v plan.prob, 0 < v x := by
    rw [ae_iff, ← measureReal_eq_zero_iff, toMeasure_real_setOf]
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with h
    · rfl
    · exact le_antisymm (not_lt.mp h) (plan.prob.1 x)
  refine ⟨E, _, toMeasure v plan.prob, S, inferInstance, fun r a => trivial, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩ c
    have same : ∀ᵐ x ∂toMeasure v plan.prob, x ∈ {x | S (law k) x = c} ↔ x ∈ {x | T x k = c} :=
      pos.mono fun x hx => Iff.of_eq (congrArg (· = c) (answer k hx))
    rw [← plan.marginal k c, ← toMeasure_real_setOf plan.prob]
    exact measureReal_congr same
  · rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ c d ne odds
    refine measure_eq_zero_iff_ae_notMem.mpr (pos.mono fun x hx both => ?_)
    obtain ⟨hc, hd⟩ := both
    rw [answer k hx] at hc
    rw [answer l hx] at hd
    have lt := plan.stable x hx k l (by rwa [hc, hd])
    rw [hc, hd] at lt
    exact odds.not_gt lt
  · have same : ∀ᵐ x ∂toMeasure v plan.prob, x ∈ {x | S (law i) x = a ∧ S (law j) x = b} ↔
        x ∈ {x | T x i = a ∧ T x j = b} := pos.mono fun x hx => by
      refine Iff.of_eq ?_
      change (S (law i) x = a ∧ S (law j) x = b) = (T x i = a ∧ T x j = b)
      rw [answer i hx, answer j hx]
    rw [← toMeasure_real_setOf plan.prob]
    exact measureReal_congr same

theorem allowedChancesAreAProgram : AllowedChancesAreAProgram := by
  intro m n law i j a b x
  constructor
  swap
  · rintro ⟨v, plan, rfl⟩
    exact mem_allowedChances_of_plan plan i j a b
  rintro ⟨Ω, _, μ, S, prob, fib, cal, stab, rfl⟩
  let R : Ω → Fin m → Fin (n + 3) := fun ω k => S (law k) ω
  have mR : Measurable R := measurable_pi_iff.mpr fun k =>
    measurable_to_countable' fun c => fib (law k) c
  have event (P : (Fin m → Fin (n + 3)) → Prop) [DecidablePred P] :
      ∑ t, (if P t then (μ.map R).real {t} else 0) = μ.real {ω | P (R ω)} := by
    rw [← toMeasure_real_setOf (isProbVec_measureReal (μ.map R)), toMeasure_measureReal,
      map_measureReal_apply mR (toFinite _).measurableSet]
    rfl
  refine ⟨fun t => (μ.map R).real {t}, ⟨isProbVec_measureReal _, ?_, ?_⟩, ?_⟩
  · intro t pos k l ne
    by_contra! odds
    have null := stab _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ (t k) (t l) ne odds
    have zero : (μ.map R).real {t} = 0 := by
      rw [map_measureReal_apply mR (measurableSet_singleton t), measureReal_eq_zero_iff]
      refine measure_mono_null (fun ω (h : R ω = t) => ?_) null
      exact ⟨congrFun h k, congrFun h l⟩
    exact pos.ne' zero
  · intro k c
    exact (event fun t => t k = c).trans (cal _ ⟨k, rfl⟩ c)
  · exact event fun t => t i = a ∧ t j = b

/-- The probabilities that a finite list allows for two answers form an interval. -/
theorem ordConnected_allowedChances :
    OrdConnected (allowedChances (range law) (law i) (law j) a b) := by
  refine ⟨fun x hx y hy z hz => ?_⟩
  obtain ⟨v, plan, rfl⟩ := allowedChancesAreAProgram.mp hx
  obtain ⟨w, plan', rfl⟩ := allowedChancesAreAProgram.mp hy
  obtain ⟨s, t, s0, t0, one, rfl⟩ := Icc_subset_segment hz
  have split (P : (Fin m → Fin (n + 3)) → Prop) [DecidablePred P] :
      ∑ x, (if P x then s * v x + t * w x else 0) =
        s * ∑ x, (if P x then v x else 0) + t * ∑ x, (if P x then w x else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  refine allowedChancesAreAProgram.mpr ⟨fun x => s * v x + t * w x, ⟨⟨fun x => ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · exact add_nonneg (mul_nonneg s0 (plan.prob.1 x)) (mul_nonneg t0 (plan'.prob.1 x))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, plan.prob.2, plan'.prob.2,
      mul_one, mul_one, one]
  · intro x pos
    by_cases h : 0 < v x
    · exact plan.stable x h
    · refine plan'.stable x ((plan'.prob.1 x).lt_of_ne' fun h' => ?_)
      have : v x = 0 := le_antisymm (not_lt.mp h) (plan.prob.1 x)
      simp [this, h'] at pos
  · intro k c
    rw [split, plan.marginal, plan'.marginal, ← add_mul, one, one_mul]
  · exact split fun x => x i = a ∧ x j = b

/-- **A certificate.** Give every pair of a law and a token a number `c`. If on every stable table
the numbers of its answers add up to at most `e` where the two answers are `a` and `b`, and to at
most `0` elsewhere, then the mean of these numbers under the laws bounds `e * x` from below. -/
theorem le_of_certificate {x : ℝ} (hx : x ∈ allowedChances (range law) (law i) (law j) a b)
    (c : Fin m → Fin (n + 3) → ℝ) (e : ℝ)
    (h : ∀ t, StableOnList law t → ∑ k, c k (t k) ≤ if t i = a ∧ t j = b then e else 0) :
    ∑ k, ∑ d, c k d * law k d ≤ e * x := by
  obtain ⟨v, plan, rfl⟩ := allowedChancesAreAProgram.mp hx
  have mean : ∑ k, ∑ d, c k d * law k d = ∑ t, v t * ∑ k, c k (t k) := by
    have row (k : Fin m) : ∑ d, c k d * law k d = ∑ t : Fin m → Fin (n + 3), v t * c k (t k) := by
      simp only [← plan.marginal, Finset.mul_sum, id]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring
    simp only [row, Finset.mul_sum]
    exact Finset.sum_comm
  rw [mean, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rcases (plan.prob.1 t).eq_or_lt with zero | pos
  · simp [← zero]
  · refine (mul_le_mul_of_nonneg_left (h t (plan.stable t pos)) pos.le).trans_eq ?_
    split_ifs <;> ring

end WhichStep.Replay
