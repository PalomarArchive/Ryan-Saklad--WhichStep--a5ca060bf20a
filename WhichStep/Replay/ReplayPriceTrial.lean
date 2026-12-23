module

public import WhichStep.Replay.LooksLeaning
public import WhichStep.Replay.ReplayPriceStatement

/-! # Testing a change at one step with arbitrary coin biases at the others

Even given all off-record answers, every trial away from the changed coin tells nothing.
At the changed coin the original relative entropy bound applies. Given the off-record answers,
the chance that a trial elsewhere fits can depend on those answers, so bound the number of
informative trials on each branch.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory ProbabilityTheory Set
open Basic.Probability (IsRowStochastic toMeasure)
open Basic.Sampling (MeasurableFibres)
open Basic.Sequence (TokenKernel)
open Basic.Testing
open scoped ENNReal

universe u v w z

section Look

variable {T : ℕ} {V : Type u} {U : Type v} [Fintype V] [DecidableEq V] [MeasurableSpace U]
  {f : List V → U → V} {s : Fin T → V} {S : Type*} {P Q : S → Measure (Fin T → ℕ → U)}
  [∀ σ, IsProbabilityMeasure (P σ)] [∀ σ, IsProbabilityMeasure (Q σ)] {step : S → Fin T → S}

local instance : MeasurableSpace (Table V T) := ⊤
local instance : MeasurableSpace (List (Table V T)) := ⊤

theorem tellAtMost_maxTrials (hP : IsRenewing P (tryNext f) fun σ r _ => step σ r)
    (hQ : IsRenewing Q (tryNext f) fun σ r _ => step σ r)
    (fib : ∀ h, MeasurableFibres (f h)) {r : Fin T} {D : ℝ≥0∞}
    (tell : TellAtMost P Q (tryNext f) fun i => if i = r then D else 0)
    {ι : Type w} (menu : ι → Look T) :
    TellAtMost P Q (carryOut menu f s)
      (Sum.elim (fun w => D * (menu w).maxTrials r) fun _ => 0) := by
  rintro σ (w | i) Z one ⟨C, hC, bound⟩
  · change (∫⁻ ω, elog (Z ((menu w).read f s ω).1) ∂P σ) ≤
      D * (menu w).maxTrials r + elog (∫⁻ ω, Z ((menu w).read f s ω).1 ∂Q σ)
    generalize menu w = l
    induction l generalizing σ Z with
    | done => simp [Look.read, Look.maxTrials]
    | trial i next ih =>
      let m := max ((next true).maxTrials r) ((next false).maxTrials r)
      have le (b : Bool) : (next b).maxTrials r ≤ m := by
        cases b
        · exact le_max_right _ _
        · exact le_max_left _ _
      let Z' : Table V T → ℝ≥0∞ := fun τ =>
        ∫⁻ ω', Z (τ :: ((next (fits s τ)).read f s ω').1) ∂Q (step σ i)
      have oneZ (τ : Table V T) : 1 ≤ Z' τ := by
        calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂Q (step σ i) := by simp
          _ ≤ Z' τ := lintegral_mono fun ω' => one _
      have boundZ (τ : Table V T) : Z' τ ≤ C := by
        calc Z' τ ≤ ∫⁻ _, C ∂Q (step σ i) := lintegral_mono fun ω' => bound _
          _ = C := by simp
      rw [lintegral_read_trial hP fib (G := fun p => elog (Z p.1))
          ((Measurable.of_discrete (f := fun l => elog (Z l))).comp measurable_fst) i next σ,
        lintegral_read_trial hQ fib (G := fun p => Z p.1)
          ((Measurable.of_discrete (f := Z)).comp measurable_fst) i next σ]
      calc _ ≤ ∫⁻ ω, (D * m + elog (Z' (tableOf f i (ω i 0)))) ∂P σ := by
            refine lintegral_mono fun ω => ?_
            refine (ih _ (step σ i) (Z := fun l => Z (tableOf f i (ω i 0) :: l))
              (fun l => one _) (fun l => bound _)).trans ?_
            exact add_le_add_left (mul_le_mul_right (Nat.cast_le.mpr (le _)) _) _
        _ = D * m + ∫⁻ ω, elog (Z' (tableOf f i (ω i 0))) ∂P σ := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        _ ≤ D * m + ((if i = r then D else 0) +
              elog (∫⁻ ω, Z' (tableOf f i (ω i 0)) ∂Q σ)) :=
            add_le_add_right (tell σ i Z' oneZ ⟨C, hC, boundZ⟩) _
        _ = _ := by
            rw [Look.maxTrials, Nat.cast_add, mul_add, ← add_assoc, add_comm (D * m)]
            split_ifs <;> simp [Z', m]
  · simp [carryOut]

end Look

section Testing

variable {V : Type u} [Fintype V] [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
  {K : TokenKernel V} {T : ℕ} {s : Fin T → V} {ψ : List V → V → ℝ} {β γ : ℕ → ℝ}
  {ι : Type w} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  {menu : ι → Look T}

/-- **Testing one step.** If two samplers differ only in how the coin leans at `r`, a
look can tell at most the relative entropy bound for that coin times its maximum number
of trials at `r`. The coin is fair given a fit at `r` under the first sampler. -/
theorem testingCost_replay (hK : IsRowStochastic K) (dir : IsDirection K ψ)
    (base : IsLean K s β) (test : IsLean K s γ) {r : Fin T}
    (zero : β r = 0) (same : ∀ i : Fin T, i ≠ r → γ i = β i)
    {b b' ε δ : ℝ} (far : 2 * ε < |b - b'|) (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2))
    {C : Type z} [MeasurableSpace C] {κ : Measure C} [IsProbabilityMeasure κ]
    {M : C → OffRecord s → LookMethod V T ι}
    (hM : ∀ x past, Measurable fun o => M x o past)
    (good : IsRight menu (twoPart s) s (leanLaw hK dir base) κ M b ε δ)
    (good' : IsRight menu (twoPart s) s (leanLaw hK dir test) κ M b' ε δ) :
    ENNReal.ofReal (testingCost δ) ≤
      ∫⁻ x, ∫⁻ ω, ∑ w, ENNReal.ofReal (61 / 100 *
          (γ r ^ 2 * (taken K s r / (1 - taken K s r)))) * (menu w).maxTrials r *
        asked (carryOut menu (twoPart s) s) (M x (offRecord (twoPart s) s ω)) (.inl w) ω
          ∂supply (leanLaw hK dir base) T ∂κ := by
  let q (i : Fin T) (y : Bool) :=
    toMeasure (hiddenRow K s β i y) (isProbVec_hiddenRow base hK i y)
  let q' (i : Fin T) (y : Bool) :=
    toMeasure (hiddenRow K s γ i y) (isProbVec_hiddenRow test hK i y)
  let D := ENNReal.ofReal (61 / 100 * (γ r ^ 2 * (taken K s r / (1 - taken K s r))))
  have fib := measurableFibres_twoPart (s := s)
  have mk : ∀ y : KnownPart V, Measurable (Prod.mk y : HiddenPart V T → _) :=
    fun _ => measurable_prodMk_left
  refine ofReal_testingCost_le_twoPart_of_tells
    (tellAtMost_maxTrials (r := r) (D := D)
      (isRenewing_tryNext (T := T) fib mk (hiddenLaw q))
      (isRenewing_tryNext (T := T) fib mk (hiddenLaw q')) fib (tellAtMost_twoPart ?_) menu)
    far hδ hM good good'
  rintro i y Z one ⟨B, hB, bound⟩
  have fin (b : V) : Z b ≠ ∞ := ((bound b).trans_lt hB.lt_top).ne
  rcases eq_or_ne i r with rfl | ne
  · rw [ite_eq_left rfl]
    have eq : q i y = toMeasure (hiddenRow K s 0 i y)
        (isProbVec_hiddenRow (isLean_zero hK s) hK i y) := by
      unfold q
      congr 1
      funext b
      simp [hiddenRow, zero]
    rw [eq]
    exact tells_lean hK test i y one fin
  · rw [ite_eq_right ne]
    have eq : q' i y = q i y := by
      unfold q' q
      congr 1
      funext b
      rw [hiddenRow, hiddenRow, same i ne]
    rw [eq, ← ENNReal.ofReal_zero]
    exact lintegral_elog_toMeasure_le (x := fun _ => 0) (isProbVec_hiddenRow base hK i y)
      (isProbVec_hiddenRow base hK i y) (by simp) (by simp) (by simp) (by simp) one fin

end Testing

end WhichStep.Replay
