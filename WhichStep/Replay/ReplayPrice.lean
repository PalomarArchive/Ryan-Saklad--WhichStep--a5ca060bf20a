module

public import WhichStep.Replay.LooksEveryAgent
public import WhichStep.Replay.ReplayPriceTrial

/-! # A replay price that accounts for interactions

Keep the original agent `K`. Choose a sampler whose replay has rows `J` after the edit, by
leaning some of the coins of `LooksLeaning`. At every step with a fair coin we can now compare
with a sampler that leans that coin alone towards better outcomes **under J**. The same base
sampler witnesses the price for all the fair coins. A step can therefore cost order `1 / ε²`
even if it leaves the expected outcome under plain reruns unchanged.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory ProbabilityTheory Set
open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel before)
open Basic.Testing
open scoped ENNReal

universe u w z

variable {V : Type u} [Fintype V] {K J : TokenKernel V} {T : ℕ} {s : Fin T → V}
  {ψ : List V → V → ℝ} {β : ℕ → ℝ}

omit [Fintype V] in
/-- Replacing the bias at one step preserves the admissible bounds if the replacement does. -/
theorem IsLean.replace (base : IsLean K s β) {r : Fin T} {x : ℝ}
    (one : IsLean K s (Pi.single (r : ℕ) x)) : IsLean K s (Function.update β r x) := by
  have eq (i : Fin T) : Function.update β r x i = β i ∨
      Function.update β r x i = (Pi.single (r : ℕ) x : ℕ → ℝ) i := by
    by_cases e : (i : ℕ) = r
    · exact .inr (by rw [e, Function.update_self, Pi.single_eq_same])
    · exact .inl (Function.update_of_ne e _ _)
  constructor
  · intro i
    rcases eq i with e | e
    · rw [e]; exact base.nonneg i
    · rw [e]; exact one.nonneg i
  · intro i
    rcases eq i with e | e
    · rw [e]; exact base.small i
    · rw [e]; exact one.small i
  · intro i
    rcases eq i with e | e
    · rw [e]; exact base.small' i
    · rw [e]; exact one.small' i

/-- **Price under a chosen replay.** Let `J` be obtained by leaning the coins in the direction
`ψ` with biases `β`. Every step with `β r = 0` has a demand determined by its mean movement
under `J`. The samplers in the test all belong to the original agent `K`. -/
theorem replayPrice [DecidableEq V] (hK : IsRowStochastic K)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (dir : IsDirection K ψ)
    (base : IsLean K s β) (hJ : IsRowStochastic J) (rows : J = leanRows K ψ β)
    (g : List V → ℝ) {t : Fin T} {a : V} (ha : a ≠ s t) :
    ReplayPrice.{u, w, z} K J β g s t a := by
  let _ : MeasurableSpace V := ⊤
  have : DiscreteMeasurableSpace V := ⟨fun _ => trivial⟩
  have still {h : List V} (hz : β h.length = 0) : J h = K h := by
    funext b
    simp [rows, leanRows, hz]
  have taken_eq (r : Fin T) (hz : β r = 0) : taken J s r = taken K s r := by
    rw [taken_fin, taken_fin, still (by rw [length_before_nil, hz])]
  let θ : List V → V → ℝ := fun h => if β h.length = 0 then upward J g T h else ψ h
  have valid : IsDirection K θ := by
    constructor
    · intro h b
      by_cases e : β h.length = 0
      · simpa only [θ, ite_eq_left e] using (isDirection_upward hJ g T).abs_le h b
      · simpa only [θ, ite_eq_right e] using dir.abs_le h b
    · intro h
      by_cases e : β h.length = 0
      · simpa only [θ, ite_eq_left e, still e] using (isDirection_upward hJ g T).mean h
      · simpa only [θ, ite_eq_right e] using dir.mean h
  have kernel : leanRows K θ β = J := by
    funext h b
    by_cases hz : β h.length = 0 <;> simp [rows, leanRows, θ, hz]
  have baseline := blame_leanLaw hK valid base pos g ha
  rw [kernel] at baseline
  refine ⟨KnownPart V × HiddenPart V T, inferInstance, leanLaw hK valid base, twoPart s,
    inferInstance, isSampler_leanLaw hK valid base, baseline, ?_⟩
  intro ι _ menu c hc ε δ hε hδ C _ κ _ M hM right
  let _ : MeasurableSpace ι := ⊤
  have : DiscreteMeasurableSpace ι := ⟨fun _ => trivial⟩
  have nonneg (r : Fin T) : 0 ≤ replayNeed J β g s t a r := by
    unfold replayNeed moveNeed
    split_ifs with hz hr
    · rw [taken_eq r hz]
      exact div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (taken_le_one hK s r)))
        (taken_pos pos r).le
    · exact le_rfl
    · exact le_rfl
  suffices trial : ∀ r, 0 < replayNeed J β g s t a r →
      16 * ε < meanMove J g s t a r * min 1 ((1 - taken K s r) / taken K s r) →
      ENNReal.ofReal (testingCost δ / (10 * ε ^ 2) * replayNeed J β g s t a r) ≤
        ∫⁻ y, ∫⁻ ω, ∑ w, ENNReal.ofReal ((menu w).maxTrials r) *
          asked (carryOut menu (twoPart s) s) (M y (offRecord (twoPart s) s ω)) (.inl w) ω
            ∂supply (leanLaw hK valid base) T ∂κ by
    exact ⟨trial, fun small => leastPrice_le_lintegral hc (fun w r => Nat.cast_nonneg _)
      nonneg (div_pos (testingCost_pos hδ) (by positivity))
        (fun r hr => trial r hr (small r hr))⟩
  intro r hr room
  have zero : β r = 0 := by
    by_contra h
    simp [replayNeed, h] at hr
  have htr : t < r := by
    by_contra h
    simp [replayNeed, moveNeed, h] at hr
  set m := meanMove J g s t a r with hm
  set α := taken K s r with hαr
  set A := (1 - α) / α with hA
  have hα : 0 < α := taken_pos pos r
  have hA0 : 0 ≤ A := div_nonneg (sub_nonneg.mpr (taken_le_one hK s r)) hα.le
  have hmin : 0 ≤ min 1 A := le_min zero_le_one hA0
  have hm0 : 0 < m := pos_of_mul_pos_left (lt_trans (by positivity) room) hmin
  have hmin0 : 0 < min 1 A := pos_of_mul_pos_right (lt_trans (by positivity) room) hm0.le
  have hApos : 0 < A := hmin0.trans_le (min_le_right _ _)
  have need : replayNeed J β g s t a r = m ^ 2 * A := by
    rw [replayNeed, ite_eq_left zero, moveNeed, ite_eq_left htr, taken_eq r zero, hA, mul_div_assoc]
  set x := min (101 / 25 * ε / m) (min 1 A / 4)
  have low : 4 * ε / m < x := by
    refine lt_min ?_ ?_
    · rw [div_lt_div_iff_of_pos_right hm0]
      linarith
    · rw [div_lt_iff₀ hm0]
      linarith
  have hx : 0 < x := lt_trans (by positivity) low
  have up : x * m ≤ 101 / 25 * ε := (le_div_iff₀ hm0).mp (min_le_left _ _)
  have test := base.replace (isLean_single hK pos r hx.le (min_le_right _ _))
  have perturbed : leanRows K θ (Function.update β r x) =
      leanRows J (upward J g T) (Pi.single (r : ℕ) x) := by
    funext h b
    by_cases e : h.length = r
    · have hz : β h.length = 0 := e.symm ▸ zero
      rw [leanRows, leanRows, still hz]
      simp [θ, e, zero]
    · rw [leanRows, Function.update_of_ne e, ← show
        leanRows K θ β h b = K h b * (1 + β h.length * θ h b) from rfl, kernel]
      simp [leanRows, Pi.single_eq_of_ne e]
  have far : 2 * ε < |blame (leanLaw hK valid base) (twoPart s) g s t a -
      blame (leanLaw hK valid test) (twoPart s) g s t a| := by
    have len : (before [] s t ++ [a]).length = t + 1 := by
      rw [List.length_append, List.length_singleton, length_before_nil]
    have moved := value_lean_single hJ g r.2 x (r - (t + 1)) (before [] s t ++ [a]) (by
      rw [len]
      have : (t : ℕ) < r := htr
      omega)
    rw [len] at moved
    rw [baseline, blame_leanLaw hK valid test pos g ha, perturbed, moved, sub_add_cancel_left,
      abs_neg]
    change 2 * ε < |x / 2 * m|
    rw [abs_of_pos (by positivity)]
    linarith [(div_lt_iff₀ hm0).mp low]
  have told := testingCost_replay hK valid base test zero
    (fun i ne => Function.update_of_ne (fun h => ne (Fin.ext h)) _ _) far hδ hM
    (right (isSampler_leanLaw hK valid base)) (right (isSampler_leanLaw hK valid test))
  rw [Function.update_self] at told
  let F := m ^ 2 * A / (10 * ε ^ 2)
  have hF : 0 ≤ F := by unfold F; positivity
  have enough : F * (61 / 100 * (x ^ 2 * (α / (1 - α)))) ≤ 1 := by
    have sq : (x * m) ^ 2 ≤ (101 / 25 * ε) ^ 2 := pow_le_pow_left₀ (by positivity) up 2
    have inv : α / (1 - α) = A⁻¹ := by rw [hA, inv_div]
    have eq : F * (61 / 100 * (x ^ 2 * A⁻¹)) = 61 / 1000 * (x * m) ^ 2 / ε ^ 2 := by
      unfold F
      field_simp
      ring
    rw [inv, eq, div_le_one (by positivity)]
    nlinarith [sq_nonneg ε]
  calc ENNReal.ofReal (testingCost δ / (10 * ε ^ 2) * replayNeed J β g s t a r)
      = ENNReal.ofReal F * ENNReal.ofReal (testingCost δ) := by
        rw [need, ← ENNReal.ofReal_mul hF]
        congr 1
        unfold F
        ring
    _ ≤ _ := mul_le_mul_right told _
    _ ≤ _ := (lintegral_const_mul_le _ _).trans
        (lintegral_mono fun y => lintegral_const_mul_le _ _)
    _ ≤ _ := lintegral_mono fun y => lintegral_mono fun ω => by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun w _ => ?_
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hF, ENNReal.ofReal_natCast]
        have le := ENNReal.ofReal_le_ofReal enough
        rw [ENNReal.ofReal_one] at le
        exact mul_le_mul_left ((mul_le_mul_left le _).trans (one_mul _).le) _

end WhichStep.Replay
