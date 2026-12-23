module

public import WhichStep.Joint.GeometricGrid
public import WhichStep.Joint.PassEnvelopeThree
public import WhichStep.Joint.PassRelativeStatement

/-! # Transfer of relative error from geometric grids to pass probabilities -/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open GeometricGrid
open PassGrid (Grid value)

variable {d : ℕ} {ε : ℝ}

/-- Each block of `⌈3 / ε⌉` columns reduces the remaining width by at least half. -/
theorem relativeGrid_size (hd : 0 < d) (pos : 0 < ε) :
    let ρ := 1 + ε / 3
    ∃ m : ℕ, IsLeast {j : ℕ | (d : ℝ) ≤ ρ ^ j} m ∧
      m ≤ ⌈3 / ε⌉₊ * Nat.clog 2 d ∧
      Fintype.card (Grid (m + 1)) ≤ 4 * (2 * d) ^ (2 * ⌈3 / ε⌉₊) := by
  classical
  let ρ := 1 + ε / 3
  let a := ⌈3 / ε⌉₊
  let k := Nat.clog 2 d
  have ha : (3 : ℝ) ≤ a * ε := (div_le_iff₀ pos).mp (Nat.le_ceil _)
  have two : (2 : ℝ) ≤ ρ ^ a := by
    refine le_trans ?_ (one_add_mul_le_pow (show -2 ≤ ε / 3 by linarith) a)
    linarith
  have encloses : (d : ℝ) ≤ ρ ^ (a * k) := by
    rw [pow_mul]
    exact (show (d : ℝ) ≤ 2 ^ k by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) d).trans
      (pow_le_pow_left₀ (by norm_num) two k)
  have ex : ∃ m : ℕ, (d : ℝ) ≤ ρ ^ m := ⟨a * k, encloses⟩
  let m := Nat.find ex
  have mle : m ≤ a * k := Nat.find_min' ex encloses
  have bound : 2 ^ k ≤ 2 * d := by
    cases e : k with
    | zero => simp only [pow_zero]; omega
    | succ j =>
      have lt := Nat.pow_lt_of_lt_clog (show j < Nat.clog 2 d by change j < k; omega)
      rw [pow_succ]
      omega
  refine ⟨m, ⟨Nat.find_spec ex, fun _ h => Nat.find_min' ex h⟩, mle, ?_⟩
  calc
    Fintype.card (Grid (m + 1)) ≤ 4 ^ (m + 1) := PassGrid.card_le _
    _ = 4 * 4 ^ m := by rw [pow_succ, mul_comm]
    _ ≤ 4 * 4 ^ (a * k) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) mle)
    _ = 4 * (2 ^ k) ^ (2 * a) := by
      change 4 * (2 ^ 2) ^ (a * k) = _
      rw [← pow_mul, ← pow_mul, show 2 * (a * k) = k * (2 * a) by ring]
    _ ≤ 4 * (2 * d) ^ (2 * a) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)

variable {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V} {s : Fin T → V}
  {g : List V → Bool} {D : Finset (Fin T)} {r u : Fin T}

/-- The minimum over the geometric LP is attained. For the upper estimate one can use
the posterior row minimizing the true cost, without dividing by the minimum. -/
theorem passRelativeGrid (hK : IsRowStochastic K) (hs : Observed K s)
    (fail : g (List.ofFn s) = false) (lt : r < u) (out : u ∉ D)
    (fixed : ∀ i < r, ¬ Varies K s D i)
    (between : ∀ i : Fin T, r < i → i < u → ¬ Varies K s D i)
    (after : ∀ i j, u < i → u < j → Varies K s D i → Varies K s D j → i = j)
    {ρ : ℝ} {m : ℕ} (hρ : 1 < ρ) (sq : ρ ^ 2 ≤ 1 + ε) (hd : 0 < d)
    (hm : (d : ℝ) ≤ ρ ^ m) (mesh : ∀ h b, IsMesh d (passProfile K s g D r u h b)) :
    RelativeGridEstimate K s r ρ ε m (passProfile K s g D r u) (attainable K s (Pass g D)) := by
  classical
  let f := passProfile K s g D r u
  obtain ⟨sub, lower⟩ := passProfile_costs hK hs fail lt out fixed between after
  obtain ⟨valid, best, lo, hi⟩ := GeometricGrid.bounds (f := f) hρ hd hm mesh
  obtain ⟨q, hq⟩ := exists_posteriorRow hK hs
  -- Use the finite maximum only to invoke the exact LP identity. The relative bound
  -- comes from the pointwise estimate integrated against an optimal row.
  let diff := fun z => area ρ m (mark ρ m f z) - value f z
  obtain ⟨L, U, least, rounded, opt, le, _⟩ := passEnvelope ⟨q r, hq r⟩
    (fits ρ m f) (area ρ m) (mark ρ m f) (value f) (Finset.univ.sup' Finset.univ_nonempty diff)
    valid best lo (fun z => sub_le_iff_le_add'.mp (Finset.le_sup' diff (Finset.mem_univ z)))
  have actual : IsLeast (attainable K s (Pass g D)) L := by
    refine ⟨sub least.1, ?_⟩
    intro c hc
    obtain ⟨a, ha, ac⟩ := lower c hc
    exact (least.2 ha).trans ac
  refine ⟨⟨L, U, actual, opt, le, ?_⟩, ?_⟩
  · have nn : 0 ≤ L := by
      obtain ⟨Ω, inst, μ, a, prob, sampler, eq⟩ := actual.1
      rw [← eq]
      exact measureReal_nonneg
    obtain ⟨p, hp, eq⟩ := least.1
    refine (rounded.2 ⟨p, hp, rfl⟩).trans (le_trans ?_ (mul_le_mul_of_nonneg_right sq nn))
    rw [← eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [mul_left_comm (ρ ^ 2)]
    exact mul_le_mul_of_nonneg_left (hi z) (hp.law.nonneg z)
  · intro w x lp
    obtain ⟨p, hp, cost⟩ := lp.realize (value f) (area ρ m)
      fun z e fit => (lo z).trans (best z e fit)
    exact ⟨_, sub ⟨p, hp, rfl⟩, cost⟩

end WhichStep.Joint
