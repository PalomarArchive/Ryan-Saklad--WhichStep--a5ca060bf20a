module

public import Mathlib.Data.Int.NatAbs
public import Mathlib.Data.Nat.Size
public import WhichStep.Basic.Probability

/-! # Linear inequalities, linear programs and covering programs -/

@[expose] public section

section

/-! ## Integer witnesses of simultaneous primal and dual optimality -/

namespace WhichStep.Basic.Feasibility

open Matrix

universe u v

/-- A cofactor bound for a system of n equations with integral entries of
magnitude at most B. -/
def cofactorLimit (n B : ℕ) : ℕ := n.factorial * B ^ n

/-- For a linear system with integral data, a nonnegative maximizing point and
a matching nonnegative dual multiplier admit one common denominator. The
integer numerators and denominator have a cofactor bound using the number
of rows plus the number of columns plus one. -/
def BoundedLinearOptimum : Prop :=
  ∀ {I : Type u} {J : Type v} [Fintype I] [Fintype J] (A : Matrix I J ℤ)
    (b : I → ℤ) (c : J → ℤ) (B : ℕ), 0 < B →
    (∀ i j, (A i j).natAbs ≤ B) → (∀ i, (b i).natAbs ≤ B) → (∀ j, (c j).natAbs ≤ B) →
    let H := A.map (Int.castRingHom ℝ)
    let r := fun i => (b i : ℝ)
    let w := fun j => (c j : ℝ)
    ∀ x : J → ℝ, 0 ≤ x → H *ᵥ x ≤ r → (∀ z, H *ᵥ z ≤ r → w ⬝ᵥ z ≤ w ⬝ᵥ x) →
    let M := cofactorLimit (Fintype.card I + Fintype.card J + 1) B
    ∃ (d : ℤ) (p : J → ℤ) (q : I → ℤ), 0 < d ∧ d.natAbs ≤ M ∧
      (∀ j, 0 ≤ p j ∧ (p j).natAbs ≤ M) ∧ (∀ i, 0 ≤ q i ∧ (q i).natAbs ≤ M) ∧
      A *ᵥ p ≤ d • b ∧ q ᵥ* A = d • c ∧ c ⬝ᵥ p = q ⬝ᵥ b

end WhichStep.Basic.Feasibility

end

section

/-! ## Statements: the least price of a mix that covers given needs

Goods of finitely many kinds `w` are for sale. One piece of kind `w` costs `c w` and brings `e w r`
units of `r`. Of every `r` at least `ρ r` units are needed. A mix buys a number `n w ≥ 0` of every
kind, which need not be whole. The least price of a mix that brings enough is the value of a small
linear program.

* `IsMix`, `leastPrice`: the mixes that bring enough, and their least price. It is `∞` if no mix
  brings enough.
* `IsValues`: values of the units such that no piece is worth more than its price.
* `CoveringDuality`: no mix costs less than what the needs are worth at such values. If some mix
  brings enough, there are a best mix and best values, and then the two numbers are equal.
-/

namespace WhichStep.Basic.Feasibility

open scoped ENNReal

universe u v

section Definitions

variable {ι : Type u} {R : Type v} [Fintype ι]

/-- The mix that buys `n w` pieces of every kind `w` brings at least `ρ r` units of every `r`. -/
def IsMix (e : ι → R → ℝ) (ρ : R → ℝ) (n : ι → ℝ) : Prop :=
  (∀ w, 0 ≤ n w) ∧ ∀ r, ρ r ≤ ∑ w, n w * e w r

/-- The least price of a mix that brings enough. It is `∞` if there is no such mix. -/
noncomputable def leastPrice (c : ι → ℝ) (e : ι → R → ℝ) (ρ : R → ℝ) : ℝ≥0∞ :=
  ⨅ (n : ι → ℝ) (_ : IsMix e ρ n), ENNReal.ofReal (∑ w, c w * n w)

/-- Values `y r ≥ 0` of the units for which no piece is worth more than its price. -/
def IsValues [Fintype R] (c : ι → ℝ) (e : ι → R → ℝ) (y : R → ℝ) : Prop :=
  (∀ r, 0 ≤ y r) ∧ ∀ w, ∑ r, y r * e w r ≤ c w

end Definitions

/-- **The best mix and the best values.** Let all prices be positive. No mix that brings enough
costs less than the needs are worth, at any values for which no piece is worth more than its price.
If some mix brings enough, then a cheapest one exists, and for the best values the needs are worth
exactly its price. -/
def CoveringDuality : Prop :=
  ∀ {ι : Type u} {R : Type v} [Fintype ι] [Fintype R] {c : ι → ℝ} {e : ι → R → ℝ} {ρ : R → ℝ},
    (∀ w, 0 < c w) →
    (∀ y, IsValues c e y → ENNReal.ofReal (∑ r, y r * ρ r) ≤ leastPrice c e ρ) ∧
    (leastPrice c e ρ ≠ ∞ →
      (∃ n, IsMix e ρ n ∧ ENNReal.ofReal (∑ w, c w * n w) = leastPrice c e ρ) ∧
      ∃ y, IsValues c e y ∧ ENNReal.ofReal (∑ r, y r * ρ r) = leastPrice c e ρ)

end WhichStep.Basic.Feasibility

end

section

/-! Finite linear feasibility and dual certificates. -/

namespace WhichStep.Basic.Feasibility

open Matrix

universe u v w

/-- A vector solves the finite system of weak affine inequalities `Ax ≤ b`. -/
def LinearInequalityFeasible {I J K : Type*} [Fintype J] [Semiring K] [LE K]
    (A : Matrix I J K) (b : I → K) : Prop :=
  ∃ x : J → K, A *ᵥ x ≤ b

/-- A nonnegative combination of rows gives the inconsistent inequality
`0 ≤ y · b` with `y · b < 0`. -/
def LinearInequalityCertificate {I J K : Type*} [Fintype I] [Semiring K] [LE K] [LT K]
    (A : Matrix I J K) (b y : I → K) : Prop :=
  0 ≤ y ∧ y ᵥ* A = 0 ∧ y ⬝ᵥ b < 0

/-- Farkas' alternative for finitely many weak affine inequalities and free
coordinates over a linearly ordered field. -/
def FiniteLinearAlternative : Prop :=
  ∀ {I : Type u} {J : Type v} {K : Type w}
    [Fintype I] [Fintype J] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : Matrix I J K) (b : I → K),
    (¬ LinearInequalityFeasible A b) ↔ ∃ y, LinearInequalityCertificate A b y

/-- A finite closed inequality system over rational coefficients has a real
solution precisely when it has a rational solution. -/
def RationalLinearFeasibility : Prop :=
  ∀ {I : Type u} {J : Type v} [Fintype I] [Fintype J]
    (A : Matrix I J ℚ) (b : I → ℚ),
    LinearInequalityFeasible (A.map (Rat.castHom ℝ)) (Rat.castHom ℝ ∘ b) ↔
      LinearInequalityFeasible A b

end WhichStep.Basic.Feasibility

end

section

/-! ## Sparse integral multipliers for real linear obstructions -/

namespace WhichStep.Basic.Feasibility

open Matrix
open scoped BigOperators

universe u v

/-- An infeasible real inequality system with integral normals has an integral
Farkas multiplier on at most rank plus one rows. Each weight has the cofactor
bound for its actual support size. -/
def BoundedIntegralLinearAlternative : Prop :=
  ∀ {I : Type u} {J : Type v} [Fintype I] [Fintype J]
    (H : Matrix I J ℤ) (r : I → ℝ) (B : ℕ),
    let A := H.map (Int.castRingHom ℝ)
    (∀ i j, (H i j).natAbs ≤ B) →
    ((¬ LinearInequalityFeasible A r) ↔
      ∃ (s : Finset I) (p : s → ℤ), s.card ≤ A.rank + 1 ∧
        (∀ i, 0 ≤ p i ∧ (p i).natAbs ≤ (s.card - 1).factorial * B ^ (s.card - 1)) ∧
        (∀ j, ∑ i, p i * H i.val j = 0) ∧ ∑ i, (p i : ℝ) * r i.val < 0)

end WhichStep.Basic.Feasibility

end

section

/-! ## Farkas' alternative for finitely many linear inequalities

Either the system `A x ≤ b` has a solution, or a nonnegative combination of its rows says `0 ≤ c`
for a negative number `c`. The proof removes one variable after the other: every row with a
positive coefficient of the variable is added to every row with a negative one.
-/

namespace WhichStep.Basic.Feasibility

open Matrix

universe u v w

/-- A nonnegative weighted sum with negative right-hand side rules out every feasible point. -/
theorem LinearInequalityCertificate.not_feasible {I J K : Type*}
    [Fintype I] [Fintype J] [Semiring K] [PartialOrder K] [IsOrderedRing K]
    {A : Matrix I J K} {b y : I → K} (certificate : LinearInequalityCertificate A b y) :
    ¬ LinearInequalityFeasible A b := by
  rintro ⟨x, feasible⟩
  obtain ⟨positive, annihilates, negative⟩ := certificate
  have inequality := dotProduct_le_dotProduct_of_nonneg_left feasible positive
  rw [Matrix.dotProduct_mulVec, annihilates, zero_dotProduct] at inequality
  exact negative.not_ge inequality

/-- The coefficients of the new rows, in which one variable no longer occurs. Here `a` lists the
coefficients of this variable. A row without the variable stays as it is. A row with a positive
coefficient is added to a row with a negative coefficient, both divided by its size. -/
private def eliminate {I K : Type*} [DecidableEq I] [Field K] [LinearOrder K] (a : I → K) :
    I ⊕ I × I → I → K
  | .inl i, k => if a i = 0 ∧ k = i then 1 else 0
  | .inr (p, q), k =>
    if 0 < a p ∧ a q < 0 then (if k = p then (a p)⁻¹ else 0) + (if k = q then -(a q)⁻¹ else 0) else 0

/-- Farkas' alternative for `n` variables, by induction on `n`. -/
private theorem alternative_fin {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n : ℕ) : ∀ {I : Type u} [Fintype I] (A : I → Fin n → K) (b : I → K),
      (∃ x : Fin n → K, ∀ i, ∑ j, A i j * x j ≤ b i) ∨
      ∃ y : I → K, (∀ i, 0 ≤ y i) ∧ (∀ j, ∑ i, y i * A i j = 0) ∧ ∑ i, y i * b i < 0 := by
  induction n with
  | zero =>
    intro I _ A b
    classical
    by_cases h : ∀ i, 0 ≤ b i
    · exact .inl ⟨Fin.elim0, fun i => by simpa using h i⟩
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact .inr ⟨fun k => if k = i then 1 else 0, fun k => by
        dsimp only
        split <;> simp, fun j => j.elim0,
        by simpa using hi⟩
  | succ n ih =>
    intro I _ A b
    classical
    let a : I → K := fun i => A i 0
    let C := eliminate a
    have sum_inl (i : I) (f : I → K) : ∑ k, C (.inl i) k * f k = if a i = 0 then f i else 0 := by
      by_cases h : a i = 0 <;> simp [C, eliminate, h]
    have sum_inr (p q : I) (f : I → K) : ∑ k, C (.inr (p, q)) k * f k =
        if 0 < a p ∧ a q < 0 then f p / a p - f q / a q else 0 := by
      by_cases h : 0 < a p ∧ a q < 0
      · simp only [C, eliminate, ite_eq_left h, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      · simp [C, eliminate, h]
    rcases ih (fun r j => ∑ k, C r k * A k j.succ) (fun r => ∑ k, C r k * b k) with
      ⟨x, hx⟩ | ⟨y, hy, cancels, negative⟩
    · left
      let s : I → K := fun k => b k - ∑ j, A k j.succ * x j
      have slack (r) : 0 ≤ ∑ k, C r k * s k := by
        have h := hx r
        simp only [Finset.sum_mul] at h
        rw [Finset.sum_comm] at h
        simp only [s, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib, ← mul_assoc]
        exact sub_nonneg.mpr h
      have pair {p q : I} (hp : 0 < a p) (hq : a q < 0) : s q / a q ≤ s p / a p := by
        have h := slack (.inr (p, q))
        rw [sum_inr, ite_eq_left ⟨hp, hq⟩] at h
        exact sub_nonneg.mp h
      obtain ⟨t, low, high⟩ : ∃ t, (∀ q, a q < 0 → s q / a q ≤ t) ∧ ∀ p, 0 < a p → t ≤ s p / a p := by
        by_cases some : ∃ q, a q < 0
        · obtain ⟨q, hq, top⟩ := Finset.exists_max_image (Finset.univ.filter fun q => a q < 0)
            (fun q => s q / a q) (by simpa [Finset.Nonempty] using some)
          exact ⟨_, fun k hk => top k (by simpa using hk), fun p hp => pair hp (by simpa using hq)⟩
        · push Not at some
          by_cases other : ∃ p, 0 < a p
          · obtain ⟨p, _, least⟩ := Finset.exists_min_image (Finset.univ.filter fun p => 0 < a p)
              (fun p => s p / a p) (by simpa [Finset.Nonempty] using other)
            exact ⟨_, fun q hq => absurd hq (some q).not_gt, fun k hk => least k (by simpa using hk)⟩
          · push Not at other
            exact ⟨0, fun q hq => absurd hq (some q).not_gt, fun p hp => absurd hp (other p).not_gt⟩
      refine ⟨Fin.cons t x, fun k => ?_⟩
      have goal : a k * t ≤ s k := by
        rcases lt_trichotomy (a k) 0 with h | h | h
        · exact (div_le_iff_of_neg' h).mp (low k h)
        · have h' := slack (.inl k)
          rw [sum_inl, ite_eq_left h] at h'
          simpa [h] using h'
        · exact (le_div_iff₀' h).mp (high k h)
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      exact le_sub_iff_add_le.mp goal
    · right
      have swap (f : I → K) : ∑ k, (∑ r, y r * C r k) * f k = ∑ r, y r * ∑ k, C r k * f k := by
        simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      refine ⟨fun k => ∑ r, y r * C r k,
        fun k => Finset.sum_nonneg fun r _ => mul_nonneg (hy r) ?_, fun j => ?_, ?_⟩
      · rcases r with i | ⟨p, q⟩
        · simp only [C, eliminate]
          split <;> simp
        · simp only [C, eliminate]
          split
          · next h =>
            refine add_nonneg ?_ ?_ <;> split <;> try exact le_rfl
            · exact inv_nonneg.mpr h.1.le
            · exact neg_nonneg.mpr (inv_nonpos.mpr h.2.le)
          · exact le_rfl
      · rw [swap]
        refine Fin.cases ?_ (fun j => ?_) j
        · refine Finset.sum_eq_zero fun r _ => ?_
          rcases r with i | ⟨p, q⟩
          · rw [sum_inl]
            split_ifs with h
            · exact mul_eq_zero_of_right _ h
            · exact mul_zero _
          · rw [sum_inr]
            split_ifs with h
            · change y _ * (a p / a p - a q / a q) = 0
              rw [div_self h.1.ne', div_self h.2.ne, sub_self, mul_zero]
            · exact mul_zero _
        · exact cancels j
      · rw [swap]
        exact negative

/-- A finite system `A x ≤ b` over a linearly ordered field has no solution if and only if there is
a nonnegative combination of its rows that contradicts it. -/
theorem linearInequality_infeasible_iff_certificate : FiniteLinearAlternative.{u, v, w} := by
  intro I J K _ _ _ _ _ A b
  refine ⟨fun infeasible => ?_, fun ⟨_, h⟩ => h.not_feasible⟩
  let e := (Fintype.equivFin J).symm
  rcases alternative_fin _ (fun i j => A i (e j)) b with ⟨x, hx⟩ | ⟨y, hy, cancels, negative⟩
  · refine (infeasible ⟨x ∘ e.symm, fun i => ?_⟩).elim
    refine le_of_eq_of_le ?_ (hx i)
    simp [Matrix.mulVec, dotProduct, ← e.sum_comp fun j => A i j * x (e.symm j)]
  · refine ⟨y, hy, funext fun j => ?_, negative⟩
    simpa [Matrix.vecMul, dotProduct] using cancels (e.symm j)

/-- Casting a rational certificate keeps the row identity and the strict
negative right-hand side. -/
theorem LinearInequalityCertificate.cast_real {I J : Type*} [Fintype I]
    {A : Matrix I J ℚ} {b y : I → ℚ} (h : LinearInequalityCertificate A b y) :
    LinearInequalityCertificate (A.map (Rat.castHom ℝ)) (Rat.castHom ℝ ∘ b)
      (Rat.castHom ℝ ∘ y) := by
  obtain ⟨positive, annihilates, negative⟩ := h
  let f := Rat.castHom ℝ
  refine ⟨fun i => (Rat.cast_nonneg (K := ℝ)).mpr (positive i), ?_, ?_⟩
  · funext j
    change ((f ∘ y) ᵥ* A.map f) j = 0
    rw [← f.map_vecMul, annihilates, Pi.zero_apply, map_zero]
  · change (f ∘ y) ⬝ᵥ (f ∘ b) < 0
    rw [← f.map_dotProduct]
    exact (Rat.cast_lt_zero (K := ℝ)).mpr negative

/-- Rational data admit a rational feasible point whenever the real system is
feasible, including systems whose feasible set is a proper face. -/
theorem rationalLinearFeasibility : RationalLinearFeasibility.{u, v} := by
  intro I J _ _ A b
  let f := Rat.castHom ℝ
  constructor
  · intro real
    by_contra notRat
    obtain ⟨y, hy⟩ := (linearInequality_infeasible_iff_certificate A b).mp notRat
    exact hy.cast_real.not_feasible real
  · rintro ⟨x, hx⟩
    refine ⟨f ∘ x, fun i => ?_⟩
    change (A.map f *ᵥ (f ∘ x)) i ≤ f (b i)
    rw [← f.map_mulVec]
    exact (Rat.cast_le (K := ℝ)).mpr (hx i)

/-- An infeasible real system with rational data has an exact rational
certificate. -/
theorem linearInequality_real_infeasible_iff_rat_certificate {I J : Type*}
    [Fintype I] [Fintype J] (A : Matrix I J ℚ) (b : I → ℚ) :
    (¬ LinearInequalityFeasible (A.map (Rat.castHom ℝ)) (Rat.castHom ℝ ∘ b)) ↔
      ∃ y, LinearInequalityCertificate A b y :=
  (not_congr (rationalLinearFeasibility A b)).trans
    (linearInequality_infeasible_iff_certificate A b)

end WhichStep.Basic.Feasibility

end

section

/-! ## The least price of a mix that covers given needs

The duality of a covering program follows from Farkas' alternative
(`linearInequality_infeasible_iff_certificate`), applied once to the mixes and once to the values.
No compactness is needed.

Further facts: the least price grows with the needs (`leastPrice_mono`), it is homogeneous
(`leastPrice_mul`), a mix and values with the same total prove each other optimal
(`leastPrice_eq_of_values`), and numbers of pieces in `ℝ≥0∞` that bring enough cost at least the
least price (`leastPrice_le_sum`). `leastPrice_sweep_and_draws` is the rule for a menu that has one
kind which brings one unit of everything and one kind for every single good.
-/

namespace WhichStep.Basic.Feasibility

open Matrix
open scoped ENNReal

universe u v

variable {ι : Type u} {R : Type v} [Fintype ι] {c : ι → ℝ} {e : ι → R → ℝ} {ρ ρ' : R → ℝ}

/-- Every mix that brings enough costs at least the least price. -/
theorem IsMix.leastPrice_le {n : ι → ℝ} (mix : IsMix e ρ n) :
    leastPrice c e ρ ≤ ENNReal.ofReal (∑ w, c w * n w) :=
  iInf₂_le n mix

/-- If the least price is finite, some mix brings enough. -/
theorem exists_isMix_of_leastPrice_ne_top (fin : leastPrice c e ρ ≠ ∞) : ∃ n, IsMix e ρ n := by
  by_contra none
  push Not at none
  exact fin (by simp [leastPrice, none])

/-- Decreasing the needs cannot increase the least price. -/
theorem leastPrice_mono (h : ∀ r, ρ r ≤ ρ' r) : leastPrice c e ρ ≤ leastPrice c e ρ' :=
  le_iInf₂ fun _ mix => IsMix.leastPrice_le ⟨mix.1, fun r => (h r).trans (mix.2 r)⟩

/-- If all needs are multiplied by `a > 0`, so is the least price. -/
theorem leastPrice_mul {a : ℝ} (ha : 0 < a) :
    leastPrice c e (fun r => a * ρ r) = ENNReal.ofReal a * leastPrice c e ρ := by
  have half : ∀ {b : ℝ} {σ : R → ℝ}, 0 < b →
      leastPrice c e (fun r => b * σ r) ≤ ENNReal.ofReal b * leastPrice c e σ := by
    intro b σ hb
    rw [leastPrice, leastPrice, ENNReal.mul_iInf_of_ne (by simpa using hb) ENNReal.ofReal_ne_top]
    refine le_iInf fun n => ?_
    rw [ENNReal.mul_iInf_of_ne (by simpa using hb) ENNReal.ofReal_ne_top]
    refine le_iInf fun mix => ?_
    have bigger : IsMix e (fun r => b * σ r) fun w => b * n w := by
      refine ⟨fun w => mul_nonneg hb.le (mix.1 w), fun r => ?_⟩
      simp only [mul_assoc, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mix.2 r) hb.le
    refine bigger.leastPrice_le.trans ?_
    rw [← ENNReal.ofReal_mul hb.le, Finset.mul_sum]
    exact le_of_eq (congrArg _ (Finset.sum_congr rfl fun w _ => by ring))
  refine le_antisymm (half ha) ?_
  have back := half (b := a⁻¹) (σ := fun r => a * ρ r) (inv_pos.mpr ha)
  simp only [inv_mul_cancel_left₀ ha.ne'] at back
  calc ENNReal.ofReal a * leastPrice c e ρ
      ≤ ENNReal.ofReal a * (ENNReal.ofReal a⁻¹ * leastPrice c e fun r => a * ρ r) := by gcongr
    _ = leastPrice c e fun r => a * ρ r := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one,
          one_mul]

/-- Numbers of pieces that may be `∞` and that bring enough cost at least the least price. -/
theorem leastPrice_le_sum (hc : ∀ w, 0 < c w) (he : ∀ w r, 0 ≤ e w r) {n : ι → ℝ≥0∞}
    (enough : ∀ r, ENNReal.ofReal (ρ r) ≤ ∑ w, n w * ENNReal.ofReal (e w r)) :
    leastPrice c e ρ ≤ ∑ w, ENNReal.ofReal (c w) * n w := by
  by_cases fin : ∀ w, n w ≠ ∞
  · have mix : IsMix e ρ fun w => (n w).toReal := by
      refine ⟨fun w => ENNReal.toReal_nonneg, fun r => ?_⟩
      have h := enough r
      have eq : ∑ w, n w * ENNReal.ofReal (e w r) =
          ENNReal.ofReal (∑ w, (n w).toReal * e w r) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun w _ => mul_nonneg ENNReal.toReal_nonneg (he w r)]
        exact Finset.sum_congr rfl fun w _ => by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (fin w)]
      rw [eq] at h
      exact (ENNReal.ofReal_le_ofReal_iff
        (Finset.sum_nonneg fun w _ => mul_nonneg ENNReal.toReal_nonneg (he w r))).mp h
    refine mix.leastPrice_le.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_sum_of_nonneg fun w _ => mul_nonneg (hc w).le ENNReal.toReal_nonneg]
    exact Finset.sum_congr rfl fun w _ => by
      rw [ENNReal.ofReal_mul (hc w).le, ENNReal.ofReal_toReal (fin w)]
  · push Not at fin
    obtain ⟨w, hw⟩ := fin
    refine le_top.trans (le_of_eq (Eq.symm (ENNReal.sum_eq_top.mpr ⟨w, Finset.mem_univ w, ?_⟩)))
    rw [hw, ENNReal.mul_top (by simpa using hc w)]

variable [Fintype R]

/-- The needs are worth at most the price of any mix that brings enough. -/
theorem IsValues.worth_le {y : R → ℝ} (val : IsValues c e y) {n : ι → ℝ} (mix : IsMix e ρ n) :
    ∑ r, y r * ρ r ≤ ∑ w, c w * n w :=
  calc ∑ r, y r * ρ r ≤ ∑ r, y r * ∑ w, n w * e w r :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (mix.2 r) (val.1 r)
    _ = ∑ w, (∑ r, y r * e w r) * n w := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun r _ => by ring
    _ ≤ ∑ w, c w * n w :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (val.2 w) (mix.1 w)

/-- At any values for which no piece is worth more than its price, the needs are worth at most the
least price. -/
theorem IsValues.ofReal_worth_le {y : R → ℝ} (val : IsValues c e y) :
    ENNReal.ofReal (∑ r, y r * ρ r) ≤ leastPrice c e ρ :=
  le_iInf₂ fun _ mix => ENNReal.ofReal_le_ofReal (val.worth_le mix)

/-- If something is needed, the least price is positive. -/
theorem leastPrice_pos (hc : ∀ w, 0 < c w) (he : ∀ w r, 0 ≤ e w r) {r : R} (hr : 0 < ρ r) :
    0 < leastPrice c e ρ := by
  classical
  set x : ℝ := ∑ w, e w r / c w + 1 with hx
  have each (w : ι) : 0 ≤ e w r / c w := div_nonneg (he w r) (hc w).le
  have x0 : 0 < x := by linarith [Finset.sum_nonneg fun w (_ : w ∈ Finset.univ) => each w]
  have val : IsValues c e (Pi.single r x⁻¹) := by
    refine ⟨fun r' => ?_, fun w => ?_⟩
    · by_cases h : r' = r
      · subst h
        simpa using x0.le
      · simp [h]
    · rw [Finset.sum_eq_single r (fun r' _ h => by simp [h]) (by simp), Pi.single_eq_same,
        inv_mul_le_iff₀ x0]
      have h : e w r / c w ≤ x :=
        (Finset.single_le_sum (f := fun w => e w r / c w) (fun w _ => each w)
          (Finset.mem_univ w)).trans (by linarith)
      exact (div_le_iff₀ (hc w)).mp h
  refine lt_of_lt_of_le ?_ val.ofReal_worth_le
  rw [Finset.sum_eq_single r (fun r' _ h => by simp [h]) (by simp), Pi.single_eq_same]
  exact ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr x0) hr)

/-- A mix and values with the same total prove each other optimal. -/
theorem leastPrice_eq_of_values {y : R → ℝ} (val : IsValues c e y) {n : ι → ℝ} (mix : IsMix e ρ n)
    (same : ∑ w, c w * n w = ∑ r, y r * ρ r) :
    leastPrice c e ρ = ENNReal.ofReal (∑ w, c w * n w) :=
  le_antisymm mix.leastPrice_le (by rw [same]; exact val.ofReal_worth_le)

/-- If some mix brings enough, there is a cheapest one. -/
theorem exists_isMix_eq_leastPrice (fin : leastPrice c e ρ ≠ ∞) :
    ∃ n, IsMix e ρ n ∧ ENNReal.ofReal (∑ w, c w * n w) = leastPrice c e ρ := by
  classical
  obtain ⟨m, hm⟩ := exists_isMix_of_leastPrice_ne_top fin
  set v := (leastPrice c e ρ).toReal with hv
  have hΛ : ENNReal.ofReal v = leastPrice c e ρ := ENNReal.ofReal_toReal fin
  let rows : Matrix (ι ⊕ R ⊕ Unit) ι ℝ := fun i w =>
    i.elim (fun w' => if w' = w then -1 else 0)
      (fun i => i.elim (fun r => -e w r) fun _ => c w)
  let rhs : ι ⊕ R ⊕ Unit → ℝ := Sum.elim (fun _ => 0) (Sum.elim (fun r => -ρ r) fun _ => v)
  have feasible : LinearInequalityFeasible rows rhs := by
    by_contra impossible
    obtain ⟨z, nonneg, cancels, negative⟩ :=
      (linearInequality_infeasible_iff_certificate rows rhs).mp impossible
    set y := fun r => z (.inr (.inl r)) with hy
    set l := z (.inr (.inr ())) with hl
    have hy0 : ∀ r, 0 ≤ y r := fun r => nonneg _
    have hl0 : 0 ≤ l := nonneg _
    have column (w : ι) : ∑ r, y r * e w r ≤ l * c w := by
      have h := congrFun cancels w
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, rows, Sum.elim_inl, Sum.elim_inr,
        mul_ite, mul_neg, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.sum_neg_distrib, Fintype.sum_unique, Pi.zero_apply] at h
      have h0 : 0 ≤ z (.inl w) := nonneg _
      change -z (.inl w) + (-(∑ r, y r * e w r) + l * c w) = 0 at h
      linarith
    have total : l * v < ∑ r, y r * ρ r := by
      simp only [dotProduct, Fintype.sum_sum_type, rhs, Sum.elim_inl, Sum.elim_inr, mul_zero,
        mul_neg, Finset.sum_neg_distrib, Finset.sum_const_zero, Fintype.sum_unique] at negative
      change 0 + (-(∑ r, y r * ρ r) + l * v) < 0 at negative
      linarith
    rcases hl0.eq_or_lt with zero | pos
    · have val : IsValues (fun _ => 0) e y :=
        ⟨hy0, fun w => (column w).trans (by rw [← zero, zero_mul])⟩
      have := val.worth_le hm
      simp only [zero_mul, Finset.sum_const_zero, ← zero] at this total
      linarith
    · have val : IsValues c e fun r => l⁻¹ * y r := by
        refine ⟨fun r => mul_nonneg (inv_nonneg.mpr hl0) (hy0 r), fun w => ?_⟩
        simp only [mul_assoc, ← Finset.mul_sum]
        rw [inv_mul_le_iff₀ pos]
        exact column w
      have h := val.ofReal_worth_le (ρ := ρ)
      rw [← hΛ, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h
      simp only [mul_assoc, ← Finset.mul_sum] at h
      rw [inv_mul_le_iff₀ pos] at h
      exact absurd total h.not_gt
  obtain ⟨n, good⟩ := feasible
  have mix : IsMix e ρ n := by
    refine ⟨fun w => ?_, fun r => ?_⟩
    · have h := good (.inl w)
      simp only [rows, rhs, Matrix.mulVec, dotProduct, Sum.elim_inl, ite_mul, neg_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
      linarith
    · have h := good (.inr (.inl r))
      simp only [rows, rhs, Matrix.mulVec, dotProduct, Sum.elim_inl, Sum.elim_inr, neg_mul,
        Finset.sum_neg_distrib, neg_le_neg_iff] at h
      exact h.trans_eq (Finset.sum_congr rfl fun w _ => mul_comm _ _)
  refine ⟨n, mix, le_antisymm ?_ mix.leastPrice_le⟩
  rw [← hΛ]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := good (.inr (.inr ()))
  simpa only [rows, rhs, Matrix.mulVec, dotProduct, Sum.elim_inr] using h

/-- If some mix brings enough, there are values at which the needs are worth the least price. -/
theorem exists_isValues_eq_leastPrice (hc : ∀ w, 0 < c w) (fin : leastPrice c e ρ ≠ ∞) :
    ∃ y, IsValues c e y ∧ ENNReal.ofReal (∑ r, y r * ρ r) = leastPrice c e ρ := by
  classical
  set v := (leastPrice c e ρ).toReal with hv
  have hΛ : ENNReal.ofReal v = leastPrice c e ρ := ENNReal.ofReal_toReal fin
  let rows : Matrix (R ⊕ ι ⊕ Unit) R ℝ := fun i r =>
    i.elim (fun r' => if r' = r then -1 else 0)
      (fun i => i.elim (fun w => e w r) fun _ => -ρ r)
  let rhs : R ⊕ ι ⊕ Unit → ℝ := Sum.elim (fun _ => 0) (Sum.elim c fun _ => -v)
  have feasible : LinearInequalityFeasible rows rhs := by
    by_contra impossible
    obtain ⟨z, nonneg, cancels, negative⟩ :=
      (linearInequality_infeasible_iff_certificate rows rhs).mp impossible
    set n := fun w => z (.inr (.inl w)) with hn
    set l := z (.inr (.inr ())) with hl
    have hn0 : ∀ w, 0 ≤ n w := fun w => nonneg _
    have hl0 : 0 ≤ l := nonneg _
    have column (r : R) : l * ρ r ≤ ∑ w, n w * e w r := by
      have h := congrFun cancels r
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, rows, Sum.elim_inl, Sum.elim_inr,
        mul_ite, mul_neg, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Fintype.sum_unique, Pi.zero_apply] at h
      have h0 : 0 ≤ z (.inl r) := nonneg _
      change -z (.inl r) + ((∑ w, n w * e w r) + -(l * ρ r)) = 0 at h
      linarith
    have total : ∑ w, c w * n w < l * v := by
      simp only [dotProduct, Fintype.sum_sum_type, rhs, Sum.elim_inl, Sum.elim_inr, mul_zero,
        mul_neg, Finset.sum_const_zero, Fintype.sum_unique] at negative
      change 0 + ((∑ w, n w * c w) + -(l * v)) < 0 at negative
      have : ∑ w, c w * n w = ∑ w, n w * c w := Finset.sum_congr rfl fun w _ => mul_comm _ _
      linarith
    have price0 : 0 ≤ ∑ w, c w * n w :=
      Finset.sum_nonneg fun w _ => mul_nonneg (hc w).le (hn0 w)
    rcases hl0.eq_or_lt with zero | pos
    · rw [← zero, zero_mul] at total
      exact absurd total price0.not_gt
    · have mix : IsMix e ρ fun w => l⁻¹ * n w := by
        refine ⟨fun w => mul_nonneg (inv_nonneg.mpr hl0) (hn0 w), fun r => ?_⟩
        simp only [mul_assoc, ← Finset.mul_sum]
        rw [le_inv_mul_iff₀ pos]
        exact column r
      have h := mix.leastPrice_le (c := c)
      have eq : ∑ w, c w * (l⁻¹ * n w) = l⁻¹ * ∑ w, c w * n w := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring
      rw [← hΛ, eq, ENNReal.ofReal_le_ofReal_iff (mul_nonneg (inv_nonneg.mpr hl0) price0),
        le_inv_mul_iff₀ pos] at h
      exact absurd total h.not_gt
  obtain ⟨y, good⟩ := feasible
  have val : IsValues c e y := by
    refine ⟨fun r => ?_, fun w => ?_⟩
    · have h := good (.inl r)
      simp only [rows, rhs, Matrix.mulVec, dotProduct, Sum.elim_inl, ite_mul, neg_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
      linarith
    · have h := good (.inr (.inl w))
      simp only [rows, rhs, Matrix.mulVec, dotProduct, Sum.elim_inl, Sum.elim_inr] at h
      exact (Finset.sum_congr rfl fun r _ => mul_comm _ _).trans_le h
  refine ⟨y, val, le_antisymm val.ofReal_worth_le ?_⟩
  rw [← hΛ]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := good (.inr (.inr ()))
  simp only [rows, rhs, Matrix.mulVec, dotProduct, Sum.elim_inr, neg_mul,
    Finset.sum_neg_distrib, neg_le_neg_iff] at h
  exact h.trans_eq (Finset.sum_congr rfl fun r _ => mul_comm _ _)

theorem coveringDuality : CoveringDuality.{u, v} := fun hc =>
  ⟨fun _ val => val.ofReal_worth_le,
    fun fin => ⟨exists_isMix_eq_leastPrice fin, exists_isValues_eq_leastPrice hc fin⟩⟩

/-! ### One kind for everything and one kind for every single good -/

/-- The menu in which `none` brings one unit of every good and `some r` brings one unit of `r`. -/
def sweepAndDraws [DecidableEq R] : Option R → R → ℝ
  | none, _ => 1
  | some r, r' => if r = r' then 1 else 0

/-- The price if `u` pieces of the kind that brings everything are bought, at the price `c₀` each,
and what is missing is filled up with single units, at the price `c r` each. -/
noncomputable def filledPrice (c₀ : ℝ) (c ρ : R → ℝ) (u : ℝ) : ℝ :=
  c₀ * u + ∑ r, c r * max (ρ r - u) 0

/-- **The rule for one kind that brings everything and single units.** Let `u ≥ 0` be the least
number for which one unit of every good with a need above `u` costs together at most as much as one
piece that brings everything. Then it is cheapest to buy `u` of these pieces and to fill up with
single units. -/
theorem leastPrice_sweep_and_draws [DecidableEq R] {c₀ : ℝ} {c ρ : R → ℝ} (hc : ∀ r, 0 < c r)
    {u : ℝ}
    (hu : IsLeast {u | 0 ≤ u ∧ ∑ r with u < ρ r, c r ≤ c₀} u) :
    leastPrice (fun w : Option R => w.elim c₀ c) sweepAndDraws ρ =
      ENNReal.ofReal (filledPrice c₀ c ρ u) := by
  classical
  obtain ⟨⟨hu0, stop⟩, least⟩ := hu
  have price (n : Option R → ℝ) :
      ∑ w, (w.elim c₀ c) * n w = c₀ * n none + ∑ r, c r * n (some r) := by
    simp [Fintype.sum_option]
  have brings (n : Option R → ℝ) (r : R) :
      ∑ w, n w * sweepAndDraws w r = n none + n (some r) := by
    simp [Fintype.sum_option, sweepAndDraws]
  refine le_antisymm ?_ (le_iInf₂ fun n mix => ENNReal.ofReal_le_ofReal ?_)
  · refine (IsMix.leastPrice_le (n := fun w => w.elim u fun r => max (ρ r - u) 0)
      ⟨?_, fun r => ?_⟩).trans_eq ?_
    · rintro (_ | r)
      · exact hu0
      · exact le_max_right _ _
    · rw [brings]
      have := le_max_left (ρ r - u) 0
      change ρ r ≤ u + max (ρ r - u) 0
      linarith
    · rw [price]
      rfl
  · rw [price]
    set x := n none with hx
    have hx0 : 0 ≤ x := mix.1 none
    have single (r : R) : max (ρ r - x) 0 ≤ n (some r) := by
      have h := mix.2 r
      rw [brings] at h
      exact max_le (by linarith) (mix.1 _)
    have fill : ∑ r, c r * max (ρ r - x) 0 ≤ ∑ r, c r * n (some r) :=
      Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (single r) (hc r).le
    refine le_trans ?_ (add_le_add_right fill _)
    change c₀ * u + ∑ r, c r * max (ρ r - u) 0 ≤ c₀ * x + ∑ r, c r * max (ρ r - x) 0
    have indicator (y : ℝ) (d : ℝ) :
        d * ∑ r with y < ρ r, c r = ∑ r, c r * if y < ρ r then d else 0 := by
      rw [Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
    rcases le_total u x with hux | hxu
    · have step : ∑ r, c r * max (ρ r - u) 0 ≤
          ∑ r, c r * max (ρ r - x) 0 + (x - u) * ∑ r with u < ρ r, c r := by
        rw [indicator, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun r _ => ?_
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (hc r).le
        split_ifs with h
        · exact max_le (by linarith [le_max_left (ρ r - x) 0]) (by
            linarith [le_max_right (ρ r - x) 0])
        · rw [max_eq_right (by linarith), add_zero]
          exact le_max_right _ _
      nlinarith [mul_le_mul_of_nonneg_left stop (sub_nonneg.mpr hux)]
    · rcases hxu.eq_or_lt with rfl | hlt
      · exact le_rfl
      -- no need lies strictly between `y` and `u`
      obtain ⟨y, hxy, hyu, gap⟩ : ∃ y, x ≤ y ∧ y < u ∧ ∀ r, y < ρ r → u ≤ ρ r := by
        let below := insert x (Finset.univ.filter (fun r => ρ r < u) |>.image ρ)
        have ne : below.Nonempty := ⟨x, Finset.mem_insert_self _ _⟩
        refine ⟨below.max' ne, Finset.le_max' _ _ (Finset.mem_insert_self _ _), ?_, fun r hr => ?_⟩
        · rw [Finset.max'_lt_iff]
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hlt
          · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
            exact (Finset.mem_filter.mp hr).2
        · by_contra! hlt'
          exact absurd (Finset.le_max' below (ρ r) (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem ρ (by simpa using hlt')))) hr.not_ge
      have more : c₀ < ∑ r with y < ρ r, c r := by
        by_contra! h
        exact absurd (least ⟨hx0.trans hxy, h⟩) hyu.not_ge
      have step : ∑ r, c r * max (ρ r - u) 0 + (u - x) * ∑ r with y < ρ r, c r ≤
          ∑ r, c r * max (ρ r - x) 0 := by
        rw [indicator, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun r _ => ?_
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (hc r).le
        split_ifs with h
        · rw [max_eq_left (sub_nonneg.mpr (gap r h))]
          exact le_trans (by linarith) (le_max_left _ _)
        · rw [add_zero]
          exact max_le_max (by linarith) le_rfl
      nlinarith [mul_le_mul_of_nonneg_left more.le (sub_nonneg.mpr hxu)]

end WhichStep.Basic.Feasibility

end

section

/-! ## Statements: linear programs given by their data

A linear program asks for the least or the greatest cost of a vector of nonnegative unknowns that
solves finitely many linear equations and weak inequalities. Here it is given by its data: the rows
and the right sides of the equations and of the inequalities, and the costs of the unknowns. So a
theorem that some number is the value of a named program also shows how many unknowns, equations and
inequalities the program has, and what its coefficients are.

* `LinearProgram`: the data, with `J` for the unknowns, `E` for the equations and `I` for the
  inequalities.
* `LinearProgram.IsFeasible`, `LinearProgram.IsSolvable`, `LinearProgram.values`: the vectors that
  satisfy all conditions, whether there are any, and the costs of these vectors.
-/

namespace WhichStep.Basic.Feasibility

open Matrix

universe u v w

/-- The data of a linear program over `K`. The unknowns are listed by `J`, the equations by `E` and
the inequalities by `I`. All unknowns have to be nonnegative. -/
structure LinearProgram (J : Type*) (E : Type*) (I : Type*) (K : Type*) where
  /-- The coefficients of the equations. -/
  eqRow : Matrix E J K
  /-- The right sides of the equations. -/
  eqRhs : E → K
  /-- The coefficients of the left sides of the inequalities. -/
  leRow : Matrix I J K
  /-- The right sides of the inequalities, which bound the left sides from above. -/
  leRhs : I → K
  /-- The cost of one unit of each unknown. -/
  cost : J → K

namespace LinearProgram

variable {J E I K : Type*} [Fintype J] [CommRing K] [LE K]

/-- The vector `z` satisfies all conditions of the program. -/
structure IsFeasible (P : LinearProgram J E I K) (z : J → K) : Prop where
  /-- All unknowns are nonnegative. -/
  nonneg : 0 ≤ z
  /-- All equations hold. -/
  eq : P.eqRow *ᵥ z = P.eqRhs
  /-- All inequalities hold. -/
  le : P.leRow *ᵥ z ≤ P.leRhs

/-- Some vector satisfies all conditions of the program. -/
def IsSolvable (P : LinearProgram J E I K) : Prop := ∃ z, P.IsFeasible z

/-- The costs of the vectors that satisfy all conditions of the program. The least and the greatest
of these numbers are the two values that the program can be asked for. -/
def values (P : LinearProgram J E I K) : Set K := {r | ∃ z, P.IsFeasible z ∧ P.cost ⬝ᵥ z = r}

/-- The conditions as rows of weak inequalities. Every equation gives two of them, and every sign
condition gives one. -/
def inequalityRows [DecidableEq J] (P : LinearProgram J E I K) : Matrix (E ⊕ E ⊕ I ⊕ J) J K :=
  Sum.elim P.eqRow (Sum.elim (-P.eqRow) (Sum.elim P.leRow (-1 : Matrix J J K)))

/-- The right sides that belong to `inequalityRows`. -/
def inequalityRhs (P : LinearProgram J E I K) : E ⊕ E ⊕ I ⊕ J → K :=
  Sum.elim P.eqRhs (Sum.elim (-P.eqRhs) (Sum.elim P.leRhs 0))

end LinearProgram

end WhichStep.Basic.Feasibility

end

section

/-! ## Linear programs given by their data -/

namespace WhichStep.Basic.Feasibility

open Matrix

universe u v w

namespace LinearProgram

variable {J E I K : Type*} [Fintype J] [CommRing K]

/-- The conditions of a program in coordinates. -/
theorem isFeasible_iff [LE K] {P : LinearProgram J E I K} {z : J → K} :
    P.IsFeasible z ↔ (∀ j, 0 ≤ z j) ∧ (∀ e, ∑ j, P.eqRow e j * z j = P.eqRhs e) ∧
      ∀ i, ∑ j, P.leRow i j * z j ≤ P.leRhs i :=
  ⟨fun h => ⟨h.nonneg, congrFun h.eq, h.le⟩, fun h => ⟨h.1, funext h.2.1, h.2.2⟩⟩

/-- The cost of a vector is a sum over the unknowns. -/
theorem mem_values_iff [LE K] {P : LinearProgram J E I K} {r : K} :
    r ∈ P.values ↔ ∃ z, P.IsFeasible z ∧ ∑ j, P.cost j * z j = r := Iff.rfl

/-- A vector satisfies all conditions of a program exactly when it solves the system of weak
inequalities. -/
theorem isFeasible_iff_inequalityRows [DecidableEq J] [PartialOrder K] [IsOrderedRing K]
    {P : LinearProgram J E I K} {z : J → K} :
    P.IsFeasible z ↔ P.inequalityRows *ᵥ z ≤ P.inequalityRhs := by
  have eqs (e : E) : (P.inequalityRows *ᵥ z) (.inl e) = (P.eqRow *ᵥ z) e := rfl
  have negs (e : E) : (P.inequalityRows *ᵥ z) (.inr (.inl e)) = -(P.eqRow *ᵥ z) e :=
    congrFun (Matrix.neg_mulVec z P.eqRow) e
  have les (i : I) : (P.inequalityRows *ᵥ z) (.inr (.inr (.inl i))) = (P.leRow *ᵥ z) i := rfl
  have signs (j : J) : (P.inequalityRows *ᵥ z) (.inr (.inr (.inr j))) = -z j := by
    refine (congrFun (Matrix.neg_mulVec z (1 : Matrix J J K)) j).trans ?_
    rw [Pi.neg_apply, Matrix.one_mulVec]
  constructor
  · rintro ⟨nonneg, eq, le⟩ (e | e | i | j)
    · rw [eqs, eq]
      exact le_rfl
    · rw [negs, eq]
      exact le_rfl
    · rw [les]
      exact le i
    · rw [signs]
      exact neg_nonpos.mpr (nonneg j)
  · intro h
    refine ⟨fun j => ?_, funext fun e => le_antisymm ?_ ?_, fun i => ?_⟩
    · have := h (.inr (.inr (.inr j)))
      rw [signs] at this
      exact neg_nonpos.mp this
    · have := h (.inl e)
      rwa [eqs] at this
    · have := h (.inr (.inl e))
      rw [negs] at this
      exact neg_le_neg_iff.mp this
    · have := h (.inr (.inr (.inl i)))
      rwa [les] at this

end LinearProgram

end WhichStep.Basic.Feasibility

end

section

/-! ## Certificates of finite linear objective bounds -/

namespace WhichStep.Basic.Feasibility

open Matrix

/-- A nonnegative combination of constraint rows equals the objective row,
with right side equal to the certified upper bound. -/
def LinearObjectiveCertificate {I J K : Type*} [Fintype I] [Semiring K] [LE K]
    (A : Matrix I J K) (b : I → K) (c : J → K) (v : K) (y : I → K) : Prop :=
  0 ≤ y ∧ y ᵥ* A = c ∧ y ⬝ᵥ b = v

end WhichStep.Basic.Feasibility

end

section

/-! ## Tight rational certificates for attained finite linear optima -/

namespace WhichStep.Basic.Feasibility

open Matrix Filter
open scoped BigOperators Topology

variable {I J : Type*} [Fintype I] [Fintype J]

/-- A nonnegative objective certificate bounds the objective at every feasible point. -/
theorem LinearObjectiveCertificate.le_of_fit {K : Type*} [Semiring K] [PartialOrder K]
    [IsOrderedRing K] {A : Matrix I J K} {b y : I → K} {c x : J → K} {v : K}
    (certificate : LinearObjectiveCertificate A b c v y) (fit : A *ᵥ x ≤ b) :
    c ⬝ᵥ x ≤ v := by
  obtain ⟨positive, rows, value⟩ := certificate
  have bound := dotProduct_le_dotProduct_of_nonneg_left fit positive
  rwa [Matrix.dotProduct_mulVec, rows, value] at bound

/-- A direction satisfying all active constraints stays feasible for a
sufficiently small positive step. -/
private theorem exists_step_of_active_direction
    (A : Matrix I J ℝ) (b : I → ℝ) (x d : J → ℝ) (fit : A *ᵥ x ≤ b)
    (direction : ∀ i, (A *ᵥ x) i = b i → (A *ᵥ d) i ≤ 0) :
    ∃ t : ℝ, 0 < t ∧ A *ᵥ (x + t • d) ≤ b := by
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have rows : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, (A *ᵥ (x + t • d)) i ≤ b i := by
    apply eventually_all.mpr
    intro i
    simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases active : (A *ᵥ x) i = b i
    · exact pos.mono fun t ht => by
        rw [active]
        linarith [mul_nonpos_of_nonneg_of_nonpos ht.le (direction i active)]
    · have strict : (A *ᵥ x) i < b i := lt_of_le_of_ne (fit i) active
      have continuous : Continuous (fun t : ℝ => (A *ᵥ x) i + t * (A *ᵥ d) i) := by fun_prop
      have nearby : ∀ᶠ t : ℝ in 𝓝 0, (A *ᵥ x) i + t * (A *ᵥ d) i < b i :=
        continuous.continuousAt.eventually_lt continuousAt_const (by simpa using strict)
      exact (eventually_nhdsWithin_of_eventually_nhds nearby).mono fun _ ht => ht.le
  exact (pos.and rows).exists

/-- A finite rational linear system with an attained real linear maximum has
nonnegative rational dual weights giving the objective and its exact value. -/
theorem rationalLinearMaximum_tight_certificate
    (A : Matrix I J ℚ) (b : I → ℚ) (c : J → ℚ) (x : J → ℝ)
    (fit : A.map (Rat.castHom ℝ) *ᵥ x ≤ (Rat.castHom ℝ) ∘ b)
    (optimal : ∀ z : J → ℝ, A.map (Rat.castHom ℝ) *ᵥ z ≤ (Rat.castHom ℝ) ∘ b →
      ((Rat.castHom ℝ) ∘ c) ⬝ᵥ z ≤ ((Rat.castHom ℝ) ∘ c) ⬝ᵥ x) :
    ∃ y : I → ℚ, 0 ≤ y ∧ y ᵥ* A = c ∧
      (Rat.castHom ℝ) (y ⬝ᵥ b) = ((Rat.castHom ℝ) ∘ c) ⬝ᵥ x := by
  classical
  let cast := Rat.castHom ℝ
  let Aℝ := A.map cast
  let bℝ := cast ∘ b
  let cℝ := cast ∘ c
  let P (i : I) : Prop := (Aℝ *ᵥ x) i = bℝ i
  let Active := Subtype P
  let B : Matrix (Active ⊕ Unit) J ℚ := fun
    | .inl i => A i.val
    | .inr _ => fun j => -c j
  let rhs : Active ⊕ Unit → ℚ
    | .inl _ => 0
    | .inr _ => -1
  have impossible : ¬ LinearInequalityFeasible (B.map cast) (cast ∘ rhs) := by
    rintro ⟨d, hd⟩
    have direction (i : I) (hi : P i) : (Aℝ *ᵥ d) i ≤ 0 := by
      have ha := hd (.inl ⟨i, hi⟩)
      change (Aℝ *ᵥ d) i ≤ cast 0 at ha
      simpa only [map_zero] using ha
    have increases : 1 ≤ cℝ ⬝ᵥ d := by
      have hb := hd (.inr ())
      change (∑ j, cast (-c j) * d j) ≤ cast (-1) at hb
      simp only [map_neg, map_one, neg_mul, Finset.sum_neg_distrib] at hb
      exact neg_le_neg_iff.mp hb
    obtain ⟨t, ht, step⟩ := exists_step_of_active_direction Aℝ bℝ x d fit direction
    have notUp : cℝ ⬝ᵥ (x + t • d) ≤ cℝ ⬝ᵥ x := optimal _ step
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at notUp
    linarith [mul_pos ht (zero_lt_one.trans_le increases)]
  obtain ⟨w, hw⟩ := (linearInequality_real_infeasible_iff_rat_certificate B rhs).mp impossible
  let α := w (.inr ())
  have hα : 0 < α := by
    have neg := hw.2.2
    simpa [dotProduct, Fintype.sum_sum_type, rhs, α, mul_neg_one, neg_lt_zero] using neg
  have coeff (j : J) : (∑ i : Active, w (.inl i) * A i.val j) = α * c j := by
    have zero := congrFun hw.2.1 j
    simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, B] at zero
    linarith
  let weights (i : I) : ℚ := if h : P i then w (.inl ⟨i, h⟩) / α else 0
  have nonneg : 0 ≤ weights := by
    intro i
    unfold weights
    split_ifs
    · exact div_nonneg (hw.1 _) hα.le
    · exact le_rfl
  have supportSum (f : I → ℚ) :
      (∑ i, weights i * f i) = ∑ i : Active, (w (.inl i) / α) * f i.val := by
    let activeRows := Finset.univ.filter P
    have supported :
        (∑ i ∈ activeRows, weights i * f i) = ∑ i, weights i * f i := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hi
      have hinactive : ¬ P i := by simpa [activeRows] using hi
      simp [weights, hinactive]
    calc
      _ = ∑ i ∈ activeRows, weights i * f i := supported.symm
      _ = ∑ i : Active, weights i.val * f i.val := by
        exact Finset.sum_subtype (p := P) activeRows (by intro i; simp [activeRows]) _
      _ = _ := Finset.sum_congr rfl fun i _ => by simp [weights, i.property]
  have dual : weights ᵥ* A = c := by
    funext j
    change (∑ i, weights i * A i j) = c j
    rw [supportSum (fun i => A i j)]
    calc
      _ = ∑ i : Active, (w (.inl i) * A i.val j) / α :=
        Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i : Active, w (.inl i) * A i.val j) / α := (Finset.sum_div ..).symm
      _ = c j := by rw [coeff, mul_comm α, mul_div_cancel_right₀ _ hα.ne']
  have castDual : (cast ∘ weights) ᵥ* Aℝ = cℝ := by
    funext j
    change ((cast ∘ weights) ᵥ* A.map cast) j = cast (c j)
    rw [← RingHom.map_vecMul, dual]
  refine ⟨weights, nonneg, dual, ?_⟩
  change cast (weights ⬝ᵥ b) = cℝ ⬝ᵥ x
  rw [RingHom.map_dotProduct, ← castDual, ← Matrix.dotProduct_mulVec]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : P i
  · rw [show (Aℝ *ᵥ x) i = (cast ∘ b) i from h]
  · simp [Function.comp_apply, weights, h]

end WhichStep.Basic.Feasibility

end

section

/-! ## Independent supports of finite linear obstructions -/

namespace WhichStep.Basic.Feasibility

open Finset Matrix
open scoped BigOperators

variable {I J : Type*} [Fintype I] [Fintype J]

private theorem sum_support_restrict {M : Type*} [AddCommMonoid M]
    (s : Finset I) (f : I → M) (hf : ∀ i, i ∉ s → f i = 0) :
    (∑ i : s, f i.val) = ∑ i, f i := by
  change (∑ i ∈ s.attach, f i.val) = ∑ i, f i
  rw [Finset.sum_attach]
  exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hf i hi)

/-- An infeasible system has a mass-one Farkas obstruction supported on
linearly independent augmented rows. This works with arbitrary real bounds. -/
theorem exists_independent_linear_obstruction (A : Matrix I J ℝ) (b : I → ℝ)
    (infeasible : ¬ LinearInequalityFeasible A b) :
    ∃ (s : Finset I) (z : s → ℝ),
      LinearIndependent ℝ (fun i : s => (A i.val, (1 : ℝ))) ∧
      (∀ i, 0 ≤ z i) ∧ (∑ i, z i) = 1 ∧
      (∀ j, ∑ i, z i * A i.val j = 0) ∧ ∑ i, z i * b i.val < 0 := by
  classical
  let valid (y : I → ℝ) : Prop :=
    (∀ i, 0 ≤ y i) ∧ (∑ i, y i) = 1 ∧
      (∀ j, ∑ i, y i * A i j = 0) ∧ ∑ i, y i * b i < 0
  let support (y : I → ℝ) := Finset.univ.filter fun i => y i ≠ 0
  have initial : ∃ y, valid y := by
    obtain ⟨y, hy, hann, hneg⟩ :=
      (linearInequality_infeasible_iff_certificate A b).mp infeasible
    let T : ℝ := ∑ i, y i
    have hT : 0 < T := by
      have hnn : 0 ≤ T := Finset.sum_nonneg fun i _ => hy i
      by_contra! hn
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hy i)).mp (le_antisymm hn hnn)
      have : y = 0 := funext fun i => hz i (Finset.mem_univ _)
      simp [this] at hneg
    refine ⟨fun i => T⁻¹ * y i, fun i => mul_nonneg (inv_nonneg.mpr hT.le) (hy i), ?_, ?_, ?_⟩
    · rw [← Finset.mul_sum, inv_mul_cancel₀ hT.ne']
    · intro j
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, show (∑ i, y i * A i j) = 0 from congrFun hann j, mul_zero]
    · simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr hT) hneg
  have existsCard : ∃ n, ∃ y, valid y ∧ (support y).card = n := by
    obtain ⟨y, hy⟩ := initial
    exact ⟨_, y, hy, rfl⟩
  obtain ⟨y, hy, hcard⟩ := Nat.find_spec existsCard
  let s := support y
  have outside : ∀ i, i ∉ s → y i = 0 := by simp [s, support]
  have minimal (w : I → ℝ) (hw : valid w) : s.card ≤ (support w).card := by
    rw [show s.card = Nat.find existsCard from hcard]
    exact Nat.find_min' existsCard ⟨w, hw, rfl⟩
  refine ⟨s, fun i => y i.val, ?_, fun i => hy.1 i.val, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hn
    obtain ⟨i, hci⟩ := not_forall.mp hn
    let v : I → ℝ := fun j => if hj : j ∈ s then c ⟨j, hj⟩ else 0
    have vOn (j : s) : v j.val = c j := dite_eq_left j.property
    have vOff (j : I) (hj : j ∉ s) : v j = 0 := dite_eq_right hj
    have htot : ∑ j, v j = 0 := by
      rw [← sum_support_restrict s v vOff]
      let proj := LinearMap.snd ℝ (J → ℝ) ℝ
      simpa [proj, map_sum, vOn, Prod.smul_mk, smul_eq_mul] using congrArg proj hc
    have hcols (k : J) : ∑ j, v j * A j k = 0 := by
      rw [← sum_support_restrict s _ (fun j hj => by simp [vOff j hj])]
      let proj := (LinearMap.proj k).comp (LinearMap.fst ℝ (J → ℝ) ℝ)
      simpa [proj, map_sum, vOn, Prod.smul_mk, Pi.smul_apply, smul_eq_mul] using congrArg proj hc
    let sign : ℝ := if (∑ j, v j * b j) ≤ 0 then 1 else -1
    have signNe : sign ≠ 0 := by simp [sign]; split <;> norm_num
    let d : I → ℝ := fun j => sign * v j
    have dOff (j : I) (hj : j ∉ s) : d j = 0 := by simp [d, vOff j hj]
    have dTotal : ∑ j, d j = 0 := by simp only [d, ← Finset.mul_sum, htot, mul_zero]
    have dCols (k : J) : ∑ j, d j * A j k = 0 := by
      simp only [d, mul_assoc, ← Finset.mul_sum, hcols, mul_zero]
    have dCost : ∑ j, d j * b j ≤ 0 := by
      simp only [d, mul_assoc, ← Finset.mul_sum]
      dsimp [sign]
      split <;> linarith
    let neg := Finset.univ.filter fun j => d j < 0
    have negNonempty : neg.Nonempty := by
      by_contra he
      have nonneg (j : I) : 0 ≤ d j :=
        le_of_not_gt fun hj => he ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nonneg j)).mp dTotal
      exact (mul_ne_zero signNe (by rwa [vOn i])) (hz i.val (Finset.mem_univ _))
    obtain ⟨p, hp, hpmin⟩ := Finset.exists_min_image neg (fun j => y j / (-d j)) negNonempty
    have hpNeg := (Finset.mem_filter.mp hp).2
    have hpIn : p ∈ s := by
      by_contra hs
      exact hpNeg.ne (dOff p hs)
    let t : ℝ := y p / (-d p)
    have ht : 0 ≤ t := div_nonneg (hy.1 p) (by linarith)
    let w : I → ℝ := fun j => y j + t * d j
    have zeroAt : w p = 0 := by
      dsimp [w, t]
      field_simp [hpNeg.ne]
      ring
    have nonneg (j : I) : 0 ≤ w j := by
      by_cases h : d j < 0
      · have hratio : t ≤ y j / (-d j) :=
          hpmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have := (le_div_iff₀ (neg_pos.mpr h)).mp hratio
        dsimp [w]
        linarith
      · exact add_nonneg (hy.1 j) (mul_nonneg ht (le_of_not_gt h))
    have wValid : valid w := by
      refine ⟨nonneg, ?_, ?_, ?_⟩
      · simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, dTotal, mul_zero, add_zero, hy.2.1]
      · intro k
        simp only [w, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, dCols,
          mul_zero, add_zero, hy.2.2.1]
      · simp only [w, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
        have := mul_nonpos_of_nonneg_of_nonpos ht dCost
        linarith [hy.2.2.2]
    have contained : support w ⊆ s.erase p := by
      intro j hj
      have hnz := (Finset.mem_filter.mp hj).2
      refine Finset.mem_erase.mpr ⟨fun he => hnz (he ▸ zeroAt), ?_⟩
      by_contra hs
      exact hnz (by simp [w, outside j hs, dOff j hs])
    exact (not_lt_of_ge (minimal w wValid)) ((Finset.card_le_card contained).trans_lt
      (Finset.card_lt_card (Finset.erase_ssubset hpIn)))
  · rw [sum_support_restrict s y outside]
    exact hy.2.1
  · intro j
    rw [sum_support_restrict s (fun i => y i * A i j) (fun i hi => by simp [outside i hi])]
    exact hy.2.2.1 j
  · rw [sum_support_restrict s (fun i => y i * b i) (fun i hi => by simp [outside i hi])]
    exact hy.2.2.2

end WhichStep.Basic.Feasibility

end

section

/-! ## Cofactor bounds for sparse Farkas obstructions -/

namespace WhichStep.Basic.Feasibility

open Matrix Finset Module
open Probability (IsProbVec)
open scoped BigOperators

private theorem det_natAbs_bound {K : Type*} [Fintype K] [DecidableEq K]
    (D : Matrix K K ℤ) (B : ℕ) (h : ∀ i j, (D i j).natAbs ≤ B) :
    D.det.natAbs ≤ (Fintype.card K).factorial * B ^ Fintype.card K := by
  have step (σ : Equiv.Perm K) :
      (↑(Equiv.Perm.sign σ) * ∏ i, D (σ i) i : ℤ).natAbs ≤ B ^ Fintype.card K := by
    rw [Int.natAbs_mul]
    have hs : (↑(Equiv.Perm.sign σ) : ℤ).natAbs = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs, one_mul]
    have hprod : (∏ i, D (σ i) i).natAbs = ∏ i, (D (σ i) i).natAbs :=
      map_prod Int.natAbsHom _ _
    rw [hprod]
    calc
      _ ≤ ∏ _ : K, B := Finset.prod_le_prod (fun i _ => h (σ i) i)
      _ = _ := by simp
  rw [Matrix.det_apply']
  have sumBound (f : Equiv.Perm K → ℤ) : (∑ σ, f σ).natAbs ≤ ∑ σ, (f σ).natAbs := by
    have := Finset.abs_sum_le_sum_abs f (Finset.univ : Finset (Equiv.Perm K))
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, Nat.cast_sum]
    simpa only [Int.natCast_natAbs] using this
  refine (sumBound _).trans ((Finset.sum_le_sum fun σ _ => step σ).trans ?_)
  simp [Fintype.card_perm]

private theorem independent_rows_of_columns
    {I : Type*} [Fintype I] {k : ℕ} (A : Matrix I (Fin k) ℝ)
    (indep : LinearIndependent ℝ A.col) :
    ∃ pick : Fin k → I, LinearIndependent ℝ (A.row ∘ pick) := by
  have dimension : finrank ℝ (Submodule.span ℝ (Set.range A.row)) = k := by
    rw [← A.rank_eq_finrank_span_row, A.rank_eq_finrank_span_cols, finrank_span_eq_card indep,
      Fintype.card_fin]
  have basis := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range A.row)
  rw [dimension] at basis
  obtain ⟨f, inRows, _, independent⟩ := basis
  choose pick hpick using inRows
  exact ⟨pick, (show A.row ∘ pick = f from funext hpick) ▸ independent⟩

private theorem cofactor_scale {J : Type*} [Fintype J] {n : ℕ}
    (H : Matrix (Fin (n+1)) J ℤ) (z : Fin (n+1) → ℝ) (B : ℕ)
    (hB : ∀ i j, (H i j).natAbs ≤ B)
    (indep : LinearIndependent ℝ (fun i => ((fun j => (H i j : ℝ)), (1 : ℝ))))
    (probability : IsProbVec z)
    (annihilates : ∀ j, ∑ i, z i * (H i j : ℝ) = 0) :
    ∃ (q : ℝ) (p : Fin (n+1) → ℤ), 0 < q ∧
      (∀ i, 0 ≤ p i ∧ (p i).natAbs ≤ n.factorial * B ^ n ∧ (p i : ℝ) = q * z i) := by
  classical
  obtain ⟨nonnegative, mass⟩ := probability
  let A : Matrix (Option J) (Fin (n+1)) ℤ := fun j i => j.elim 1 (H i)
  let cast := Int.castRingHom ℝ
  let rhs : Option J → ℤ := fun j => j.elim 1 (fun _ => 0)
  let e := (LinearEquiv.prodComm ℝ (J → ℝ) ℝ).trans
    (LinearEquiv.piOptionEquivProd ℝ (M := fun _ : Option J => ℝ)).symm
  have hcols : LinearIndependent ℝ (A.map cast).col := by
    have h := indep.map' e.toLinearMap e.ker
    convert h using 1
    ext i j
    cases j <;> simp [A, cast, e, Matrix.col, Matrix.map, Matrix.of_apply, LinearEquiv.piOptionEquivProd]
  obtain ⟨pick, independent⟩ := independent_rows_of_columns (A.map cast) hcols
  let D : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := A.submatrix pick id
  let b : Fin (n+1) → ℤ := rhs ∘ pick
  have hD : (D.map cast).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (D.map cast)).mp
      (Matrix.linearIndependent_row_iff_isUnit.mp independent))
  have equation (i : Fin (n+1)) : ∑ j, z j * (D i j : ℝ) = (b i : ℝ) := by
    change (∑ j, z j * (A (pick i) j : ℝ)) = ((rhs (pick i) : ℤ) : ℝ)
    cases h : pick i with
    | none => simpa [A, rhs, h] using mass
    | some j => simpa [A, rhs, h] using annihilates j
  have pickUnique : Function.Injective pick :=
    Function.Injective.of_comp independent.injective
  have found : ∃ i, pick i = none := by
    by_contra! absent
    have bzero (i : Fin (n+1)) : (b i : ℝ) = 0 := by
      cases h : pick i with
      | none => exact (absent i h).elim
      | some j => simp [b, rhs, h]
    have mapped : (D.map cast) *ᵥ z = 0 := by
      ext i
      simpa [Matrix.mulVec, dotProduct, cast, mul_comm, bzero i] using equation i
    have : z = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det (D.map cast)).mpr (isUnit_iff_ne_zero.mpr hD)))
      (mapped.trans (Matrix.mulVec_zero _).symm)
    simp [this] at mass
  obtain ⟨row, atNone⟩ := found
  have bsingle (i : Fin (n+1)) : b i = if i = row then 1 else 0 := by
    by_cases h : i = row
    · simp [b, rhs, h, atNone]
    · have hsome : pick i ≠ none := fun he => h (pickUnique (he.trans atNone.symm))
      cases he : pick i with
      | none => exact (hsome he).elim
      | some j => simp [b, rhs, h, he]
  let q := |(D.map cast).det|
  let p : Fin (n+1) → ℤ := fun i => ((D.updateCol i b).det.natAbs : ℤ)
  refine ⟨q, p, abs_pos.mpr hD, fun i => ⟨by positivity, ?_, ?_⟩⟩
  · let M := (D.updateCol i b).submatrix row.succAbove i.succAbove
    have expansion : (D.updateCol i b).det = (-1) ^ (row.val + i.val) * M.det := by
      rw [Matrix.det_succ_column _ i, Finset.sum_eq_single row]
      · simp [bsingle, M]
      · intro j _ hj
        simp [bsingle, hj]
      · simp
    have mBound (a k : Fin n) : (M a k).natAbs ≤ B := by
      have hrow : pick (row.succAbove a) ≠ none := fun he =>
        (Fin.succAbove_ne row a) (pickUnique (he.trans atNone.symm))
      cases he : pick (row.succAbove a) with
      | none => exact (hrow he).elim
      | some j =>
        change ((D.updateCol i b) (row.succAbove a) (i.succAbove k)).natAbs ≤ B
        rw [Matrix.updateCol_ne (Fin.succAbove_ne i k)]
        change (A (pick (row.succAbove a)) (i.succAbove k)).natAbs ≤ B
        rw [he]
        exact hB (i.succAbove k) j
    simpa only [p, Int.natAbs_natCast, expansion, Int.natAbs_mul, Int.natAbs_pow,
      Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul, Fintype.card_fin] using det_natAbs_bound M B mBound
  · have castUpdated : (D.updateCol i b).map cast =
        (D.map cast).updateCol i (fun k => ∑ j, z j • (D.map cast) k j) := by
      ext k j
      by_cases hj : j = i
      · subst j
        simpa [cast, smul_eq_mul] using (equation k).symm
      · simp [Matrix.updateCol_ne hj]
    have numerator : ((D.updateCol i b).det : ℝ) = z i * (D.map cast).det := by
      rw [Int.cast_det]
      change ((D.updateCol i b).map cast).det = _
      rw [castUpdated, Matrix.det_updateCol_sum, smul_eq_mul]
    change (((D.updateCol i b).det.natAbs : ℤ) : ℝ) = _
    rw [Int.cast_natCast, Nat.cast_natAbs, Int.cast_abs, numerator, abs_mul, abs_of_nonneg (nonnegative i)]
    exact mul_comm _ _

variable {I J : Type*} [Fintype I] [Fintype J]

private theorem independent_augmented_card {A : Matrix I J ℝ} {s : Finset I}
    (indep : LinearIndependent ℝ (fun i : s => (A i.val, (1 : ℝ)))) :
    s.card ≤ A.rank + 1 := by
  let W := Submodule.span ℝ (Set.range A.row)
  let lifted (i : s) : W × ℝ := (⟨A i.val, Submodule.subset_span ⟨i.val, rfl⟩⟩, 1)
  let f : W × ℝ →ₗ[ℝ] (J → ℝ) × ℝ :=
    (W.subtype.comp (LinearMap.fst ℝ W ℝ)).prod (LinearMap.snd ℝ W ℝ)
  have h : LinearIndependent ℝ (f ∘ lifted) := indep
  have bound := (LinearIndependent.of_comp f h).fintype_card_le_finrank
  simpa [W, Module.finrank_prod, ← A.rank_eq_finrank_span_row] using bound

/-- Sparse cofactors of the augmented hidden-coordinate matrix give bounded
integer weights for a real residual vector. -/
theorem boundedIntegralLinearAlternative : BoundedIntegralLinearAlternative := by
  intro I J _ _ H r B
  dsimp only
  intro hB
  classical
  let A := H.map (Int.castRingHom ℝ)
  constructor
  · intro infeasible
    obtain ⟨s, z, hi, hn, hz, ha, hv⟩ := exists_independent_linear_obstruction A r infeasible
    have sNonempty : s.Nonempty := by
      by_contra h
      let _ : IsEmpty s := ⟨fun i => h ⟨i.val, i.property⟩⟩
      simp at hz
    have sk : ∃ n, s.card = n+1 := Nat.exists_eq_succ_of_ne_zero sNonempty.card_ne_zero
    obtain ⟨n, hnCard⟩ := sk
    let e : Fin (n+1) ≃ s := (Finset.equivFinOfCardEq hnCard).symm
    let rows : Matrix (Fin (n+1)) J ℤ := fun i j => H (e i).val j
    have rowsIndep : LinearIndependent ℝ (fun i => ((fun j => (rows i j : ℝ)), (1 : ℝ))) :=
      hi.comp e e.injective
    have hmass : ∑ i, z (e i) = 1 := (Equiv.sum_comp e z).trans hz
    have hzero (j : J) : ∑ i, z (e i) * (rows i j : ℝ) = 0 :=
      (Equiv.sum_comp e (fun i : s => z i * A i.val j)).trans (ha j)
    obtain ⟨q, weights, hq, hweights⟩ :=
      cofactor_scale rows (z ∘ e) B (fun i j => hB _ j) rowsIndep ⟨fun i => hn (e i), hmass⟩ hzero
    let p : s → ℤ := weights ∘ e.symm
    have pscale (i : s) : (p i : ℝ) = q * z i := by
      simpa [p] using (hweights (e.symm i)).2.2
    refine ⟨s, p, independent_augmented_card hi, ?_, ?_, ?_⟩
    · intro i
      simpa [p, hnCard] using ⟨(hweights (e.symm i)).1, (hweights (e.symm i)).2.1⟩
    · intro j
      exact_mod_cast (show ∑ i : s, (p i : ℝ) * (H i.val j : ℝ) = 0 by
        simp_rw [pscale, mul_assoc]
        have hj : (∑ i : s, z i * (H i.val j : ℝ)) = 0 := ha j
        rw [← Finset.mul_sum, hj, mul_zero])
    · simp_rw [pscale, mul_assoc]
      rw [← Finset.mul_sum]
      exact mul_neg_of_pos_of_neg hq hv
  · rintro ⟨s, p, _, hp, ha, hv⟩ ⟨x, hx⟩
    let R : Matrix s J ℝ := fun i j => A i.val j
    have cert : LinearInequalityCertificate R (r ∘ Subtype.val) (fun i => (p i : ℝ)) := by
      refine ⟨fun i => ?_, funext fun j => ?_, hv⟩
      · change (0 : ℝ) ≤ (p i : ℝ)
        exact_mod_cast (hp i).1
      · change (∑ i : s, (p i : ℝ) * (H i.val j : ℝ)) = 0
        exact_mod_cast (ha j)
    exact cert.not_feasible ⟨x, fun i => hx i.val⟩

end WhichStep.Basic.Feasibility

end

section

/-! Enumerate bounded integral projections and intersect their induced closed
half-lines using rational arithmetic.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace WhichStep.Basic.Feasibility

open Matrix

private def combinedCut {I : Type*} (a : I → ℤ) (b : I → ℚ)
    {s : Finset I} (p : s → ℤ) [Fintype s] : ℤ × ℚ :=
  (∑ i, p i * a i.val, ∑ i, (p i : ℚ) * b i.val)

/-- Enumerate all valid row combinations on at most one more row than the
number of hidden columns, using the cofactor bound at each support size.
Testing integer column cancellation keeps the algorithm independent of rank. -/
def boundedProjectionCuts {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (H : Matrix I J ℤ) (a : I → ℤ) (b : I → ℚ) (B : ℕ) : Finset (ℤ × ℚ) :=
  (Finset.univ.powerset.filter (fun s : Finset I => s.card ≤ Fintype.card J + 1)).biUnion fun s =>
    let cap := (s.card - 1).factorial * B ^ (s.card - 1)
    ((Finset.univ : Finset (s → Fin (cap + 1))).filter fun p =>
      ∀ j, ∑ i, ((p i).val : ℤ) * H i.val j = 0).image fun p =>
        combinedCut a b (fun i => ((p i).val : ℤ))

private theorem combinedCut_residual {I : Type*} (a : I → ℤ) (b : I → ℚ)
    {s : Finset I} [Fintype s] (p : s → ℤ) (t : ℝ) :
    (∑ i, (p i : ℝ) * ((b i.val : ℝ) - (a i.val : ℝ) * t)) =
      ((combinedCut a b p).2 : ℝ) - ((combinedCut a b p).1 : ℝ) * t := by
  simp only [combinedCut, mul_sub, ← mul_assoc, Finset.sum_sub_distrib, Finset.sum_mul,
    Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Int.cast_sum, Int.cast_mul]

/-- Testing every enumerated cut is equivalent to feasibility at the supplied
real target. Smaller supports from the cofactor theorem are present in the
enumeration even though the algorithm never computes real rank. -/
theorem boundedProjectionCuts_iff {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (H : Matrix I J ℤ) (a : I → ℤ) (b : I → ℚ) (B : ℕ)
    (entry : ∀ i j, (H i j).natAbs ≤ B) (t : ℝ) :
    (∀ c ∈ boundedProjectionCuts H a b B, (c.1 : ℝ) * t ≤ (c.2 : ℝ)) ↔
      LinearInequalityFeasible (H.map (Int.castRingHom ℝ))
        (fun i => (b i : ℝ) - (a i : ℝ) * t) := by
  classical
  let R := H.map (Int.castRingHom ℝ)
  let r (i : I) : ℝ := (b i : ℝ) - (a i : ℝ) * t
  have excludes (s : Finset I) (p : s → ℤ) (nonneg : ∀ i, 0 ≤ p i)
      (annihilates : ∀ j, ∑ i, p i * H i.val j = 0)
      (bad : ((combinedCut a b p).2 : ℝ) < ((combinedCut a b p).1 : ℝ) * t) :
      ¬ LinearInequalityFeasible R r := by
    let S : Matrix s J ℝ := R.submatrix Subtype.val id
    have hcut : LinearInequalityCertificate S (r ∘ Subtype.val) (fun i => (p i : ℝ)) := by
      refine ⟨fun i => ?_, funext fun j => ?_, ?_⟩
      · change (0 : ℝ) ≤ (p i : ℝ)
        exact_mod_cast nonneg i
      · change (∑ i, (p i : ℝ) * (H i.val j : ℝ)) = 0
        exact_mod_cast annihilates j
      · change (∑ i, (p i : ℝ) * ((b i.val : ℝ) - (a i.val : ℝ) * t)) < 0
        rw [combinedCut_residual]
        exact sub_neg.mpr bad
    intro feasible
    obtain ⟨z, hz⟩ := feasible
    exact hcut.not_feasible ⟨z, fun i => hz i.val⟩
  constructor
  · intro all
    by_contra infeasible
    obtain ⟨s, p, rank, weights, zero, residual⟩ :=
      (boundedIntegralLinearAlternative H r B entry).mp infeasible
    have size : s.card ≤ Fintype.card J + 1 :=
      rank.trans (Nat.add_le_add_right R.rank_le_card_width 1)
    let cap := (s.card - 1).factorial * B ^ (s.card - 1)
    let code (i : s) : Fin (cap + 1) := ⟨(p i).natAbs, Nat.lt_succ_of_le (weights i).2⟩
    have decoded : (fun i : s => ((code i).val : ℤ)) = p := by
      funext i
      exact Int.natAbs_of_nonneg (weights i).1
    have decodedAt (i : s) : ((code i).val : ℤ) = p i := congrFun decoded i
    have mem : combinedCut a b p ∈ boundedProjectionCuts H a b B := by
      apply Finset.mem_biUnion.mpr
      refine ⟨s, by simp [size], Finset.mem_image.mpr ⟨code, ?_, by rw [decoded]⟩⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by simpa only [decodedAt] using zero⟩
    have neg := residual
    change (∑ i, (p i : ℝ) * ((b i.val : ℝ) - (a i.val : ℝ) * t)) < 0 at neg
    rw [combinedCut_residual] at neg
    exact (not_lt_of_ge (all _ mem)) (sub_neg.mp neg)
  · intro feasible c hc
    obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨code, good, rfl⟩ := Finset.mem_image.mp hs
    by_contra! bad
    exact excludes s (fun i => ((code i).val : ℤ))
      (fun _ => Int.natCast_nonneg _) (Finset.mem_filter.mp good).2 bad feasible

end WhichStep.Basic.Feasibility

end

section

/-! ## Short primal and dual witnesses

Apply the integral alternative to a separating system for a cone membership
problem. Apply this in turn to primal feasibility, dual feasibility and
zero gap as one nonnegative representation. Its single homogenizing coordinate
is the common denominator of both witnesses.
-/

namespace WhichStep.Basic.Feasibility

open Matrix

universe u v

variable {I : Type u} {J : Type v} [Fintype I] [Fintype J]

/-- A linear image in one dimension of an integral polyhedron is closed.
The proof uses the finite half-line representation of the projection. -/
theorem isClosed_integral_objective (A : Matrix I J ℤ) (b : I → ℤ) (c : J → ℤ)
    {B : ℕ} (ha : ∀ i j, (A i j).natAbs ≤ B) (hc : ∀ j, (c j).natAbs ≤ B) :
    IsClosed {v : ℝ | ∃ x : J → ℝ,
      A.map (Int.castRingHom ℝ) *ᵥ x ≤ (fun i => (b i : ℝ)) ∧
      (fun j => (c j : ℝ)) ⬝ᵥ x = v} := by
  classical
  let H : Matrix (I ⊕ Bool) J ℤ := Matrix.of fun i j =>
    Sum.elim (fun k => A k j) (fun s => if s then c j else -c j) i
  let a : I ⊕ Bool → ℤ := Sum.elim (fun _ => 0) (fun s => if s then -1 else 1)
  let r : I ⊕ Bool → ℚ := Sum.elim (fun i => b i) (fun _ => 0)
  have small (i j) : (H i j).natAbs ≤ B := by
    rcases i with i|s
    · exact ha i j
    · cases s <;> simp [H,hc]
  let T := boundedProjectionCuts H a r B
  have eq : {v : ℝ | ∃ x : J → ℝ,
      A.map (Int.castRingHom ℝ) *ᵥ x ≤ (fun i => (b i : ℝ)) ∧
      (fun j => (c j : ℝ)) ⬝ᵥ x = v} =
      ⋂ t ∈ T, {v : ℝ | (t.1 : ℝ) * v ≤ (t.2 : ℝ)} := by
    ext v
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    rw [boundedProjectionCuts_iff H a r B small]
    refine exists_congr fun x => ?_
    constructor
    · rintro ⟨fit,rfl⟩ (i|s)
      · simpa [H,r,a,mulVec,dotProduct] using fit i
      · cases s <;> simp [H,r,a,mulVec,dotProduct,neg_mul,Finset.sum_neg_distrib]
    · intro fit
      refine ⟨fun i => ?_,le_antisymm ?_ ?_⟩
      · simpa [H,r,a,mulVec,dotProduct] using fit (.inl i)
      · simpa [H,r,a,mulVec,dotProduct] using fit (.inr true)
      · simpa [H,r,a,mulVec,dotProduct,neg_mul,Finset.sum_neg_distrib] using fit (.inr false)
  rw [eq]
  exact isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_le (continuous_const.mul continuous_id) continuous_const

/-- The number of bits in the cofactor bound is polynomial even when the
dimensions vary. -/
theorem cofactorLimit_bits (n B : ℕ) :
    (cofactorLimit n B).size ≤ (n.size + B.size) * n + 1 := by
  apply Nat.size_le.mpr
  rw [pow_succ,pow_mul,pow_add]
  have h : cofactorLimit n B ≤ (2 ^ n.size * 2 ^ B.size) ^ n := by
    rw [mul_pow]
    exact Nat.mul_le_mul ((Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left
      (Nat.lt_size_self n).le n)) (Nat.pow_le_pow_left (Nat.lt_size_self B).le n)
  have hh : 0 < (2 ^ n.size * 2 ^ B.size) ^ n := by positivity
  omega

/-- Nonnegative combinations giving an integral vector always have a
nonnegative integral representation after multiplication by a small integer. -/
theorem bounded_cone_representation (H : Matrix I J ℤ) (c : J → ℤ)
    {B : ℕ} (hB : 0 < B) (hH : ∀ i j, (H i j).natAbs ≤ B) (hc : ∀ j, (c j).natAbs ≤ B)
    (x : I → ℝ) (hx : 0 ≤ x)
    (hxc : x ᵥ* H.map (Int.castRingHom ℝ) = fun j => (c j : ℝ)) :
    ∃ (d : ℤ) (w : I → ℤ), 0 < d ∧ d.natAbs ≤ cofactorLimit (Fintype.card J) B ∧
      (∀ i, 0 ≤ w i ∧ (w i).natAbs ≤ cofactorLimit (Fintype.card J) B) ∧ w ᵥ* H = d • c := by
  classical
  let F : Matrix (I ⊕ Unit) J ℤ := Matrix.of fun i j =>
    Sum.elim (fun k => H k j) (fun _ => -c j) i
  let r : I ⊕ Unit → ℝ := Sum.elim (fun _ => 0) (fun _ => -1)
  have small (i : I ⊕ Unit) (j : J) : (F i j).natAbs ≤ B := by
    rcases i with i|i
    · exact hH i j
    · simpa [F] using hc j
  have impossible : ¬ LinearInequalityFeasible (F.map (Int.castRingHom ℝ)) r := by
    rintro ⟨z,hz⟩
    have le : H.map (Int.castRingHom ℝ) *ᵥ z ≤ 0 := fun i => hz (.inl i)
    have cert : LinearObjectiveCertificate (H.map (Int.castRingHom ℝ)) 0
        (fun j => (c j : ℝ)) 0 x := ⟨hx,hxc,dotProduct_zero _⟩
    have lower := hz (.inr ())
    change ∑ j, ((-c j : ℤ) : ℝ) * z j ≤ -1 at lower
    simp only [Int.cast_neg,neg_mul,Finset.sum_neg_distrib] at lower
    have upper := cert.le_of_fit le
    unfold dotProduct at upper
    linarith
  obtain ⟨s,p,rank,hp,zero,negative⟩ :=
    (boundedIntegralLinearAlternative F r B small).mp impossible
  have size : s.card - 1 ≤ Fintype.card J :=
    Nat.sub_le_iff_le_add.mpr (rank.trans (Nat.add_le_add_right
      (F.map (Int.castRingHom ℝ)).rank_le_card_width _))
  let v (i : I ⊕ Unit) : ℤ := if hi : i ∈ s then p ⟨i,hi⟩ else 0
  have bounds (i : I ⊕ Unit) : 0 ≤ v i ∧ (v i).natAbs ≤ cofactorLimit (Fintype.card J) B := by
    unfold v
    split
    next hi => exact ⟨(hp ⟨i,hi⟩).1, (hp ⟨i,hi⟩).2.trans
      (Nat.mul_le_mul (Nat.factorial_le size) (Nat.pow_le_pow_right hB size))⟩
    next => simp
  have sum (f : I ⊕ Unit → ℤ) : (∑ i, v i * f i) = ∑ i : s, p i * f i.val := by
    calc
      _ = ∑ i ∈ s, v i * f i := (Finset.sum_subset (Finset.subset_univ s)
        (fun i _ hi => by simp [v,hi])).symm
      _ = ∑ i : s, v i.val * f i.val := Finset.sum_subtype s (by simp) _
      _ = _ := Finset.sum_congr rfl fun i _ => by simp [v,i.property]
  have pos : 0 < v (.inr ()) := by
    by_contra n
    have eq := le_antisymm (le_of_not_gt n) (bounds (.inr ())).1
    have h : ∑ i : s, (p i : ℝ) * r i.val = 0 := by
      apply Finset.sum_eq_zero
      rintro ⟨i|u,hi⟩ _
      · simp [r]
      · have hu : p ⟨.inr u,hi⟩ = 0 := by simpa [v,hi] using eq
        simp [hu]
    exact negative.ne h
  refine ⟨v (.inr ()),fun i => v (.inl i),pos,(bounds _).2,fun i => bounds _,?_⟩
  funext j
  have eq := (sum fun i => F i j).trans (zero j)
  simp [F,Fintype.sum_sum_type] at eq
  change ∑ i, v (.inl i) * H i j = v (.inr ()) * c j
  linarith

/-- The joint system has nonnegative columns for primal variables, primal
slacks and dual weights. Its final equation sets the duality gap to zero. -/
theorem boundedLinearOptimum : BoundedLinearOptimum.{u,v} := by
  classical
  intro I J _ _ A b c B hB hA hb hc H r w x hx fit best
  let A' := A.map (Int.castRingHom ℚ)
  let b' := fun i => (b i : ℚ)
  let c' := fun j => (c j : ℚ)
  let cast := Rat.castHom ℝ
  have aa : A'.map cast = H := by ext; simp [A',H,cast]
  have bb : cast ∘ b' = r := by ext; simp [b',r,cast]
  have cc : cast ∘ c' = w := by ext; simp [c',w,cast]
  obtain ⟨u,nn,eq,value⟩ := rationalLinearMaximum_tight_certificate A' b' c' x
    (by rw [aa,bb]; exact fit) (by rw [aa,bb,cc]; exact best)
  let y := cast ∘ u
  have yn : 0 ≤ y := fun i => (Rat.cast_nonneg (K := ℝ)).mpr (nn i)
  have ye : y ᵥ* H = w := by
    rw [← aa,← cc]
    funext j
    change ((cast ∘ u) ᵥ* A'.map cast) j = cast (c' j)
    rw [← cast.map_vecMul,eq]
  have yb : y ⬝ᵥ r = w ⬝ᵥ x := by
    rw [← bb,← cc,show y = cast ∘ u from rfl,← cast.map_dotProduct]
    exact value
  let F : Matrix (J ⊕ I ⊕ I) (I ⊕ J ⊕ Unit) ℤ := Matrix.of
    (Sum.elim (fun j => Sum.elim (fun i => A i j) (Sum.elim (fun _ => 0) (fun _ => c j)))
      (Sum.elim (fun i => Sum.elim (fun i' => if i = i' then 1 else 0) (fun _ => 0))
        (fun i => Sum.elim (fun _ => 0) (Sum.elim (A i) (fun _ => -b i)))))
  let t : I ⊕ J ⊕ Unit → ℤ := Sum.elim b (Sum.elim c (fun _ => 0))
  let z : J ⊕ I ⊕ I → ℝ := Sum.elim x (Sum.elim (r - H *ᵥ x) y)
  have small (i j) : (F i j).natAbs ≤ B := by
    rcases i with j'|i|i <;> rcases j with i'|j|_ <;>
      simp [F,hA,hb,hc]
    split <;> simp
    omega
  have st (i) : (t i).natAbs ≤ B := by rcases i with i|j|k <;> simp [t,hb,hc]
  have zn : 0 ≤ z := by
    rintro (j|i|i)
    · exact hx j
    · exact sub_nonneg.mpr (fit i)
    · exact yn i
  have ze : z ᵥ* F.map (Int.castRingHom ℝ) = fun i => (t i : ℝ) := by
    funext e
    rcases e with i|j|_
    · simp [F,t,z,Matrix.vecMul,dotProduct,Fintype.sum_sum_type,mul_ite]
      simp [H,r,Matrix.mulVec,dotProduct,mul_comm]
    · simpa [F,t,z,H,w,Matrix.vecMul,dotProduct,Fintype.sum_sum_type] using congrFun ye j
    · simp [F,t,z,Matrix.vecMul,dotProduct,Fintype.sum_sum_type]
      rw [dotProduct_comm] at yb
      simp only [w,r,dotProduct] at yb
      simpa [mul_comm,sub_eq_add_neg] using sub_eq_zero.mpr yb.symm
  obtain ⟨d,l,hd,sd,sl,tl⟩ := bounded_cone_representation F t hB small st z zn ze
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_unit,← Nat.add_assoc] at sd sl
  refine ⟨d,fun j => l (.inl j),fun i => l (.inr (.inr i)),hd,sd,
    fun j => sl _,fun i => sl _,?_,?_,?_⟩
  · intro i
    have eq' := congrFun tl (.inl i)
    simp [F,t,Matrix.vecMul,dotProduct,Fintype.sum_sum_type,mul_ite] at eq'
    change ∑ j, A i j * l (.inl j) ≤ d * b i
    rw [← eq']
    simpa [mul_comm] using le_add_of_nonneg_right (a := ∑ j, l (.inl j) * A i j)
      (sl (.inr (.inl i))).1
  · funext j
    simpa [F,t,Matrix.vecMul,dotProduct,Fintype.sum_sum_type] using congrFun tl (.inr (.inl j))
  · have eq' := congrFun tl (.inr (.inr ()))
    simp [F,t,Matrix.vecMul,dotProduct,Fintype.sum_sum_type] at eq'
    simpa [dotProduct,mul_comm] using eq_of_sub_eq_zero (by
      rw [sub_eq_add_neg]; exact eq' : (∑ j, l (.inl j) * c j) -
        (∑ i, l (.inr (.inr i)) * b i) = 0)

end WhichStep.Basic.Feasibility

end
