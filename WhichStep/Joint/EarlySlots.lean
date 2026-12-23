module

public import WhichStep.Joint.EarlySlotsStatement
public import WhichStep.Replay.RescuePlansSampler

/-! # A common slot for an arbitrary number of active groups -/

@[expose] public section

namespace WhichStep.Joint.EarlySlots

open Basic.Probability
open Replay
open scoped Finset

noncomputable section

variable {X G Z : Type} [Fintype X] [DecidableEq X] [Fintype G] [DecidableEq G]
  [Fintype Z] {M N n : ℕ} {δ : ℝ} {A : X → Set (G → ℝ)} {d : X → (Fin M → G) → ℝ}

omit [Fintype G] in
private theorem slot_share (σ : Fin M → G) (g : G) :
    pushMass σ (uniformVec (Fin M)) g = (#{j | σ j = g} : ℝ) / M := by
  simp only [pushMass, uniformVec_apply, Fintype.card_fin, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one_div]

omit [Fintype X] [DecidableEq X] in
theorem exists_charge (hM : 0 < M) (hN : 0 < N) (ne : ∀ x, (A x).Nonempty)
    (comp : ∀ x, IsCompact (A x)) (law : ∀ x, ∀ π ∈ A x, IsProbVec π) :
    ∃ d : X → (Fin M → G) → ℝ, RoundedCharge A N d := by
  let : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let f (σ : Fin M → G) (p : G → ℝ) := totalVariation p (pushMass σ (uniformVec (Fin M)))
  have nearest (x : X) (σ : Fin M → G) : ∃ π ∈ A x, IsMinOn (f σ) (A x) π := by
    apply (comp x).exists_isMinOn (ne x)
    apply Continuous.continuousOn
    unfold f totalVariation
    fun_prop
  choose π hπ best using nearest
  refine ⟨fun x σ => (⌈(N : ℝ) * f σ (π x σ)⌉₊ : ℝ) / N, fun x σ =>
    ⟨π x σ, hπ x σ, best x σ, rfl, by positivity, ?_⟩⟩
  have bound : f σ (π x σ) ≤ 1 :=
    totalVariation_le_one (law x _ (hπ x σ)) (isProbVec_pushMass σ isProbVec_uniformVec)
  apply (div_le_one (by exact_mod_cast hN : 0 < (N : ℝ))).mpr
  exact_mod_cast Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg N) bound :
    (N : ℝ) * f σ (π x σ) ≤ N)

omit [Fintype X] [DecidableEq X] in
theorem RoundedCharge.upper (hd : RoundedCharge A N d) (hN : 0 < N)
    (x : X) (σ : Fin M → G) {π : G → ℝ} (mem : π ∈ A x) :
    d x σ ≤ totalVariation π (pushMass σ (uniformVec (Fin M))) + 1 / N := by
  obtain ⟨p, _, best, eq, _⟩ := hd x σ
  rw [eq]
  have pos : 0 < (N : ℝ) := by exact_mod_cast hN
  apply le_trans (b := totalVariation p (pushMass σ (uniformVec (Fin M))) + 1 / N)
  · apply (div_le_iff₀ pos).mpr
    rw [add_mul, div_mul_cancel₀ _ pos.ne', mul_comm _ (N : ℝ)]
    have nn := totalVariation_nonneg p (pushMass σ (uniformVec (Fin M)))
    exact (Nat.ceil_lt_add_one (mul_nonneg pos.le nn)).le
  · exact add_le_add_left (best mem) _

omit [Fintype X] [DecidableEq X] in
private theorem correction_rows (hd : RoundedCharge A N d)
    (hM : 0 < M) (hN : 0 < N) (law : ∀ x, ∀ π ∈ A x, IsProbVec π)
    (x : X) (σ : Fin M → G) :
    ∃ R : Fin M → G → ℝ, IsRowStochastic R ∧
      (fun g => (∑ j, R j g) / M) ∈ A x ∧ 1 - d x σ ≤ (∑ j, R j (σ j)) / M := by
  obtain ⟨π, mem, _, eq, _⟩ := hd x σ
  have hπ := law x π mem
  have pos : 0 < (N : ℝ) := by exact_mod_cast hN
  have ht : totalVariation π (pushMass σ (uniformVec (Fin M))) ≤ d x σ := by
    rw [eq, le_div_iff₀ pos, mul_comm]
    exact Nat.le_ceil _
  let : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have he := isProbVec_pushMass σ isProbVec_uniformVec
  rw [totalVariation_eq (hπ.sum_eq_one.trans he.sum_eq_one.symm), hπ.sum_eq_one] at ht
  have cover : 1 - d x σ ≤ ∑ g, min (∑ b with some b = some g, π b)
      ((#{j | σ j = g} : ℝ) / M) := by
    simp only [Option.some.injEq, Finset.sum_filter, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, ← slot_share]
    linarith
  obtain ⟨R, hR, cap, matchMass⟩ := exists_rows_of_cover hM hπ.nonneg hπ.sum_eq_one.ge
    some σ cover
  have tot : ∑ g, (∑ j, R j g) / (M : ℝ) = ∑ g, π g := by
    rw [← Finset.sum_div, Finset.sum_comm, hπ.sum_eq_one]
    simp only [(hR _).sum_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    exact div_self (by positivity)
  have same : (fun g => (∑ j, R j g) / M) = π := funext fun g =>
    (Finset.sum_eq_sum_iff_of_le fun b _ => cap b).mp tot g (Finset.mem_univ _)
  refine ⟨R, hR, same.symm ▸ mem, ?_⟩
  simpa [Finset.sum_filter] using matchMass

private theorem corrected_cost {R : X → Fin M → G → ℝ} (hM : 0 < M)
    (hR : ∀ x, IsRowStochastic (R x)) (σ : Fin M → X → G)
    (matchMass : ∀ x, 1 - d x (fun j => σ j x) ≤ (∑ j, R x j (σ j x)) / M)
    (s : Finset X) (c : (X → G) → ℝ) (range : ∀ y, c y ∈ Set.Icc (0 : ℝ) 1)
    (agree : ∀ y y', (∀ x ∈ s, y x = y' x) → c y = c y') :
    ∑ y, placeTable R y * c y ≤ (∑ j, c (σ j)) / M + ∑ x ∈ s, d x (fun j => σ j x) := by
  let miss (j : Fin M) (x : X) (g : G) := if g = σ j x then (0 : ℝ) else 1
  have point (j : Fin M) (y : X → G) :
      c y ≤ c (σ j) + ∑ x ∈ s, miss j x (y x) := by
    by_cases h : ∀ x ∈ s, y x = σ j x
    · rw [agree y _ h]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun x hx => by simp [miss, h x hx])
    push Not at h
    obtain ⟨x, hx, different⟩ := h
    have lb : miss j x (y x) ≤ ∑ x ∈ s, miss j x (y x) :=
      Finset.single_le_sum (f := fun b => miss j b (y b)) (fun _ _ => by
        unfold miss; split <;> norm_num) hx
    rw [show miss j x (y x) = 1 by simp [miss, different]] at lb
    exact (range y).2.trans (lb.trans (le_add_of_nonneg_left (range _).1))
  have off (j : Fin M) (x : X) :
      ∑ g, R x j g * miss j x g = 1 - R x j (σ j x) := by
    rw [← (hR x j).sum_eq_one, eq_sub_iff_add_eq]
    have eq : R x j (σ j x) = ∑ g, if g = σ j x then R x j g else 0 := by simp
    rw [eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro g _
    by_cases hg : g = σ j x <;> simp [miss, hg]
  have each (j : Fin M) :
      ∑ y, tensor (fun x => R x j) y * c y ≤ c (σ j) + ∑ x ∈ s, (1 - R x j (σ j x)) := by
    have row := fun x => hR x j
    have prod := isProbVec_tensor row
    calc
      _ ≤ ∑ y, tensor (fun x => R x j) y * (c (σ j) + ∑ x ∈ s, miss j x (y x)) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (point j y) (prod.nonneg y)
      _ = _ := by
        simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
          prod.sum_eq_one, one_mul]
        rw [Finset.sum_comm]
        exact congrArg (c (σ j) + ·) (Finset.sum_congr rfl fun x _ =>
          (sum_tensor_mul_eval row x (miss j x)).trans (off j x))
  have pos : 0 < (M : ℝ) := by exact_mod_cast hM
  rw [sum_placeTable_mul]
  refine le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => each j) pos.le) ?_
  rw [Finset.sum_add_distrib, add_div]
  apply add_le_add_right
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sub_div, div_self pos.ne']
  linarith [matchMass x]

/-- A single corrected law works for every distribution of the early answers. -/
theorem RoundedCharge.realize (hd : RoundedCharge A N d) (hM : 0 < M) (hN : 0 < N)
    (law : ∀ x, ∀ π ∈ A x, IsProbVec π) (S : Z → Finset X) (C : Z → (X → G) → ℝ)
    (range : ∀ z y, C z y ∈ Set.Icc (0 : ℝ) 1)
    (agree : ∀ z y y', (∀ x ∈ S z, y x = y' x) → C z y = C z y') (σ : Fin M → X → G) :
    ∃ q, Admits A q ∧ ∀ p, IsProbVec p → vectorCost p C q ≤ slotCost p S C d σ := by
  choose R hR mem close using fun x => correction_rows hd hM hN law x (fun j => σ j x)
  refine ⟨placeTable R, ⟨isProbVec_placeTable hM hR, fun x => ?_⟩, fun p hp => ?_⟩
  · rw [show pushMass (fun y => y x) (placeTable R) = (fun g => (∑ j, R x j g) / M) from
        funext (pushMass_placeTable hR x)]
    exact mem x
  · exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (corrected_cost hM hR σ close (S z) (C z) (range z) (agree z)) (hp.nonneg z)

private theorem expected_charge (hd : RoundedCharge A N d) (hM : 0 < M) (hN : 0 < N)
    {q : (X → G) → ℝ} (hq : Admits A q) (x : X) :
    ∑ σ : Fin M → X → G, tensor (fun _ => q) σ * d x (fun j => σ j x) ≤
      √(Fintype.card G / (M : ℝ)) / 2 + 1 / N := by
  let u := tensor fun _ : Fin M => q
  have hu : IsProbVec u := isProbVec_tensor fun _ => hq.1
  let f := fun y : X → G => y x
  let π := pushMass f q
  have hπ : IsProbVec π := isProbVec_pushMass f hq.1
  let : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let overlap (σ : Fin M → X → G) := ∑ g, min (π g) ((#{j | σ j x = g} : ℝ) / M)
  have charge (σ : Fin M → X → G) : d x (fun j => σ j x) ≤ 1 - overlap σ + 1 / N := by
    have h := hd.upper hN x (fun j => σ j x) (hq.2 x)
    have image := isProbVec_pushMass (fun j => σ j x) isProbVec_uniformVec
    rw [totalVariation_eq (hπ.sum_eq_one.trans image.sum_eq_one.symm), hπ.sum_eq_one] at h
    simp only [slot_share] at h
    exact h
  have large : 1 - √(Fintype.card G / (M : ℝ)) / 2 ≤ ∑ σ, u σ * overlap σ :=
    one_sub_le_mean_overlap hq.1 f hM
  calc
    _ ≤ ∑ σ, u σ * (1 - overlap σ + 1 / N) := Finset.sum_le_sum fun σ _ =>
      mul_le_mul_of_nonneg_left (charge σ) (hu.nonneg σ)
    _ ≤ _ := by
      simp only [mul_add, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        hu.sum_eq_one, ← Finset.sum_mul, one_mul]
      linarith

omit [DecidableEq G] in
private theorem expected_area (hM : 0 < M) {q : (X → G) → ℝ} (hq : IsProbVec q)
    (c : (X → G) → ℝ) :
    ∑ σ : Fin M → X → G, tensor (fun _ => q) σ * ((∑ j, c (σ j)) / M) =
      ∑ y, q y * c y := by
  classical
  simp only [← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [sum_tensor_mul_eval (fun _ => hq) _ c, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

omit [DecidableEq G] in
private theorem error_budget (hM : 0 < M) (hN : 0 < N) (pos : 0 < δ)
    (large : (n : ℝ) ^ 2 * Fintype.card G ≤ δ ^ 2 * M) (fine : (n : ℝ) ≤ δ * N) :
    (n : ℝ) * (√(Fintype.card G / (M : ℝ)) / 2 + 1 / N) ≤ 3 * δ / 2 := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have sqrt_bound : (n : ℝ) * √(Fintype.card G / (M : ℝ)) ≤ δ := by
    have bound : ((n : ℝ) * √(Fintype.card G / (M : ℝ))) ^ 2 ≤ δ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc]
      exact (div_le_iff₀ hm).mpr large
    nlinarith
  have round : (n : ℝ) / N ≤ δ := (div_le_iff₀ hn).mpr fine
  rw [mul_add, mul_one_div, ← mul_div_assoc]
  linarith

/-- One schedule suffices for the average over the early law. The expected area term
is unchanged, while the expected charges use at most `n` marginal error bounds. -/
theorem RoundedCharge.schedule (hd : RoundedCharge A N d) (hM : 0 < M) (hN : 0 < N)
    (pos : 0 < δ) (large : (n : ℝ) ^ 2 * Fintype.card G ≤ δ ^ 2 * M)
    (fine : (n : ℝ) ≤ δ * N) (S : Z → Finset X) (C : Z → (X → G) → ℝ)
    (small : ∀ z, (S z).card ≤ n) {p : Z → ℝ} (hp : IsProbVec p)
    {q : (X → G) → ℝ} (hq : Admits A q) :
    ∃ σ, slotCost p S C d σ ≤ vectorCost p C q + 3 * δ / 2 := by
  let u := tensor fun _ : Fin M => q
  have hu : IsProbVec u := isProbVec_tensor fun _ => hq.1
  let base (σ : Fin M → X → G) (z : Z) := (∑ j, C z (σ j)) / M
  let fee (σ : Fin M → X → G) (z : Z) := ∑ x ∈ S z, d x (fun j => σ j x)
  have total (z : Z) : ∑ σ, u σ * fee σ z ≤ 3 * δ / 2 := by
    simp only [fee, Finset.mul_sum]
    rw [Finset.sum_comm]
    let b := √(Fintype.card G / (M : ℝ)) / 2 + 1 / N
    have b0 : 0 ≤ b := by unfold b; positivity
    calc
      _ ≤ ∑ _ ∈ S z, b := Finset.sum_le_sum fun x _ => expected_charge hd hM hN hq x
      _ ≤ (n : ℝ) * b := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast small z) b0
      _ ≤ _ := error_budget hM hN pos large fine
  have estimate (z : Z) :
      ∑ σ, u σ * (base σ z + fee σ z) ≤ ∑ y, q y * C z y + 3 * δ / 2 := by
    simp only [mul_add, Finset.sum_add_distrib]
    exact add_le_add (expected_area hM hq.1 (C z)).le (total z)
  have joint : ∑ σ, u σ * slotCost p S C d σ ≤ vectorCost p C q + 3 * δ / 2 := by
    change ∑ σ, u σ * ∑ z, p z * (base σ z + fee σ z) ≤ _
    rw [show (∑ σ, u σ * ∑ z, p z * (base σ z + fee σ z)) =
        ∑ z, p z * ∑ σ, u σ * (base σ z + fee σ z) by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ =>
        Finset.sum_congr rfl fun σ _ => mul_left_comm _ _ _]
    calc
      _ ≤ ∑ z, p z * (∑ y, q y * C z y + 3 * δ / 2) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (estimate z) (hp.nonneg z)
      _ = _ := by
        simp only [vectorCost, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          hp.sum_eq_one, one_mul]
  have : Nonempty (Fin M → X → G) := hu.nonempty
  obtain ⟨σ, best⟩ := Finite.exists_min (slotCost p S C d)
  exact ⟨σ, (hu.le_average best).trans joint⟩

theorem commonSchedules : CommonSchedules := by
  intro X G Z _ _ _ _ _ M N n δ hM hN pos large fine A ne comp law
  obtain ⟨d, hd⟩ := exists_charge hM hN ne comp law
  refine ⟨d, hd, ?_⟩
  intro S C small range agree
  exact ⟨hd.realize hM hN law S C range agree,
    fun _ hp _ hq => hd.schedule hM hN pos large fine S C small hp hq⟩

end

end WhichStep.Joint.EarlySlots
