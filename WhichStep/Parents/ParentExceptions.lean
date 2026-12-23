module

public import WhichStep.Parents.ParentDisagreement
public import WhichStep.Parents.ParentExplorationStatement

/-! # Units with many settings that the known inputs do not explain

Let `R` be the known inputs. The best prediction of an answer from the values on `R` errs on some
settings, the exceptions. `Unsettled f R β` says that every prediction errs with probability at
least `β`. Two facts connect this with a search that compares pairs of settings.

* Many exceptions: a random setting has on average many completions with another answer
  (`sqrt_le_mean_contrast`). So an attempt on such a unit gains a lot.
* Few exceptions: if two settings agree on `R` and have different answers, then at one of the two
  fewer than `β 2^m` of the missing true inputs fail to change the answer, where `m` is the number
  of all true inputs (`few_insensitive`). So exploring both settings finds the rest of them.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset Basic.Probability

variable {I Y : Type*} [Fintype I] [DecidableEq I]
  {f : (I → Bool) → Y} {S R : Finset I} {β : ℝ}

/-- Every prediction from the inputs in `R` errs at a uniform setting with probability at least
`β`. -/
def Unsettled (f : (I → Bool) → Y) (R : Finset I) (β : ℝ) : Prop :=
  ∀ g : (I → Bool) → Y, DependsOn g (R : Set I) →
    β ≤ eventMass (uniformVec (I → Bool)) {x | f x ≠ g x}

/-- The chance that a uniform completion of the values of `y` on `R` has another answer than `y`. -/
noncomputable def contrast (f : (I → Bool) → Y) (R : Finset I) (y : I → Bool) : ℝ :=
  eventMass (uniformVec (I → Bool)) {x | f (R.piecewise y x) ≠ f y}

/-- More known inputs allow better predictions. -/
theorem Unsettled.anti {R' : Finset I} (h : Unsettled f R' β) (sub : R ⊆ R') : Unsettled f R β :=
  fun g dep => h g fun _ _ eq => dep fun i hi => eq i (sub hi)

/-- The true inputs explain everything. -/
theorem not_unsettled (dep : DependsOn f (S : Set I)) (hβ : 0 < β) : ¬ Unsettled f S β :=
  fun h => hβ.not_ge ((h f dep).trans_eq (by simp))

theorem contrast_nonneg (f : (I → Bool) → Y) (R : Finset I) (y : I → Bool) :
    0 ≤ contrast f R y :=
  eventMass_nonneg isProbVec_uniformVec.nonneg _

/-- The contrast depends on `y` only through its values on `R` and its answer. -/
theorem contrast_congr {y z : I → Bool} (eq : ∀ i ∈ R, y i = z i) :
    contrast f R z = eventMass (uniformVec (I → Bool)) {x | f (R.piecewise y x) ≠ f z} := by
  have (x : I → Bool) : R.piecewise y x = R.piecewise z x := by
    funext i
    by_cases hi : i ∈ R
    · rw [piecewise_eq_of_mem _ _ _ hi, piecewise_eq_of_mem _ _ _ hi, eq i hi]
    · rw [piecewise_eq_of_notMem _ _ _ hi, piecewise_eq_of_notMem _ _ _ hi]
  simp only [contrast, this]

/-- For each pattern on `R` take a completion with the least contrast. Its answer is a prediction
from `R`. -/
private theorem exists_best (f : (I → Bool) → Y) (R : Finset I) :
    ∃ best : (I → Bool) → I → Bool, (∀ y, ∀ i ∈ R, best y i = y i) ∧
      (∀ y z, (∀ i ∈ R, y i = z i) → best y = best z) ∧
      ∀ y, contrast f R (best y) ≤ contrast f R y := by
  have min (y : I → Bool) : ∃ a, ∀ a', contrast f R (R.piecewise y a) ≤
      contrast f R (R.piecewise y a') := by
    obtain ⟨a, -, ha⟩ :=
      exists_min_image univ (fun a => contrast f R (R.piecewise y a)) univ_nonempty
    exact ⟨a, fun a' => ha a' (mem_univ a')⟩
  choose a ha using min
  have base {y z : I → Bool} (eq : ∀ i ∈ R, y i = z i) (x : I → Bool) :
      R.piecewise y x = R.piecewise z x := by
    funext i
    by_cases hi : i ∈ R <;> simp [hi, eq]
  let b (y : I → Bool) : I → Bool := R.piecewise y fun _ => false
  have hb (y : I → Bool) : ∀ i ∈ R, b y i = y i := fun i hi => piecewise_eq_of_mem _ _ _ hi
  refine ⟨fun y => R.piecewise (b y) (a (b y)), fun y i hi => ?_, fun y z eq => ?_, fun y => ?_⟩
  · simp only [piecewise_eq_of_mem _ _ _ hi, hb y i hi]
  · have : b y = b z := base eq _
    simp only [this]
  · have := ha (b y) y
    rwa [base (hb y) y, piecewise_same] at this

/-- **Many exceptions.** If every prediction from `R` errs with probability at least `β`, then the
square root of the contrast is on average at least `√(β / 2^|R|)`. -/
theorem sqrt_le_mean_contrast (h : Unsettled f R β) :
    √(β / 2 ^ #R) ≤ ∑ y, uniformVec (I → Bool) y * √(contrast f R y) := by
  classical
  have law := isProbVec_uniformVec (α := I → Bool)
  obtain ⟨best, agree, same, least⟩ := exists_best f R
  set e : (I → Bool) → ℝ := fun y => contrast f R (best y) with he
  have e0 (y : I → Bool) : 0 ≤ e y := contrast_nonneg ..
  have mean : ∑ y, uniformVec (I → Bool) y * e y =
      eventMass (uniformVec (I → Bool)) {y | f y ≠ f (best y)} := by
    have inner (y : I → Bool) : e y = ∑ x, uniformVec (I → Bool) x *
        (if f (R.piecewise y x) ≠ f (best (R.piecewise y x)) then 1 else 0) := by
      rw [he]
      dsimp only
      rw [contrast_congr (y := y) fun i hi => (agree y i hi).symm, eventMass_def]
      refine sum_congr rfl fun x _ => ?_
      simp only [Set.mem_ofPred_eq]
      rw [same (R.piecewise y x) y fun i hi => piecewise_eq_of_mem _ _ _ hi]
      split_ifs <;> simp
    simp only [inner]
    rw [sum_uniform_piecewise R fun z => if f z ≠ f (best z) then (1 : ℝ) else 0, eventMass_def]
    exact sum_congr rfl fun y _ => by
      simp only [Set.mem_ofPred_eq]
      split_ifs <;> simp
  have big : β ≤ ∑ y, uniformVec (I → Bool) y * e y :=
    mean ▸ h _ fun y z eq => congrArg f (same y z eq)
  set m := ∑ y, uniformVec (I → Bool) y * e y
  have m0 : 0 ≤ m := sum_nonneg fun y _ => mul_nonneg (law.nonneg y) (e0 y)
  have top (y : I → Bool) : e y ≤ 2 ^ #R * m := by
    have cell : 1 / 2 ^ #R * e y ≤ m := by
      rw [← uniform_pattern_mass R y, lawOn, sum_filter, sum_mul]
      refine sum_le_sum fun z _ => ?_
      split_ifs with hz
      · have : e z = e y := by simp only [he, same z y hz]
        rw [this]
      · rw [zero_mul]
        exact mul_nonneg (law.nonneg z) (e0 z)
    have p : (0 : ℝ) < 2 ^ #R := by positivity
    calc e y = 2 ^ #R * (1 / 2 ^ #R * e y) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left cell p.le
  have root : √(m / 2 ^ #R) ≤ ∑ y, uniformVec (I → Bool) y * √(e y) := by
    rcases m0.eq_or_lt with zero | pos
    · rw [← zero, zero_div, Real.sqrt_zero]
      exact sum_nonneg fun y _ => mul_nonneg (law.nonneg y) (Real.sqrt_nonneg _)
    have p : (0 : ℝ) < 2 ^ #R := by positivity
    have q : 0 < √(2 ^ #R * m) := Real.sqrt_pos.mpr (mul_pos p pos)
    have each (y : I → Bool) : e y / √(2 ^ #R * m) ≤ √(e y) := by
      rw [div_le_iff₀ q]
      calc e y = √(e y) * √(e y) := (Real.mul_self_sqrt (e0 y)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (top y)) (Real.sqrt_nonneg _)
    calc √(m / 2 ^ #R) = m / √(2 ^ #R * m) := by
          rw [Real.sqrt_div m0, Real.sqrt_mul p.le]
          have a := Real.sqrt_pos.mpr p
          have b := Real.sqrt_pos.mpr pos
          field_simp
          exact Real.sq_sqrt m0
      _ = ∑ y, uniformVec (I → Bool) y * (e y / √(2 ^ #R * m)) := by
          simp only [← mul_div_assoc, ← sum_div]
          rfl
      _ ≤ _ := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (each y) (law.nonneg y)
  refine (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right big (by positivity))).trans
    (root.trans (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (least y)) (law.nonneg y)))

/-- **Few exceptions.** Let the answers depend only on `S ⊇ R` and let some prediction from `R` err
with probability less than `β`. If two settings agree on `R` and have different answers, then at
one of them fewer than `β 2^|S|` of the inputs in `S \ R` leave the answer unchanged. -/
theorem few_insensitive [DecidableEq Y] (dep : DependsOn f (S : Set I)) (known : R ⊆ S)
    (few : ¬ Unsettled f R β) {x y : I → Bool} (agree : ∀ i ∈ R, x i = y i) (ne : f x ≠ f y) :
    (#((S \ R) \ sensitive f x) : ℝ) < β * 2 ^ #S ∨
      (#((S \ R) \ sensitive f y) : ℝ) < β * 2 ^ #S := by
  unfold Unsettled at few
  push Not at few
  obtain ⟨g, depg, small⟩ := few
  have wrong (c : I → Bool) (hc : f c ≠ g c) :
      (#((S \ R) \ sensitive f c) : ℝ) < β * 2 ^ #S := by
    let flip (i : I) : I → Bool := Function.update c i (!c i)
    let cell (i : I) : Finset (I → Bool) := univ.filter fun z => ∀ j ∈ S, z j = flip i j
    have mass (i : I) : ∑ z ∈ cell i, uniformVec (I → Bool) z = 1 / 2 ^ #S := by
      rw [← uniform_pattern_mass S (flip i), lawOn]
    have disj : (((S \ R) \ sensitive f c : Finset I) : Set I).PairwiseDisjoint cell := by
      intro i hi j hj hij
      refine disjoint_left.mpr fun z hz hz' => ?_
      have hiS : i ∈ S := (mem_sdiff.mp (mem_sdiff.mp hi).1).1
      have a := (mem_filter.mp hz).2 i hiS
      have b := (mem_filter.mp hz').2 i hiS
      rw [a] at b
      simp only [flip, Function.update_self, Function.update_of_ne hij] at b
      cases h : c i <;> simp [h] at b
    have inside : ∀ i ∈ (S \ R) \ sensitive f c, ∀ z ∈ cell i, f z ≠ g z := by
      intro i hi z hz
      obtain ⟨hSR, ins⟩ := mem_sdiff.mp hi
      have hz := (mem_filter.mp hz).2
      have f1 : f z = f c := by
        rw [dep (show ∀ j ∈ S, z j = flip i j from hz)]
        by_contra h
        exact ins (mem_filter.mpr ⟨mem_univ i, h⟩)
      have g1 : g z = g c := depg fun j hj => by
        rw [hz j (known hj)]
        exact Function.update_of_ne (ne_of_mem_of_not_mem hj (mem_sdiff.mp hSR).2) _ _
      rwa [f1, g1]
    have total : (#((S \ R) \ sensitive f c) : ℝ) * (1 / 2 ^ #S) ≤
        eventMass (uniformVec (I → Bool)) {z | f z ≠ g z} := by
      calc _ = ∑ i ∈ (S \ R) \ sensitive f c, ∑ z ∈ cell i, uniformVec (I → Bool) z := by
            simp only [mass, sum_const, nsmul_eq_mul]
        _ = ∑ z ∈ ((S \ R) \ sensitive f c).biUnion cell, uniformVec (I → Bool) z :=
            (sum_biUnion disj).symm
        _ ≤ ∑ z with f z ≠ g z, uniformVec (I → Bool) z := by
            refine sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ =>
              (uniformVec_pos z).le
            obtain ⟨i, hi, hz⟩ := mem_biUnion.mp hz
            exact mem_filter.mpr ⟨mem_univ z, inside i hi z hz⟩
        _ = _ := (eventMass_eq_sum_filter _ {z | f z ≠ g z}).symm
    have := total.trans_lt small
    rwa [mul_one_div, div_lt_iff₀ (by positivity)] at this
  by_cases hx : f x = g x
  · exact Or.inr (wrong y fun hy => ne (hx.trans ((depg agree).trans hy.symm)))
  · exact Or.inl (wrong x hx)

/-! ### The mass of units with many exceptions -/

section Mass

variable {U : Type*} [Fintype U] {F : U → (I → Bool) → Y} {w : U → ℝ}

/-- The probability that a unit is unsettled at the known set `R`. -/
noncomputable def unsettledMass (F : U → (I → Bool) → Y) (w : U → ℝ) (β : ℝ) (R : Finset I) : ℝ :=
  eventMass w {u | Unsettled (F u) R β}

theorem unsettledMass_nonneg (law : IsProbVec w) : 0 ≤ unsettledMass F w β R :=
  eventMass_nonneg law.nonneg _

/-- The mass of unsettled units decreases while the search goes on. -/
theorem unsettledMass_anti (law : IsProbVec w) {R' : Finset I} (sub : R ⊆ R') :
    unsettledMass F w β R' ≤ unsettledMass F w β R :=
  eventMass_mono law.nonneg fun _ h => Unsettled.anti h sub

/-- When all parents are known, no unit is unsettled. -/
theorem unsettledMass_eq_zero (law : IsProbVec w) (dep : ∀ u, 0 < w u → DependsOn (F u) (S : Set I))
    (hβ : 0 < β) : unsettledMass F w β S = 0 := by
  classical
  rw [unsettledMass, eventMass_def]
  refine sum_eq_zero fun u _ => ?_
  rcases (law.nonneg u).eq_or_lt with zero | pos
  · rw [← zero, ite_self]
  · exact ite_eq_right (not_unsettled (dep u pos) hβ)

end Mass

end WhichStep.Parents
