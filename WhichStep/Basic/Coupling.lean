module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import WhichStep.Basic.OraclePrediction

/-! # Joint laws with given marginals -/

@[expose] public section

section

/-! Sharp conditional laws over finite couplings.
The entries below are real and need not sum to one. This lets the same
construction apply inside a prefix block without dividing by its total mass.
-/

namespace WhichStep.Basic.Coupling

open Probability (IsCoupling)
open Probability (IsProbVec)

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- A proposed joint row is attained exactly when it has the required row total
and is dominated pointwise by the column masses. -/
theorem sharp_row {p : X → ℝ} {q r : Y → ℝ} (hp : ∀ x, 0 ≤ p x)
    (mass : ∑ x, p x = ∑ y, q y) (x₀ : X) :
    (∃ J, IsCoupling p q J ∧ J x₀ = r) ↔
      (∀ y, 0 ≤ r y ∧ r y ≤ q y) ∧ ∑ y, r y = p x₀ := by
  classical
  constructor
  · rintro ⟨J, h, rfl⟩
    exact ⟨fun y => ⟨h.nonneg _ _, h.le_right x₀ y⟩,
      h.row _⟩
  · rintro ⟨hr, total⟩
    let single : X → ℝ := fun i => if i = x₀ then p x₀ else 0
    have single_sum : ∑ i, single i = p x₀ := by simp [single]
    have p' : ∀ i, 0 ≤ p i - single i := by
      intro i; by_cases eq : i = x₀ <;> simp [single, eq, hp]
    have balance : ∑ i, (p i - single i) = ∑ j, (q j - r j) := by
      simp only [Finset.sum_sub_distrib, single_sum, mass, total]
    obtain ⟨K, hK⟩ := Probability.exists_coupling p' (fun y => sub_nonneg.mpr (hr y).2) balance
    have zeroRow (j : Y) : K x₀ j = 0 := by
      apply le_antisymm _ (hK.nonneg _ _)
      simpa [hK.row, single] using hK.le_left x₀ j
    refine ⟨fun i j => K i j + if i = x₀ then r j else 0, ?_, ?_⟩
    · refine ⟨fun i j => add_nonneg (hK.nonneg i j) (by split <;> simp_all), ?_, ?_⟩
      · intro i; by_cases eq : i = x₀ <;> simp [Finset.sum_add_distrib, hK.row, total, single, eq]
      · intro j; simp [Finset.sum_add_distrib, hK.col]
    · funext j; simp [zeroRow]

/-- Sharp set of conditional laws in a free coupling block, including the
prompt-edit case. Normalization only needs a positive factual row. -/
theorem sharp_conditional_law {p : X → ℝ} {q r : Y → ℝ} (hp : ∀ i, 0 ≤ p i)
    (mass : ∑ i, p i = ∑ j, q j) (x : X) (pos : 0 < p x) :
    (∃ J, IsCoupling p q J ∧ ∀ y, J x y / p x = r y) ↔
      (∀ y, 0 ≤ r y ∧ r y ≤ q y / p x) ∧ ∑ y, r y = 1 := by
  have eqrow (J : X → Y → ℝ) :
      (∀ y, J x y / p x = r y) ↔ J x = fun y => r y * p x := by
    simp only [funext_iff, div_eq_iff pos.ne']
  have cancel (t : ℝ) : t * p x = p x ↔ t = 1 := by
    constructor
    · intro h; exact mul_right_cancel₀ pos.ne' (h.trans (one_mul _).symm)
    · rintro rfl; simp
  simp only [eqrow, sharp_row hp mass x, ← Finset.sum_mul, ← le_div_iff₀ pos,
    mul_nonneg_iff_of_pos_right pos, cancel]

omit [Fintype Y] in
/-- Scale the capacity of a finite event to any prescribed mass up to its total. -/
private theorem carve (q : Y → ℝ) (hq : ∀ j, 0 ≤ q j) (s : Finset Y)
    (t : ℝ) (ht : 0 ≤ t) (bound : t ≤ ∑ j ∈ s, q j) :
    ∃ r : Y → ℝ, (∀ j, 0 ≤ r j ∧ r j ≤ q j) ∧ ∑ j ∈ s, r j = t := by
  let b := ∑ j ∈ s, q j
  have hb : 0 ≤ b := Finset.sum_nonneg fun j _ => hq j
  by_cases zero : b = 0
  · have ht0 : t = 0 := le_antisymm (bound.trans zero.le) ht
    exact ⟨fun _ => 0, fun j => ⟨le_rfl, hq j⟩, by simp [ht0]⟩
  have pos : 0 < b := lt_of_le_of_ne hb (Ne.symm zero)
  have scale : t / b ≤ 1 := (div_le_one pos).2 bound
  refine ⟨fun j => (t / b) * q j, fun j => ⟨mul_nonneg (div_nonneg ht hb) (hq j),
    by simpa using mul_le_mul_of_nonneg_right scale (hq j)⟩, ?_⟩
  rw [← Finset.mul_sum]
  exact div_mul_cancel₀ t zero

/-- Sharp eventwise bounds, expressed in joint mass. Every point of the closed
interval is realized, including at zero or unit marginal event probability. -/
theorem sharp_event_mass {p : X → ℝ} {q : Y → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (mass : ∑ i, p i = ∑ j, q j) (x : X) (s : Finset Y) (t : ℝ) :
    (∃ J, IsCoupling p q J ∧ ∑ j ∈ s, J x j = t) ↔
      max 0 (p x - ((∑ j, q j) - ∑ j ∈ s, q j)) ≤ t ∧ t ≤ min (p x) (∑ j ∈ s, q j) := by
  classical
  have splitMass (f : Y → ℝ) : (∑ j ∈ s, f j) + ∑ j ∈ sᶜ, f j = ∑ j, f j :=
    Finset.sum_add_sum_compl s f
  constructor
  · rintro ⟨J, h, rfl⟩
    have cap (u : Finset Y) : ∑ j ∈ u, J x j ≤ ∑ j ∈ u, q j := by
      apply Finset.sum_le_sum
      intro j _; exact h.le_right x j
    have nonneg (u : Finset Y) : 0 ≤ ∑ j ∈ u, J x j := Finset.sum_nonneg fun j _ => h.nonneg x j
    have row := splitMass (J x)
    rw [h.row] at row
    exact ⟨max_le (nonneg s) (by linarith [cap sᶜ, splitMass q]),
      le_min (by linarith [nonneg sᶜ]) (cap s)⟩
  · rintro ⟨lower, upper⟩
    obtain ⟨inside, hI, sumI⟩ := carve q hq s t ((le_max_left ..).trans lower) (upper.trans (min_le_right ..))
    have out_nonneg : 0 ≤ p x - t := sub_nonneg.mpr (upper.trans (min_le_left ..))
    have out_cap : p x - t ≤ ∑ j ∈ sᶜ, q j := by
      have := (le_max_right ..).trans lower; linarith [splitMass q]
    obtain ⟨outside, hO, sumO⟩ := carve q hq sᶜ (p x - t) out_nonneg out_cap
    let r := fun j => if j ∈ s then inside j else outside j
    have ri : ∑ j ∈ s, r j = t := by
      rw [← sumI]; exact Finset.sum_congr rfl (fun j hj => by simp [r, hj])
    have ro : ∑ j ∈ sᶜ, r j = p x - t := by
      rw [← sumO]; exact Finset.sum_congr rfl (fun j hj => by simp [r, Finset.mem_compl.mp hj])
    have total : ∑ j, r j = p x := by linarith [splitMass r]
    obtain ⟨J, hJ, hr⟩ := (sharp_row hp mass x (r := r)).mpr
      ⟨fun j => by by_cases hj : j ∈ s <;> simp [r, hj, hI, hO], total⟩
    exact ⟨J, hJ, by rw [hr]; exact ri⟩

/-- The sharp conditional event interval: over couplings of `p` and `q`, the
conditional probability of an event `s` given row `x` takes exactly the values
between `max 0 (1 - (1 - q(s)) / p x)` and `min 1 (q(s) / p x)`. This applies in a
normalized residual block or directly to prompt edits. -/
theorem sharp_event_probability {p : X → ℝ} {q : Y → ℝ} (hp : IsProbVec p)
    (hq : IsProbVec q)
    (x : X) (pos : 0 < p x) (s : Finset Y) (v : ℝ) :
    (∃ J, IsCoupling p q J ∧ (∑ j ∈ s, J x j) / p x = v) ↔
      max 0 (1 - (1 - ∑ j ∈ s, q j) / p x) ≤ v ∧ v ≤ min 1 ((∑ j ∈ s, q j) / p x) := by
  obtain ⟨hp, normp⟩ := hp
  obtain ⟨hq, normq⟩ := hq
  simp only [div_eq_iff pos.ne', sharp_event_mass hp hq (normp.trans normq.symm) x s, normq,
    max_le_iff, le_min_iff, le_div_iff₀ pos, ← div_le_iff₀ pos]
  field_simp [pos.ne']
  simp only [max_le_iff, mul_nonneg_iff_of_pos_left pos]

end WhichStep.Basic.Coupling

end

section

/-! ## Token kernels with nonnegative and normalized rows -/

namespace WhichStep.Basic.Coupling.HardEdit

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A normalised token kernel (`WhichStep.Basic.Sequence.TokenKernel`) bundled with its
nonnegativity and normalisation. Time is the length of the history. -/
structure Kernels (V : Type*) [Fintype V] where
  prob : Sequence.TokenKernel V
  nonneg : ∀ h a, 0 ≤ prob h a
  normalized : ∀ h, ∑ a, prob h a = 1

end WhichStep.Basic.Coupling.HardEdit

end

section

/-! ## The probability of an event under a bounded change of the law

Let `q` be a probability vector and `0 < α ≤ 1`. The laws `r` with `r s ≤ q s / α` give an event of
probability `b` under `q` any probability between `max 0 (1 - (1 - b) / α)` and `min 1 (b / α)`, and
these two ends are attained (`indicator_cvar`).
-/

namespace WhichStep.Basic.Coupling.HardEdit

open Probability (IsProbVec)

variable {G V S : Type*} [Fintype G] [Fintype V] [Fintype S]
  [DecidableEq G] [DecidableEq V] [DecidableEq S]

omit [DecidableEq S] in
/-- For the indicator of a finite event, the minimum and maximum expectation
over the CVaR risk envelope are precisely the endpoints
`max 0 (1 - (1 - b) / α)` and `min 1 (b / α)` of the sharp event interval.
The infimum and supremum are attained, including empty and full events. -/
theorem indicator_cvar {q : S → ℝ} (hq : IsProbVec q)
    {α : ℝ} (ha : 0 < α) (ha1 : α ≤ 1) (B : Finset S) :
    let b := ∑ s ∈ B, q s
    let risk := {v | ∃ r : S → ℝ, ((∀ s, 0 ≤ r s ∧ r s ≤ q s / α) ∧ ∑ s, r s = 1) ∧ ∑ s ∈ B, r s = v}
    IsLeast risk (max 0 (1-(1-b)/α)) ∧ IsGreatest risk (min 1 (b/α)) ∧
      sInf risk = max 0 (1-(1-b)/α) ∧ sSup risk = min 1 (b/α) := by
  obtain ⟨hq, norm⟩ := hq
  classical
  let b := ∑ s ∈ B, q s
  let risk := {v | ∃ r : S → ℝ, ((∀ s, 0 ≤ r s ∧ r s ≤ q s / α) ∧ ∑ s, r s = 1) ∧ ∑ s ∈ B, r s = v}
  let p : Bool → ℝ := fun i => if i then 1-α else α
  have hp (i) : 0 ≤ p i := by cases i <;> simp [p, ha.le, ha1]
  have normp : ∑ i, p i = 1 := by simp [p]
  have poly (r : S → ℝ) := sharp_conditional_law (r := r) hp (normp.trans norm.symm) false ha
  have eq : risk = Set.Icc (max 0 (1-(1-b)/α)) (min 1 (b/α)) := by
    ext v
    refine Iff.trans ?_ (sharp_event_probability ⟨hp, normp⟩ ⟨hq, norm⟩ false ha B v)
    constructor
    · rintro ⟨r,hr,event⟩
      obtain ⟨K,hK,hrow⟩ := (poly r).mpr hr
      exact ⟨K,hK, by simpa [← Finset.sum_div, event] using Finset.sum_congr (s₁ := B) rfl (fun s _ => hrow s)⟩
    · rintro ⟨K,hK,event⟩
      exact ⟨fun s => K false s / p false, (poly _).mp ⟨K,hK,fun _ => rfl⟩, by simpa [← Finset.sum_div] using event⟩
  have mem : b ∈ risk := by
    refine ⟨q, ⟨fun s => ⟨hq s, (le_div_iff₀ ha).mpr ?_⟩,norm⟩, rfl⟩
    simpa using mul_le_mul_of_nonneg_left ha1 (hq s)
  have feasible := eq ▸ mem
  have le : max 0 (1-(1-b)/α) ≤ min 1 (b/α) := feasible.1.trans feasible.2
  change IsLeast risk _ ∧ IsGreatest risk _ ∧ sInf risk = _ ∧ sSup risk = _
  rw [eq]
  exact ⟨isLeast_Icc le, isGreatest_Icc le, csInf_Icc le, csSup_Icc le⟩

end WhichStep.Basic.Coupling.HardEdit

end

section

/-! ## Exact samplers on a finite alphabet -/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace WhichStep.Basic.Coupling

/-- An exact sampler for a finite alphabet maps the tape law to the supplied law. -/
structure ExactSampler (A W : Type*) [MeasurableSpace A] [MeasurableSpace W]
    (ν : Measure W) where
  draw : PMF A → W → A
  exactLaw : ∀ p, MeasurePreserving (draw p) ν p.toMeasure

end WhichStep.Basic.Coupling

end

end

section

/-! ## Composition of two tables along a common marginal -/

namespace WhichStep.Basic.Coupling

/-- Markov composition of two tables along a common middle marginal.
Division by zero is harmless when the tables have that marginal. -/
noncomputable def markovCompose {A B C : Type*} [Fintype B] (q : B → ℝ)
    (L : A → B → ℝ) (R : B → C → ℝ) (a : A) (c : C) : ℝ :=
  ∑ b, L a b * (R b c / q b)

end WhichStep.Basic.Coupling

end

section

namespace WhichStep.Basic.Coupling

open Finset Probability

variable {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C]

/-- Compatibility of the two tables at their middle marginal is enough for
the Markov-composed table to be a coupling of the outside marginals. -/
theorem isCoupling_markovCompose {p : A → ℝ} {q : B → ℝ} {r : C → ℝ}
    {L : A → B → ℝ} {R : B → C → ℝ} (hL : IsCoupling p q L) (hR : IsCoupling q r R) :
    IsCoupling p r (markovCompose q L R) := by
  refine ⟨fun a c => Finset.sum_nonneg fun b _ =>
    mul_nonneg (hL.nonneg a b) (div_nonneg (hR.nonneg b c) (hL.right_nonneg b)), ?_, ?_⟩
  · intro a
    unfold markovCompose
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← Finset.sum_div, hR.row]
    rw [← hL.row a]
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : q b = 0
    · rw [hL.eq_zero_of_right_eq_zero h a, zero_mul]
    · rw [div_self h, mul_one]
  · intro c
    unfold markovCompose
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hL.col]
    rw [← hR.col c]
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : q b = 0
    · rw [hR.eq_zero_of_left_eq_zero h c, h, zero_mul]
    · rw [mul_div_cancel₀ _ h]

omit [Fintype A] in
/-- Successive exact connector contractions can be grouped in either order. -/
theorem markovCompose_assoc (q : B → ℝ) (r : C → ℝ)
    (L : A → B → ℝ) (M : B → C → ℝ) (R : C → D → ℝ) :
    markovCompose r (markovCompose q L M) R =
      markovCompose q L (markovCompose r M R) := by
  funext a d
  unfold markovCompose
  simp_rw [Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  ring

omit [Fintype A] [Fintype C] in
/-- Traversing a connector in reverse transposes its two endpoint coordinates. -/
theorem markovCompose_transpose (q : B → ℝ) (L : A → B → ℝ) (R : B → C → ℝ) :
    (fun c a => markovCompose q L R a c) =
      markovCompose q (fun c b => R b c) (fun b a => L a b) := by
  funext c a
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Coupling the original outcome with a deterministic readout of it. -/
def readoutCoupling [DecidableEq B] (f : A → B) (p : A → ℝ) (a : A) (b : B) : ℝ :=
  if f a = b then p a else 0

/-- The readout's marginal is the pushforward of the original mass. -/
theorem isCoupling_readoutCoupling [DecidableEq B] (f : A → B) (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) :
    IsCoupling p (pushMass f p) (readoutCoupling f p) := by
  exact ⟨fun a b => by unfold readoutCoupling; split <;> simp [hp],
    fun a => by simp [readoutCoupling], fun _ => rfl⟩

omit [Fintype A] in
/-- An identity readout on the left leaves the coupling unchanged. -/
theorem markovCompose_diag_left [DecidableEq B] {q : B → ℝ} {r : C → ℝ} {R : B → C → ℝ}
    (hR : IsCoupling q r R) : markovCompose q (readoutCoupling id q) R = R := by
  funext b c
  unfold markovCompose
  simp only [readoutCoupling, id_eq, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  by_cases h : q b = 0
  · rw [hR.eq_zero_of_left_eq_zero h c, h, zero_mul]
  · exact mul_div_cancel₀ _ h

omit [Fintype C] in
/-- An identity readout on the right leaves the coupling unchanged. -/
theorem markovCompose_diag_right [DecidableEq B] {p : A → ℝ} {q : B → ℝ} {L : A → B → ℝ}
    (hL : IsCoupling p q L) : markovCompose q L (readoutCoupling id q) = L := by
  funext a b
  unfold markovCompose
  simp only [readoutCoupling, id_eq, ite_div, zero_div, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : q b = 0
  · rw [hL.eq_zero_of_right_eq_zero h a, zero_mul]
  · rw [div_self h, mul_one]

omit [Fintype C] in
/-- If the last pair is independent, its composition with any earlier
coupling is independent at the two exterior endpoints. -/
theorem markovCompose_independent_right {p : A → ℝ} {q : B → ℝ} {L : A → B → ℝ}
    (hL : IsCoupling p q L) (r : C → ℝ) :
    markovCompose q L (fun b c => q b * r c) = fun a c => p a * r c := by
  funext a c
  unfold markovCompose
  have term (b : B) : L a b * (q b * r c / q b) = L a b * r c := by
    by_cases h : q b = 0
    · simp only [hL.eq_zero_of_right_eq_zero h a, zero_mul]
    · rw [mul_div_cancel_left₀ _ h]
  simp_rw [term, ← Finset.sum_mul, hL.row]

end WhichStep.Basic.Coupling

end

section

/-! ## Simultaneous disagreement in a family of couplings

Two marginals can each be matched optimally in isolation. Once several random
variables must live on the same probability space, agreement on all of them
is limited by the mass that all marginals have in common.
-/

noncomputable section

open Finset
namespace WhichStep.Basic.Coupling

open Probability (eventMass eventMass_def pushMass)
open Probability (IsProbVec)
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

def discordant (w : I → V) : Finset (I × I) :=
  univ.filter fun z : I × I => w z.1 ≠ w z.2

omit [Fintype V] in
theorem cut_size (w : I → V) {i j : I} (different : w i ≠ w j) :
    2 * (Fintype.card I - 1) ≤ (discordant w).card := by
  classical
  let s := univ.filter fun t => w t = w i
  have hi : i ∈ s := by simp [s]
  have hj : j ∈ sᶜ := by simpa [s] using different.symm
  have across : (s ×ˢ sᶜ) ∪ (sᶜ ×ˢ s) ⊆ discordant w := by
    rintro ⟨a,b⟩ hab
    simp only [s, discordant, mem_union, mem_product, mem_compl, mem_filter, mem_univ, true_and] at *
    grind
  have disj : Disjoint (s ×ˢ sᶜ) (sᶜ ×ˢ s) := by
    apply Finset.disjoint_left.mpr
    intro z hz h
    exact (mem_compl.mp (mem_product.mp h).1) (mem_product.mp hz).1
  have bound := card_le_card across
  rw [card_union_of_disjoint disj,card_product,card_product] at bound
  have hsum : s.card + sᶜ.card = Fintype.card I := by simp
  have a := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr ⟨i,hi⟩).ne'
  have b := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr ⟨j,hj⟩).ne'
  obtain ⟨a,ha⟩ := a
  obtain ⟨b,hb⟩ := b
  rw [← hsum,ha,hb] at ⊢
  rw [ha,hb] at bound
  simp only [Nat.succ_eq_add_one] at bound ⊢
  apply le_trans _ bound
  rw [show a + 1 + (b + 1) - 1 = a + b + 1 by omega]
  nlinarith

/-- The law of coordinate `i` under the joint masses `μ`: the push of `μ` along `w ↦ w i`. -/
def marginal (μ : (I → V) → ℝ) (i : I) : V → ℝ := pushMass (fun w => w i) μ

theorem marginal_eq_eventMass (μ : (I → V) → ℝ) (i : I) (v : V) :
    marginal μ i v = eventMass μ {w | w i = v} := by
  classical
  rw [eventMass_def]
  rfl

def pairDamage (μ : (I → V) → ℝ) (i j : I) : ℝ := eventMass μ {w | w i ≠ w j}

/-- A joint law cannot put more mass on the all-equal outcome v than
any one of its marginal probabilities of v. The index used for the bound
may be chosen separately for each token. -/
theorem simultaneous_floor [Nonempty I] (μ : (I → V) → ℝ) (hμ : IsProbVec μ)
    (ref : V → I) :
    (2 * (Fintype.card I - 1 : ℕ) : ℝ) * (1 - ∑ v, marginal μ (ref v) v) ≤
      ∑ z : I × I, pairDamage μ z.1 z.2 := by
  obtain ⟨hμ, norm⟩ := hμ
  classical
  let constant (w : I → V) := ∃ v, ∀ i, w i = v
  let a := Classical.arbitrary I
  have split (w : I → V) : (if constant w then μ w else 0) =
      ∑ v, if ∀ i, w i = v then μ w else 0 := by
    by_cases h : constant w
    · obtain ⟨v,hv⟩ := h
      rw [ite_eq_left (show constant w from ⟨v,hv⟩), Finset.sum_eq_single v]
      · simp [hv]
      · intro u _ hu
        exact ite_eq_right (fun all => hu ((all a).symm.trans (hv a)))
      · simp
    · simp only [ite_eq_right h]
      symm
      apply Finset.sum_eq_zero
      exact fun v _ => ite_eq_right (fun hv => h ⟨v,hv⟩)
  have constBound : eventMass μ {w | constant w} ≤ ∑ v, marginal μ (ref v) v := by
    simp only [marginal_eq_eventMass]
    have ce : eventMass μ {w | constant w} = ∑ w, ∑ v, if ∀ i, w i = v then μ w else 0 := by
      unfold eventMass
      apply Finset.sum_congr rfl
      intro w _
      convert split w using 1
      by_cases h : constant w <;> simp [h]
    rw [ce, Finset.sum_comm]
    apply Finset.sum_le_sum
    intro v _
    apply Finset.sum_le_sum
    intro w _
    by_cases h : ∀ i, w i = v
    · simp [h]
    · simp only [ite_eq_right h]
      split <;> simp [hμ]
  have part : eventMass μ {w | ¬constant w} = 1 - eventMass μ {w | constant w} := by
    rw [← norm, eventMass, eventMass, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : constant w <;> simp [h]
  have doubleCount : (∑ z : I × I, pairDamage μ z.1 z.2) =
      ∑ w, (discordant w).card * μ w := by
    unfold pairDamage eventMass
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    calc
      _ = ∑ z : I × I, if z ∈ discordant w then μ w else 0 := by
        apply Finset.sum_congr rfl
        intro z _
        by_cases h : w z.1 = w z.2 <;> simp [discordant,h]
      _ = _ := by simp
  rw [doubleCount]
  calc
    _ ≤ (2 * (Fintype.card I - 1 : ℕ) : ℝ) * eventMass μ {w | ¬constant w} := by
      rw [part]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left constBound _) (by positivity)
    _ ≤ _ := by
      rw [eventMass,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro w _
      by_cases h : constant w
      · simpa [h] using mul_nonneg (Nat.cast_nonneg (α := ℝ) (discordant w).card) (hμ w)
      · obtain ⟨j,hj⟩ : ∃ j, w a ≠ w j := by
          by_contra! he
          exact h ⟨w a,fun j => (he j).symm⟩
        have hcut : (2 * (Fintype.card I - 1 : ℕ) : ℝ) ≤ (discordant w).card := by
          exact_mod_cast cut_size w hj
        simpa [h] using mul_le_mul_of_nonneg_right hcut (hμ w)

end WhichStep.Basic.Coupling

end

end

section

/-! ## A common uniform variable for nested cut events -/

open MeasureTheory Set Classical
open scoped unitInterval ENNReal

noncomputable section

namespace WhichStep.Basic.Coupling

private abbrev RationalCut := {q : ℚ // (q : ℝ) ∈ Set.Icc (0 : ℝ) 1}

private def unitCut (q : RationalCut) : I := ⟨q.val, q.property⟩

variable {Ω : Type*}

private def cutValues (A : I → Set Ω) (w : Ω) : Set ℝ :=
  Set.range fun q : RationalCut => if w ∈ A (unitCut q) then (q.val : ℝ) else 1

private theorem cutValues_bounds (A : I → Set Ω) (w : Ω) :
    ∀ x ∈ cutValues A w, x ∈ Set.Icc (0 : ℝ) 1 := by
  rintro _ ⟨q, rfl⟩
  dsimp only
  split
  · exact q.property
  · exact ⟨zero_le_one, le_rfl⟩

private theorem cutValues_nonempty (A : I → Set Ω) (w : Ω) : (cutValues A w).Nonempty := by
  let zero : RationalCut := ⟨0, by simp⟩
  exact ⟨_, zero, rfl⟩

private theorem cutValues_bdd (A : I → Set Ω) (w : Ω) : BddBelow (cutValues A w) :=
  ⟨0, fun _ h => (cutValues_bounds A w _ h).1⟩

private def cutScore (A : I → Set Ω) (w : Ω) : ℝ := sInf (cutValues A w)

private theorem cutScore_bounds (A : I → Set Ω) (w : Ω) : cutScore A w ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact le_csInf (cutValues_nonempty A w) fun _ h => (cutValues_bounds A w _ h).1
  · obtain ⟨x, hx⟩ := cutValues_nonempty A w
    exact (csInf_le (cutValues_bdd A w) hx).trans (cutValues_bounds A w _ hx).2

private theorem cutScore_lt_iff (A : I → Set Ω) (w : Ω) {s : ℝ} (hs : s ≤ 1) :
    cutScore A w < s ↔ ∃ q : RationalCut, w ∈ A (unitCut q) ∧ (q.val : ℝ) < s := by
  rw [cutScore, csInf_lt_iff (cutValues_bdd A w) (cutValues_nonempty A w)]
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, less⟩
    by_cases hq : w ∈ A (unitCut q)
    · exact ⟨q, hq, by simpa [hq] using less⟩
    · simp [hq, not_lt_of_ge hs] at less
  · rintro ⟨q, hq, h⟩
    exact ⟨_, ⟨q, rfl⟩, by simpa [hq] using h⟩

variable [MeasurableSpace Ω]

private theorem cutScore_measurable (A : I → Set Ω) (meas : ∀ s, MeasurableSet (A s)) :
    Measurable (cutScore A) := by
  apply measurable_of_Iio
  intro s
  by_cases hs : s ≤ 1
  · have sets : cutScore A ⁻¹' Iio s = ⋃ q : RationalCut,
        if (q.val : ℝ) < s then A (unitCut q) else ∅ := by
      ext w
      simp only [mem_preimage, mem_Iio, cutScore_lt_iff A w hs, mem_iUnion]
      constructor
      · rintro ⟨q, ha, hq⟩
        exact ⟨q, by simpa [hq] using ha⟩
      · rintro ⟨q, h⟩
        by_cases hq : (q.val : ℝ) < s
        · exact ⟨q, by simpa [hq] using h, hq⟩
        · simp [hq] at h
    rw [sets]
    apply MeasurableSet.iUnion
    intro q
    split
    · exact meas _
    · exact MeasurableSet.empty
  · have sets : cutScore A ⁻¹' Iio s = univ := by
      ext w
      simp [(cutScore_bounds A w).2.trans_lt (lt_of_not_ge hs)]
    rw [sets]
    exact MeasurableSet.univ

/-- A measurable, almost-surely nested family with exact unit-interval
masses is induced by one uniform random variable, up to a null set at each
cut. The original noise space is arbitrary and need not carry an order. -/
theorem uniformizer_of_nested (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : I → Set Ω) (meas : ∀ s, MeasurableSet (A s))
    (mass : ∀ s, μ.real (A s) = (s : ℝ))
    (nested : ∀ s t, s ≤ t → A s ≤ᵐ[μ] A t) :
    ∃ U : Ω → I, MeasurePreserving U μ volume ∧
      ∀ s : I, A s =ᵐ[μ] U ⁻¹' Iio s := by
  let U (w : Ω) : I := ⟨cutScore A w, cutScore_bounds A w⟩
  have Umeas : Measurable U := (cutScore_measurable A meas).subtype_mk
  have upper_ae (s : I) : U ⁻¹' Iio s ≤ᵐ[μ] A s := by
    have all : ∀ᵐ w ∂μ, ∀ q : RationalCut, unitCut q ≤ s → w ∈ A (unitCut q) → w ∈ A s := by
      refine ae_all_iff.mpr fun q => ?_
      by_cases h : unitCut q ≤ s
      · exact (nested _ _ h).mono fun w hw _ => hw
      · simp [h]
    filter_upwards [all] with w hw
    intro lt
    change cutScore A w < (s : ℝ) at lt
    obtain ⟨q, hq, less⟩ := (cutScore_lt_iff A w s.property.2).mp lt
    exact hw q less.le hq
  have lower (s : I) : (s : ℝ) ≤ μ.real (U ⁻¹' Iio s) := by
    by_contra! h
    obtain ⟨q, more, less⟩ := exists_rat_btwn h
    let rq : RationalCut := ⟨q, ⟨measureReal_nonneg.trans more.le, less.le.trans s.property.2⟩⟩
    have sub : A (unitCut rq) ⊆ U ⁻¹' Iio s := by
      intro w hw
      exact (cutScore_lt_iff A w s.property.2).mpr ⟨rq, hw, less⟩
    have le := measureReal_mono (μ := μ) sub
    rw [mass] at le
    exact (not_lt_of_ge le) more
  have equal (s : I) : μ.real (U ⁻¹' Iio s) = (s : ℝ) := by
    apply le_antisymm _ (lower s)
    rw [← mass s, measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae (upper_ae s))
  have strictLaw (s : I) : μ (U ⁻¹' Iio s) = ENNReal.ofReal (s : ℝ) := by
    rw [← equal s, ofReal_measureReal]
  have agreement (s : I) : A s =ᵐ[μ] U ⁻¹' Iio s := by
    symm
    apply ae_eq_of_ae_subset_of_measure_ge (upper_ae s) _
      (Umeas measurableSet_Iio).nullMeasurableSet (measure_ne_top μ _)
    rw [strictLaw, ← mass s, ofReal_measureReal]
  refine ⟨U, ⟨Umeas, ?_⟩, agreement⟩
  apply Measure.ext_of_Iic
  intro s
  rw [Measure.map_apply Umeas measurableSet_Iic, unitInterval.volume_Iic]
  suffices μ.real (U ⁻¹' Iic s) = (s : ℝ) by rw [← this, ofReal_measureReal]
  apply le_antisymm _ ((equal s).symm ▸ measureReal_mono
    (μ := μ) (preimage_mono Iio_subset_Iic_self))
  by_contra! h
  have h1 : μ.real (U ⁻¹' Iic s) ≤ 1 := measureReal_le_one
  let t : I := ⟨((s : ℝ) + μ.real (U ⁻¹' Iic s))/2, ⟨by nlinarith [s.property.1], by nlinarith [s.property.2]⟩⟩
  have st : s < t := by change (s : ℝ) < ((s : ℝ) + _) / 2; linarith
  have compare := measureReal_mono (μ := μ) (preimage_mono (f := U) (Iic_subset_Iio.mpr st))
  rw [equal t] at compare
  change μ.real (U ⁻¹' Iic s) ≤ ((s : ℝ) + μ.real (U ⁻¹' Iic s))/2 at compare
  linarith

end WhichStep.Basic.Coupling

end

end

section

/-! Outcome couplings and path couplings. Disintegrating
each marginal on the fibers of its readout lifts every outcome-level witness
to a path-level witness, even for readouts with zero-probability outcomes.
-/

namespace WhichStep.Basic.Coupling

open Probability (IsCoupling pushMass pushMass_integral pushMass_nonneg pushMass_sum)
open Probability (IsCoupling pushMass pushMass_integral pushMass_nonneg pushMass_sum)

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]


/-- Push both coordinates of a path table through their respective readouts. -/
def outcomeTable [DecidableEq A] [DecidableEq B] (f : X → A) (g : Y → B)
    (J : X → Y → ℝ) (a : A) (b : B) : ℝ :=
  pushMass g (fun y => pushMass f (fun x => J x y) a) b

omit [Fintype A] in
private theorem pushMass_markovCompose_left {C : Type*} [DecidableEq A]
    (f : X → A) (q : B → ℝ) (L : X → B → ℝ) (R : B → C → ℝ) (a : A) (c : C) :
    pushMass f (fun x => markovCompose q L R x c) a =
      markovCompose q (fun a b => pushMass f (fun x => L x b) a) R a c := by
  unfold pushMass markovCompose
  have cell (x : X) :
      (if f x = a then ∑ b, L x b * (R b c / q b) else 0) =
        ∑ b, (if f x = a then L x b else 0) * (R b c / q b) := by
    split <;> simp
  simp_rw [cell]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

omit [Fintype A] in
private theorem pushMass_markovCompose_right {C : Type*} [DecidableEq A]
    (f : X → A) (q : B → ℝ) (L : C → B → ℝ) (R : B → X → ℝ) (c : C) (a : A) :
    pushMass f (markovCompose q L R c) a =
      markovCompose q L (fun b => pushMass f (R b)) c a := by
  unfold pushMass markovCompose
  have cell (x : X) :
      (if f x = a then ∑ b, L c b * (R b x / q b) else 0) =
        ∑ b, L c b * ((if f x = a then R b x else 0) / q b) := by
    split <;> simp
  simp_rw [cell]
  rw [Finset.sum_comm]
  simp only [Finset.sum_div, Finset.mul_sum]

/-- Lift an outcome coupling by drawing the two original coordinates
independently given their coupled readouts. The null fibers are never used. -/
noncomputable def markovOutcomeLift [DecidableEq A] [DecidableEq B] (f : X → A) (g : Y → B)
    (p : X → ℝ) (q : Y → ℝ) (T : A → B → ℝ) : X → Y → ℝ :=
  markovCompose (pushMass g q) (markovCompose (pushMass f p) (readoutCoupling f p) T)
    (fun b y => readoutCoupling g q y b)

/-- The canonical lift is a coupling of the original marginals. -/
theorem markovOutcomeLift_isCoupling [DecidableEq A] [DecidableEq B] (f : X → A) (g : Y → B)
    {p : X → ℝ} {q : Y → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    {T : A → B → ℝ} (hT : IsCoupling (pushMass f p) (pushMass g q) T) :
    IsCoupling p q (markovOutcomeLift f g p q T) :=
  isCoupling_markovCompose (isCoupling_markovCompose (isCoupling_readoutCoupling f p hp) hT)
    (isCoupling_readoutCoupling g q hq).transpose

/-- Any other readout pair of the canonical lift uses the two within-side
readout tables joined through the supplied connector by Markov composition. -/
theorem outcomeTable_markovOutcomeLift {C D : Type*} [DecidableEq A] [DecidableEq B]
    [DecidableEq C] [DecidableEq D]
    (f : X → A) (g : Y → B) (h : X → C) (k : Y → D)
    (p : X → ℝ) (q : Y → ℝ) (T : A → B → ℝ) :
    outcomeTable h k (markovOutcomeLift f g p q T) =
      markovCompose (pushMass g q)
        (markovCompose (pushMass f p) (fun c a => pushMass (fun x => (h x, f x)) p (c, a)) T)
        (fun b d => pushMass (fun y => (g y, k y)) q (b, d)) := by
  have left (c : C) (a : A) :
      pushMass h (fun x => readoutCoupling f p x a) c =
        pushMass (fun x => (h x, f x)) p (c, a) := by
    simp only [pushMass, readoutCoupling, Prod.mk.injEq]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : h x = c <;> simp [hx]
  have right (b : B) (d : D) :
      pushMass k (fun y => readoutCoupling g q y b) d =
        pushMass (fun y => (g y, k y)) q (b, d) := by
    simp only [pushMass, readoutCoupling, Prod.mk.injEq]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : k y = d <;> simp [hy]
  let L₀ := markovCompose (pushMass f p) (readoutCoupling f p) T
  let L := markovCompose (pushMass f p) (fun c a => pushMass (fun x => (h x, f x)) p (c, a)) T
  let R (b : B) (y : Y) := readoutCoupling g q y b
  have imageL (c : C) (b : B) : pushMass h (fun x => L₀ x b) c = L c b := by
    unfold L₀ L
    rw [pushMass_markovCompose_left h (pushMass f p) (readoutCoupling f p) T c b]
    simp only [left]
  have imageLt : (fun c b => pushMass h (fun x => L₀ x b) c) = L :=
    funext fun c => funext (imageL c)
  funext c d
  change pushMass k
      (fun y => pushMass h (fun x => markovCompose (pushMass g q) L₀ R x y) c) d =
    markovCompose (pushMass g q) L (fun b d => pushMass (fun y => (g y, k y)) q (b, d)) c d
  have each (y : Y) :
      pushMass h (fun x => markovCompose (pushMass g q) L₀ R x y) c =
        markovCompose (pushMass g q) L R c y :=
    (pushMass_markovCompose_left h (pushMass g q) L₀ R c y).trans
      (congrArg (fun M => markovCompose (pushMass g q) M R c y) imageLt)
  simp_rw [each]
  calc
    _ = markovCompose (pushMass g q) L (fun b d => pushMass k (R b) d) c d :=
      pushMass_markovCompose_right k (pushMass g q) L R c d
    _ = _ := by simp only [R, right]

/-- A repeated readout pushes any mass to the diagonal of its marginal. -/
theorem repeat_readout_diagonal {Z U : Type*} [Fintype Z] [DecidableEq U]
    (f : Z → U) (p : Z → ℝ) :
    (fun a b => pushMass (fun z => (f z, f z)) p (a, b)) =
      readoutCoupling id (pushMass f p) := by
  funext a b
  by_cases h : a = b
  · subst b
    simp [readoutCoupling, pushMass, Prod.mk.injEq]
  · have off (z : Z) : ¬ (f z = a ∧ f z = b) := fun pair => h (pair.1.symm.trans pair.2)
    simp [readoutCoupling, pushMass, Prod.mk.injEq, h, off]

/-- The canonical lift preserves exactly the specified readout coupling. -/
theorem outcomeTable_markovOutcomeLift_self [DecidableEq A] [DecidableEq B] (f : X → A) (g : Y → B)
    (p : X → ℝ) (q : Y → ℝ) (T : A → B → ℝ)
    (hT : IsCoupling (pushMass f p) (pushMass g q) T) :
    outcomeTable f g (markovOutcomeLift f g p q T) = T := by
  rw [outcomeTable_markovOutcomeLift, repeat_readout_diagonal, repeat_readout_diagonal,
    markovCompose_diag_left hT, markovCompose_diag_right hT]

/-- Every joint outcome law with the prescribed pushforwards lifts to a joint
path law of the original marginals. No injectivity or full support is required. -/
theorem lift_outcome_table [DecidableEq A] [DecidableEq B] (f : X → A) (g : Y → B)
    {p : X → ℝ} {q : Y → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    {T : A → B → ℝ} (hT : IsCoupling (pushMass f p) (pushMass g q) T) :
    ∃ J, IsCoupling p q J ∧ outcomeTable f g J = T :=
  ⟨markovOutcomeLift f g p q T, markovOutcomeLift_isCoupling f g hp hq hT,
    outcomeTable_markovOutcomeLift_self f g p q T hT⟩

/-- Pushing a path table through readouts preserves every finite outcome cost. -/
theorem outcomeTable_integral [DecidableEq A] [DecidableEq B] (f : X → A) (g : Y → B)
    (J : X → Y → ℝ) (c : A → B → ℝ) :
    ∑ a, ∑ b, outcomeTable f g J a b * c a b = ∑ x, ∑ y, J x y * c (f x) (g y) := by
  simp only [outcomeTable, pushMass_integral]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset X)) (t := (Finset.univ : Finset Y))]
  simp only [pushMass_integral]

/-- An atom of the readout table is the mass of its corresponding joint fiber. -/
theorem outcomeTable_atom [DecidableEq A] [DecidableEq B] (f : X → A) (g : Y → B)
    (J : X → Y → ℝ) (a : A) (b : B) :
    outcomeTable f g J a b = ∑ x, ∑ y, J x y * (if f x = a ∧ g y = b then 1 else 0) := by
  simpa [mul_ite, ite_and, Finset.sum_ite_irrel] using
    outcomeTable_integral f g J (fun u v => if u = a ∧ v = b then 1 else 0)

private theorem push_rows [DecidableEq A] (f : X → A) {p : X → ℝ} {q : Y → ℝ}
    {J : X → Y → ℝ} (hJ : IsCoupling p q J) :
    IsCoupling (pushMass f p) q (fun a y => pushMass f (fun x => J x y) a) := by
  refine ⟨fun a y => pushMass_nonneg f (fun i => hJ.nonneg i y) a, ?_, ?_⟩
  · intro a; unfold pushMass; rw [Finset.sum_comm]
    simp [hJ.row]
  · intro y; simp only [pushMass_sum, hJ.col]

/-- Apply the two readouts to a path coupling. -/
theorem _root_.WhichStep.Basic.Probability.IsCoupling.outcomeTable [DecidableEq A] [DecidableEq B] {p : X → ℝ} {q : Y → ℝ}
    {J : X → Y → ℝ} (hJ : IsCoupling p q J) (f : X → A) (g : Y → B) :
    IsCoupling (pushMass f p) (pushMass g q) (outcomeTable f g J) :=
  (push_rows g (push_rows f hJ).transpose).transpose

/-- An outcome optimization over path couplings ranges exactly over joint
tables of the two outcome marginals. -/
theorem outcome_table_iff [DecidableEq A] [DecidableEq B] (f : X → A) (g : Y → B)
    {p : X → ℝ} {q : Y → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y) (T : A → B → ℝ) :
    (∃ J, IsCoupling p q J ∧ outcomeTable f g J = T) ↔ IsCoupling (pushMass f p) (pushMass g q) T := by
  constructor
  · rintro ⟨J,hJ,rfl⟩; exact hJ.outcomeTable f g
  · exact lift_outcome_table f g hp hq

end WhichStep.Basic.Coupling

end

section

/-! ## Pairwise maximal agreement on three or more labels

A pair is maximal if its probability of disagreement equals the total variation distance.
On three or more labels no calibrated family on a common noise space achieves maximal
agreement for all pairs. For the laws omitting one of `m + 1` labels each, some pair disagrees
with probability at least `2 / (m + 1)`, although each pair of distinct laws is at distance
`1 / m`.
-/

namespace WhichStep.Basic.Coupling

open MeasureTheory
open Probability
open Sampling

/-- The uniform law on the `m` labels of `Fin (m + 1)` other than `j`. -/
noncomputable def omitLabelLaw (m : ℕ) (j : Fin (m + 1)) : Fin (m + 1) → ℝ :=
  fun a => if a = j then 0 else 1 / (m : ℝ)

/-- A family of samplers reading one noise law is pairwise maximal on a set of laws `F`
when any two of its draws at laws in `F` disagree with probability equal to the total
variation of the two laws. -/
def IsPairwiseMaximalOn {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    (F : Set (V → ℝ)) (μ : Measure Ω) (S : (V → ℝ) → Ω → V) : Prop :=
  ∀ p ∈ F, ∀ q ∈ F, μ.real {u | S p u ≠ S q u} = totalVariation p q

/-- Random labels on one probability space whose laws have no label in common: every
label has probability zero under one of them. Then the ordered pairwise disagreement
probabilities sum to at least `2 (|I| - 1)`. -/
def NoCommonLabelFloor : Prop :=
  ∀ {Ω I V : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : I → Ω → V),
    (∀ i, MeasurableFibres (X i)) → (∀ v, ∃ i, μ.real {u | X i u = v} = 0) →
    2 * ((Fintype.card I : ℝ) - 1) ≤ ∑ z : I × I, μ.real {u | X z.1 u ≠ X z.2 u}

/-- Draws with the `m + 1` omit-one-label laws, placed on any `m + 1` distinct labels,
include a pair that disagrees with probability at least `2 / (m + 1)`, although every
two of these laws are at total variation `1 / m`. -/
def OmitLabelPairFloor : Prop :=
  ∀ {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) (e : Fin (m + 1) → V)
    (X : Fin (m + 1) → Ω → V),
    1 ≤ m → Function.Injective e → (∀ j, MeasurableFibres (X j)) →
    (∀ j, IsCalibrated μ (X j) (pushMass e (omitLabelLaw m j))) →
    ∃ i j, i ≠ j ∧ 2 / ((m : ℝ) + 1) ≤ μ.real {u | X i u ≠ X j u}

/-- On an outcome type with at least three labels, no family of samplers on a common
probability space that is calibrated at every law is pairwise maximal over all laws. -/
def NoPairwiseMaximalSharedNoise : Prop :=
  ∀ {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : (V → ℝ) → Ω → V),
    3 ≤ Fintype.card V → IsCalibratedOn {p | IsProbVec p} μ S →
    (∀ p, IsProbVec p → MeasurableFibres (S p)) →
    ¬ IsPairwiseMaximalOn {p | IsProbVec p} μ S

/-- Shared Gumbel clocks never disagree with probability above the envelope `2d/(1+d)` of
the total variation `d` of the two laws. -/
def GumbelDisagreementEnvelope : Prop :=
  ∀ {V : Type*} [Fintype V] [Inhabited V] (p q : V → ℝ), IsProbVec p → IsProbVec q →
    (clocks V).real {x | draw p x ≠ draw q x} ≤ envelope (totalVariation p q)

end WhichStep.Basic.Coupling

end

section

/-! ## The lower bound for the laws that omit one label each

With no common label, the sum of disagreement probabilities over ordered pairs of draws is
at least `2 (|I| - 1)`. For the `m + 1` laws omitting one label each, some pair therefore
disagrees with probability at least `2 / (m + 1)`. For `m ≥ 2` this exceeds `1 / m`.
The three-label example is Proposition 3 of Lorberbom, Johnson, Maddison, Tarlow and Hazan,
*Learning Generalized Gumbel-max Causal Mechanisms* (NeurIPS 2021, arXiv:2111.06888).
-/

noncomputable section

namespace WhichStep.Basic.Coupling

open MeasureTheory Finset
open Probability
open Sampling

/-- The simultaneous floor of `simultaneous_floor` for random labels on an arbitrary
probability space: ordered pairwise disagreement is at least `2 (|I| - 1)` times the
mass outside the reference marginals `μ {X (ref v) = v}`. -/
theorem shared_noise_simultaneous_floor {Ω I V : Type*} [MeasurableSpace Ω] [Fintype I]
    [DecidableEq I] [Nonempty I] [Fintype V] [DecidableEq V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : I → Ω → V)
    (fib : ∀ i, MeasurableFibres (X i)) (ref : V → I) :
    (2 * (Fintype.card I - 1 : ℕ) : ℝ) * (1 - ∑ v, μ.real {u | X (ref v) u = v}) ≤
      ∑ z : I × I, μ.real {u | X z.1 u ≠ X z.2 u} := by
  let _ : MeasurableSpace V := ⊤
  have : MeasurableSingletonClass V := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hX : ∀ i, Measurable (X i) := fun i => (fib i).measurable
  let joint : Ω → I → V := fun u i => X i u
  have hj : Measurable joint := measurable_pi_iff.mpr hX
  let ν := μ.map joint
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hj.aemeasurable).mpr inferInstance
  let J : (I → V) → ℝ := fun w => ν.real {w}
  have hJ : IsProbVec J := isProbVec_measureReal ν
  have mass (s : Set (I → V)) : eventMass J s = μ.real (joint ⁻¹' s) := by
    rw [← toMeasure_real hJ s, toMeasure_measureReal ν,
      map_measureReal_apply hj s.toFinite.measurableSet]
  have hm : ∀ i v, marginal J i v = μ.real {u | X i u = v} := fun i v => by
    rw [marginal_eq_eventMass, mass]
    rfl
  have hd : ∀ i j, pairDamage J i j = μ.real {u | X i u ≠ X j u} := fun i j => by
    rw [pairDamage, mass]
    rfl
  have h := simultaneous_floor J hJ ref
  simpa only [hm, hd] using h

/-- Random labels whose laws have no label in common disagree in ordered pairs with total
probability at least `2 (|I| - 1)`. -/
theorem no_common_label_floor : NoCommonLabelFloor := by
  intro Ω I V _ _ _ μ _ X fib zero
  classical
  rcases isEmpty_or_nonempty I with hI | hI
  · rw [Fintype.card_eq_zero, Finset.univ_eq_empty, Finset.sum_empty]
    norm_num
  · choose ref hz using zero
    have h := shared_noise_simultaneous_floor μ X fib ref
    simp only [hz, Finset.sum_const_zero, sub_zero, mul_one] at h
    have hc : 1 ≤ Fintype.card I := Fintype.card_pos
    push_cast [Nat.cast_sub hc] at h
    exact h

/-- If `f` vanishes on the diagonal and its sum over ordered pairs is at least
`n (n - 1) c`, where `n = |I| ≥ 2`, then some distinct pair has `c ≤ f i j`. -/
theorem exists_pair_ge {I : Type*} [Fintype I] [DecidableEq I] (f : I → I → ℝ) (c : ℝ)
    (two : 2 ≤ Fintype.card I) (diag : ∀ i, f i i = 0)
    (sum : (Fintype.card I : ℝ) * ((Fintype.card I : ℝ) - 1) * c ≤
      ∑ z : I × I, f z.1 z.2) :
    ∃ i j, i ≠ j ∧ c ≤ f i j := by
  by_contra! h
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card I)
  have lt : ∑ z : I × I, f z.1 z.2 < ∑ z : I × I, (if z.1 = z.2 then (0 : ℝ) else c) := by
    apply Finset.sum_lt_sum
    · rintro ⟨i, j⟩ _
      by_cases e : i = j
      · subst e
        simp [diag]
      · simp only [e, ite_false]
        exact (h i j e).le
    · exact ⟨(a, b), Finset.mem_univ _, by simpa [hab] using h a b hab⟩
  have row : ∀ i : I, ∑ j : I, (if i = j then (0 : ℝ) else c) =
      ((Fintype.card I : ℝ) - 1) * c := by
    intro i
    rw [Finset.sum_congr rfl fun j _ => (show (if i = j then (0 : ℝ) else c) =
        c - if i = j then c else 0 by split <;> ring),
      Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have total : ∑ z : I × I, (if z.1 = z.2 then (0 : ℝ) else c) =
      (Fintype.card I : ℝ) * ((Fintype.card I : ℝ) - 1) * c := by
    rw [Fintype.sum_prod_type]
    simp only [row, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  linarith

theorem omitLabelLaw_isProbVec {m : ℕ} (hm : 1 ≤ m) (j : Fin (m + 1)) :
    IsProbVec (omitLabelLaw m j) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨fun a => by unfold omitLabelLaw; split <;> positivity, ?_⟩
  have pt : ∀ a, omitLabelLaw m j a = 1 / (m : ℝ) - if j = a then 1 / (m : ℝ) else 0 := by
    intro a
    unfold omitLabelLaw
    by_cases h : a = j
    · subst h
      simp
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl fun a _ => pt a, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    ite_eq_left (Finset.mem_univ _), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- Two distinct omit-one-label laws are at total variation `1 / m`. -/
theorem omitLabelLaw_tv {m : ℕ} {i j : Fin (m + 1)} (hij : i ≠ j) :
    totalVariation (omitLabelLaw m i) (omitLabelLaw m j) = 1 / m := by
  have pt : ∀ a, |omitLabelLaw m i a - omitLabelLaw m j a| =
      (if i = a then 1 / (m : ℝ) else 0) + (if j = a then 1 / (m : ℝ) else 0) := by
    intro a
    unfold omitLabelLaw
    by_cases hi : a = i
    · subst hi
      simp [hij, Ne.symm hij]
    · by_cases hj : a = j
      · subst hj
        simp [hi, Ne.symm hi]
      · simp [hi, hj, Ne.symm hi, Ne.symm hj]
  unfold totalVariation
  rw [Finset.sum_congr rfl fun a _ => pt a, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
  ring

/-- Draws whose laws are the `m + 1` omit-one-label laws on distinct labels contain a pair
disagreeing with probability at least `2 / (m + 1)`. -/
theorem omit_label_pair_floor : OmitLabelPairFloor := by
  intro Ω V _ _ _ μ _ m e X hm inj fib cal
  classical
  have zero : ∀ v, ∃ j, μ.real {u | X j u = v} = 0 := by
    intro v
    by_cases h : ∃ k, e k = v
    · obtain ⟨k, hk⟩ := h
      refine ⟨k, ?_⟩
      rw [cal k v]
      unfold pushMass
      apply Finset.sum_eq_zero
      intro x _
      split_ifs with hx
      · have : x = k := inj (hx.trans hk.symm)
        subst this
        simp [omitLabelLaw]
      · rfl
    · refine ⟨0, ?_⟩
      rw [cal 0 v]
      unfold pushMass
      apply Finset.sum_eq_zero
      intro x _
      rw [ite_eq_right fun hx => h ⟨x, hx⟩]
  have floor := no_common_label_floor μ X fib zero
  simp only [Fintype.card_fin] at floor
  push_cast at floor
  refine exists_pair_ge (fun i j => μ.real {u | X i u ≠ X j u}) (2 / ((m : ℝ) + 1))
    (by simp only [Fintype.card_fin]; omega) (fun i => by simp) ?_
  simp only [Fintype.card_fin]
  push_cast
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have : ((m : ℝ) + 1) * ((m : ℝ) + 1 - 1) * (2 / ((m : ℝ) + 1)) = 2 * ((m : ℝ) + 1 - 1) := by
    field_simp
  rw [this]
  exact floor

/-- On three or more labels no calibrated family of samplers on one noise space is
pairwise maximal over all laws. -/
theorem no_pairwise_maximal_shared_noise : NoPairwiseMaximalSharedNoise := by
  intro Ω V _ _ μ _ S card cal fib maximal
  classical
  obtain ⟨e⟩ : Nonempty (Fin 3 ↪ V) :=
    Function.Embedding.nonempty_of_card_le (by simpa using card)
  let P : Fin 3 → V → ℝ := fun j => pushMass e (omitLabelLaw 2 j)
  have hP : ∀ j, IsProbVec (P j) := fun j =>
    ⟨pushMass_nonneg _ (omitLabelLaw_isProbVec (by norm_num) j).1 ,
      by rw [pushMass_sum]; exact (omitLabelLaw_isProbVec (by norm_num) j).2⟩
  obtain ⟨i, j, hij, h⟩ := omit_label_pair_floor μ 2 e (fun j => S (P j)) (by norm_num)
    e.injective (fun j => fib _ (hP j)) (fun j => cal _ (hP j))
  have hh : μ.real {u | S (P i) u ≠ S (P j) u} = totalVariation (P i) (P j) :=
    maximal _ (hP i) _ (hP j)
  have low : (2 : ℝ) / 3 ≤ totalVariation (P i) (P j) := by
    rw [← hh]
    refine le_trans (le_of_eq ?_) h
    norm_num
  have tv := (OraclePrediction.push_tv_le e
    (omitLabelLaw 2 i) (omitLabelLaw 2 j)).trans_eq (omitLabelLaw_tv hij)
  change totalVariation (P i) (P j) ≤ 1 / ((2 : ℕ) : ℝ) at tv
  norm_num at tv
  linarith

end WhichStep.Basic.Coupling

end

end
