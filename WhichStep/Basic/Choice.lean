module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import WhichStep.Basic.Probability

/-! # Softmax, signs of bits, and rankings -/

@[expose] public section

section

/-! ## Bounding the logistic sigmoid by the exponential -/

namespace WhichStep.Basic.Choice

/-- The sigmoid lies below the exponential. -/
theorem sigmoid_le_exp (x : ℝ) : Real.sigmoid x ≤ Real.exp x := by
  rw [Real.sigmoid_def]
  calc
    _ ≤ (Real.exp (-x))⁻¹ := inv_anti₀ (Real.exp_pos _) (by linarith [Real.exp_pos (-x)])
    _ = _ := by rw [Real.exp_neg, inv_inv]

end WhichStep.Basic.Choice

end

section

/-! ## Signs of bits

`boolSign b` is `1` for `true` and `-1` for `false`, in any ring.
-/

namespace WhichStep.Basic.Choice

open Finset

section Bool

variable {R : Type*} [Ring R]

/-- The sign of a bit: `true ↦ 1`, `false ↦ -1`. -/
def boolSign (b : Bool) : R := if b then 1 else -1

@[simp] theorem boolSign_true : (boolSign true : R) = 1 := rfl

@[simp] theorem boolSign_false : (boolSign false : R) = -1 := rfl

/-- Flipping a bit negates its sign. -/
theorem boolSign_not (b : Bool) : (boolSign (!b) : R) = -boolSign b := by
  cases b <;> simp

/-- Every bit sign squares to one. -/
@[simp] theorem boolSign_mul_self (b : Bool) : (boolSign b : R) * boolSign b = 1 := by
  cases b <;> simp

theorem boolSign_sq (b : Bool) : (boolSign b : R) ^ 2 = 1 := by
  rw [sq, boolSign_mul_self]

theorem abs_boolSign (b : Bool) : |(boolSign b : ℝ)| = 1 := by
  cases b <;> simp

end Bool

end WhichStep.Basic.Choice

end

section

/-! ## Softmax, log-sum-exp and exponential tilting

For a finite type `A` of alternatives and a score (logit) vector `s : A → ℝ`:

* `partition s = ∑ i, exp (s i)` is the partition function;
* `softmax s i = exp (s i) / partition s`;
* `maskedSoftmax S s` is softmax restricted to a finite menu `S`, zero off `S`;
* `tilt p e i = p i * exp (e i) / ∑ j, p j * exp (e j)` reweights a probability
  vector `p` by `exp e` and renormalises.
-/

namespace WhichStep.Basic.Choice

open Finset Real

noncomputable section

variable {A : Type*}

section Full

variable [Fintype A]

/-- The partition function `∑ i, exp (s i)` of a score vector. -/
def partition (s : A → ℝ) : ℝ := ∑ i, Real.exp (s i)

/-- Softmax of a score vector: `softmax s i = exp (s i) / ∑ j, exp (s j)`. -/
def softmax (s : A → ℝ) (i : A) : ℝ := Real.exp (s i) / partition s

theorem partition_pos [Nonempty A] (s : A → ℝ) : 0 < partition s :=
  Finset.sum_pos (fun i _ => Real.exp_pos (s i)) Finset.univ_nonempty

theorem softmax_nonneg (s : A → ℝ) (i : A) : 0 ≤ softmax s i :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem softmax_pos [Nonempty A] (s : A → ℝ) (i : A) : 0 < softmax s i :=
  div_pos (Real.exp_pos _) (partition_pos s)

theorem softmax_sum [Nonempty A] (s : A → ℝ) : ∑ i, softmax s i = 1 := by
  simp only [softmax, ← Finset.sum_div]
  exact div_self (partition_pos s).ne'

theorem log_softmax [Nonempty A] (s : A → ℝ) (i : A) :
    Real.log (softmax s i) = s i - Real.log (partition s) := by
  rw [softmax, Real.log_div (Real.exp_ne_zero _) (partition_pos s).ne', Real.log_exp]

end Full

section Masked

variable [DecidableEq A]

/-- Softmax restricted to a finite menu `S`: proportional to `exp (s i)` on `S` and zero
off `S`. -/
def maskedSoftmax (S : Finset A) (s : A → ℝ) (i : A) : ℝ :=
  if i ∈ S then Real.exp (s i) / ∑ j ∈ S, Real.exp (s j) else 0

theorem maskedSoftmax_of_mem {S : Finset A} (s : A → ℝ) {i : A} (hi : i ∈ S) :
    maskedSoftmax S s i = Real.exp (s i) / ∑ j ∈ S, Real.exp (s j) := ite_eq_left hi

theorem maskedSoftmax_of_not_mem {S : Finset A} (s : A → ℝ) {i : A} (hi : i ∉ S) :
    maskedSoftmax S s i = 0 := ite_eq_right hi

omit [DecidableEq A] in
theorem maskedSoftmax_denom_pos {S : Finset A} (s : A → ℝ) (ne : S.Nonempty) :
    0 < ∑ j ∈ S, Real.exp (s j) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ne

theorem maskedSoftmax_nonneg (S : Finset A) (s : A → ℝ) (i : A) : 0 ≤ maskedSoftmax S s i := by
  unfold maskedSoftmax
  split
  · exact div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  · exact le_rfl

theorem maskedSoftmax_pos_iff {S : Finset A} (s : A → ℝ) (ne : S.Nonempty) (i : A) :
    0 < maskedSoftmax S s i ↔ i ∈ S := by
  by_cases hi : i ∈ S
  · simp only [maskedSoftmax, hi, ite_true, iff_true]
    exact div_pos (Real.exp_pos _) (maskedSoftmax_denom_pos s ne)
  · simp [maskedSoftmax, hi]

theorem maskedSoftmax_sum [Fintype A] {S : Finset A} (s : A → ℝ) (ne : S.Nonempty) :
    ∑ i, maskedSoftmax S s i = 1 := by
  simp only [maskedSoftmax, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div,
    div_self (maskedSoftmax_denom_pos s ne).ne']

theorem log_maskedSoftmax {S : Finset A} (s : A → ℝ) (ne : S.Nonempty) {i : A} (hi : i ∈ S) :
    Real.log (maskedSoftmax S s i) = s i - Real.log (∑ j ∈ S, Real.exp (s j)) := by
  rw [maskedSoftmax_of_mem s hi,
    Real.log_div (Real.exp_ne_zero _) (maskedSoftmax_denom_pos s ne).ne', Real.log_exp]

end Masked

section Tilt

variable [Fintype A]

/-- Exponential tilting of a weight vector `p` by an additive logit edit `e`:
`tilt p e i = p i * exp (e i) / ∑ j, p j * exp (e j)`. Entries with `p i = 0` stay zero. -/
def tilt (p e : A → ℝ) (i : A) : ℝ :=
  p i * (Real.exp (e i) / ∑ j, p j * Real.exp (e j))

end Tilt

end

end WhichStep.Basic.Choice

end

section

/-! ## Softmax as a law -/

namespace WhichStep.Basic.Choice

open Finset Real
open Probability (IsProbVec)

variable {A : Type*}

section Full

variable [Fintype A]

/-- Softmax of a score vector on a nonempty finite type is a probability vector. -/
theorem isProbVec_softmax [Nonempty A] (s : A → ℝ) : IsProbVec (softmax s) :=
  ⟨softmax_nonneg s, softmax_sum s⟩

end Full

section Masked

variable [DecidableEq A]

/-- Masked softmax on a nonempty menu is a probability vector. -/
theorem isProbVec_maskedSoftmax [Fintype A] {S : Finset A} (s : A → ℝ) (ne : S.Nonempty) :
    IsProbVec (maskedSoftmax S s) :=
  ⟨maskedSoftmax_nonneg S s, maskedSoftmax_sum s ne⟩

end Masked

end WhichStep.Basic.Choice

end

section

/-! ## The three-token alphabet

The tokens `a`, `b` and `c` name the three elements of `Fin 3` in order.
-/

namespace WhichStep.Basic.Choice

/-- The three-token vocabulary. -/
abbrev ThreeToken := Fin 3

namespace ThreeToken

/-- The first of the three tokens, `0`. -/
@[match_pattern] abbrev a : ThreeToken := 0
/-- The second of the three tokens, `1`. -/
@[match_pattern] abbrev b : ThreeToken := 1
/-- The third of the three tokens, `2`. -/
@[match_pattern] abbrev c : ThreeToken := 2

@[simp] theorem a_ne_c : a ≠ c := by decide

@[simp] theorem b_ne_c : b ≠ c := by decide
@[simp] theorem c_ne_a : c ≠ a := by decide
@[simp] theorem c_ne_b : c ≠ b := by decide

end ThreeToken

end WhichStep.Basic.Choice

end

section

/-! ## Winner predicates -/

namespace WhichStep.Basic.Choice

variable {ι β : Type*}

section Preorder

variable [Preorder β]

/-- `i` is on the menu `S` and attains the maximum score over `S`. -/
def WeakWinnerOn (S : Set ι) (s : ι → β) (i : ι) : Prop :=
  i ∈ S ∧ ∀ j ∈ S, s j ≤ s i

end Preorder

end WhichStep.Basic.Choice

end

section

namespace WhichStep.Basic.Choice

open Probability

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- A permutation maps each token to its rank. The highest rank on a menu
is its unique winner. -/
def rankWinnerEvent (S : Finset V) (x : V) : Set (Equiv.Perm V) :=
  {r | WeakWinnerOn (S : Set V) (fun i => r i) x}

/-- The two parity classes use equal weights within their own support. The
coefficient doubles the ambient uniform mass. -/
noncomputable def rankParityLaw (even : Bool) (r : Equiv.Perm V) : ℝ :=
  if Equiv.Perm.sign r = (if even then 1 else -1) then 2 * uniformVec (Equiv.Perm V) r else 0

/-- On four or more alternatives, the opposite ranking parities give the
same uniform choice law on every nonempty menu and disjoint ranking laws. -/
def RankParityMenuAmbiguity (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  4 ≤ Fintype.card V →
    IsProbVec (rankParityLaw (V := V) true) ∧ IsProbVec (rankParityLaw (V := V) false) ∧
    totalVariation (rankParityLaw (V := V) true) (rankParityLaw (V := V) false) = 1 ∧
    ∀ (even : Bool) (S : Finset V) (x : V), x ∈ S →
      eventMass (rankParityLaw even) (rankWinnerEvent S x) = 1 / (S.card : ℝ)

end WhichStep.Basic.Choice

end

section

/-! For at least four labels the uniform laws on the even and on the odd rankings give each member
of a menu the same chance to win. This is the max version of Theorem 4 in Broder and Mitzenmacher,
*Completeness and robustness properties of min-wise independent permutations* (2001),
<https://www.eecs.harvard.edu/~michaelm/postscripts/rsa2001.pdf>. The even rankings are also Example
1 of Franchi and Vsemirnov, *Min-wise independent groups* (2003),
<https://doi.org/10.1016/S0195-6698(03)00081-7>. A label transposition pairs both parity classes,
also for events confined to specified rank coordinates.
-/

namespace WhichStep.Basic.Choice

open Probability Finset
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V]

private theorem parity_atom_sum (r : Equiv.Perm V) :
    rankParityLaw true r + rankParityLaw false r = 2 * uniformVec (Equiv.Perm V) r := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign r) with plus | minus
  · simp [rankParityLaw, plus]
  · simp [rankParityLaw, minus]

private theorem parity_atom_nonneg (b : Bool) (r : Equiv.Perm V) : 0 ≤ rankParityLaw b r := by
  by_cases h : Equiv.Perm.sign r = (if b then 1 else -1)
  · rw [rankParityLaw, ite_eq_left h]
    exact mul_nonneg (by norm_num) (uniformVec_pos r).le
  · rw [rankParityLaw, ite_eq_right h]

private theorem parity_atom_swap (b : Bool) (r : Equiv.Perm V) {i j : V} (distinct : i ≠ j) :
    rankParityLaw b (r * Equiv.swap i j) = rankParityLaw (!b) r := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign r) with plus | minus
  · cases b <;> simp [rankParityLaw, map_mul, Equiv.Perm.sign_swap distinct, plus]
  · cases b <;> simp [rankParityLaw, map_mul, Equiv.Perm.sign_swap distinct, minus]

private theorem parity_events_add (A : Set (Equiv.Perm V)) :
    eventMass (rankParityLaw true) A + eventMass (rankParityLaw false) A =
      2 * eventMass (uniformVec (Equiv.Perm V)) A := by
  rw [eventMass_def, eventMass_def, eventMass_def, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro r _
  by_cases h : r ∈ A
  · simp only [h, ite_true, parity_atom_sum]
  · simp [h]

/-- Invariance under a single label transposition makes an event blind to
rank parity. Each parity then gives its ambient uniform probability. -/
theorem rankParity_eventMass_eq_uniform (A : Set (Equiv.Perm V)) {i j : V} (distinct : i ≠ j)
    (invariant : ∀ r : Equiv.Perm V, r * Equiv.swap i j ∈ A ↔ r ∈ A) (even : Bool) :
    eventMass (rankParityLaw even) A = eventMass (uniformVec (Equiv.Perm V)) A := by
  have same : eventMass (rankParityLaw true) A = eventMass (rankParityLaw false) A := by
    rw [eventMass_def, eventMass_def]
    let f (r : Equiv.Perm V) := if r ∈ A then rankParityLaw true r else 0
    calc
      ∑ r, f r = ∑ r, f ((Equiv.mulRight (Equiv.swap i j)) r) :=
        (Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) f).symm
      _ = _ := by
        apply sum_congr rfl
        intro r _
        simp only [f, Equiv.coe_mulRight, invariant, parity_atom_swap true r distinct, Bool.not_true]
  have sum := parity_events_add A
  cases even <;> linarith

omit [Fintype V] [LinearOrder V] in
private theorem two_members (S : Finset V) (h : 2 ≤ S.card) : ∃ i ∈ S, ∃ j ∈ S, i ≠ j :=
  Finset.one_lt_card.mp (by omega)

theorem rankParityLaw_isProbVec (h : 2 ≤ Fintype.card V) (even : Bool) :
    IsProbVec (rankParityLaw (V := V) even) := by
  obtain ⟨i, _, j, _, distinct⟩ := two_members (univ : Finset V) (by simpa using h)
  have whole := rankParity_eventMass_eq_uniform (Set.univ : Set (Equiv.Perm V)) distinct
    (by intro r; simp) even
  simp only [eventMass_univ, isProbVec_uniformVec.sum_eq_one] at whole
  exact ⟨parity_atom_nonneg even, whole⟩

/-- The two parity laws are supported on disjoint orders. -/
theorem rankParityLaw_totalVariation (h : 2 ≤ Fintype.card V) :
    totalVariation (rankParityLaw (V := V) true) (rankParityLaw (V := V) false) = 1 := by
  have atom (r : Equiv.Perm V) :
      |rankParityLaw true r - rankParityLaw false r| = rankParityLaw true r + rankParityLaw false r := by
    have e := parity_atom_nonneg true r
    have o := parity_atom_nonneg false r
    rcases Int.units_eq_one_or (Equiv.Perm.sign r) with plus | minus
    · have zero : rankParityLaw false r = 0 := by simp [rankParityLaw, plus]
      rw [zero, sub_zero, add_zero, abs_of_nonneg e]
    · have zero : rankParityLaw true r = 0 := by simp [rankParityLaw, minus]
      rw [zero, zero_sub, zero_add, abs_neg, abs_of_nonneg o]
  simp only [totalVariation, atom, sum_add_distrib, (rankParityLaw_isProbVec h true).sum_eq_one,
    (rankParityLaw_isProbVec h false).sum_eq_one]
  norm_num

omit [Fintype V] in
private theorem swap_mem_iff (S : Finset V) {i j : V} (same : i ∈ S ↔ j ∈ S) (k : V) :
    Equiv.swap i j k ∈ S ↔ k ∈ S := by
  by_cases first : k = i
  · subst k
    simpa only [Equiv.swap_apply_left] using same.symm
  · by_cases second : k = j
    · subst k
      simpa only [Equiv.swap_apply_right] using same
    · rw [Equiv.swap_apply_of_ne_of_ne first second]

omit [Fintype V] in
private theorem winner_swap (S : Finset V) {i j : V} (same : i ∈ S ↔ j ∈ S)
    (r : Equiv.Perm V) (x : V) :
    r * Equiv.swap i j ∈ rankWinnerEvent S x ↔ r ∈ rankWinnerEvent S (Equiv.swap i j x) := by
  change (x ∈ S ∧ ∀ k ∈ S, r (Equiv.swap i j k) ≤ r (Equiv.swap i j x)) ↔
    ((Equiv.swap i j x) ∈ S ∧ ∀ k ∈ S, r k ≤ r (Equiv.swap i j x))
  constructor
  · rintro ⟨hx, wins⟩
    refine ⟨(swap_mem_iff S same x).mpr hx, fun k hk => ?_⟩
    have h := wins (Equiv.swap i j k) ((swap_mem_iff S same k).mpr hk)
    simpa only [Equiv.swap_apply_self] using h
  · rintro ⟨hx, wins⟩
    exact ⟨(swap_mem_iff S same x).mp hx, fun k hk =>
      wins _ ((swap_mem_iff S same k).mpr hk)⟩

private theorem uniform_event_relabel (A B : Set (Equiv.Perm V)) (i j : V)
    (h : ∀ r : Equiv.Perm V, r * Equiv.swap i j ∈ A ↔ r ∈ B) :
    eventMass (uniformVec (Equiv.Perm V)) A = eventMass (uniformVec (Equiv.Perm V)) B := by
  rw [eventMass_def, eventMass_def]
  let f (r : Equiv.Perm V) := if r ∈ A then uniformVec (Equiv.Perm V) r else 0
  calc
    ∑ r, f r = ∑ r, f ((Equiv.mulRight (Equiv.swap i j)) r) :=
      (Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) f).symm
    _ = _ := by simp only [f, Equiv.coe_mulRight, h, uniformVec_apply]

/-- The ambient uniform ranking law has uniform winners on each menu. -/
theorem uniformRank_menu_probability (S : Finset V) (x : V) (hx : x ∈ S) :
    eventMass (uniformVec (Equiv.Perm V)) (rankWinnerEvent S x) = 1 / (S.card : ℝ) := by
  let p := uniformVec (Equiv.Perm V)
  have same (y : V) (hy : y ∈ S) : eventMass p (rankWinnerEvent S y) = eventMass p (rankWinnerEvent S x) := by
    apply uniform_event_relabel _ _ y x
    intro r
    rw [winner_swap S (iff_of_true hy hx), Equiv.swap_apply_left]
  have mass : (∑ y ∈ S, eventMass p (rankWinnerEvent S y)) = 1 := by
    simp only [eventMass_def]
    rw [sum_comm]
    have single (r : Equiv.Perm V) : (∑ y ∈ S, if r ∈ rankWinnerEvent S y then p r else 0) = p r := by
      obtain ⟨y, hy, top⟩ := S.exists_max_image r ⟨x, hx⟩
      rw [sum_eq_single y]
      · exact ite_eq_left (show r ∈ rankWinnerEvent S y from ⟨hy, top⟩)
      · intro z hz different
        apply ite_eq_right
        intro h
        have eq := le_antisymm (top z hz) (h.2 y hy)
        exact different (r.injective eq)
      · exact fun bad => (bad hy).elim
    simp only [single]
    exact (isProbVec_uniformVec : IsProbVec p).sum_eq_one
  have repeated : (∑ y ∈ S, eventMass p (rankWinnerEvent S y)) =
      (S.card : ℝ) * eventMass p (rankWinnerEvent S x) := by
    calc
      _ = ∑ y ∈ S, eventMass p (rankWinnerEvent S x) := sum_congr rfl (fun y hy => same y hy)
      _ = _ := by simp
  rw [repeated] at mass
  apply (eq_div_iff (by exact_mod_cast (Finset.card_pos.mpr ⟨x, hx⟩).ne')).mpr
  rw [mul_comm]
  exact mass

/-- At four alternatives and above, no unpaired menu-choice report
distinguishes the uniform even and odd ranking laws. -/
theorem rankParityMenuAmbiguity : RankParityMenuAmbiguity V := by
  intro size
  have two : 2 ≤ Fintype.card V := by omega
  refine ⟨rankParityLaw_isProbVec two true, rankParityLaw_isProbVec two false,
    rankParityLaw_totalVariation two, ?_⟩
  intro even S x hx
  have pair : ∃ i j : V, i ≠ j ∧ x ≠ i ∧ x ≠ j ∧ (i ∈ S ↔ j ∈ S) := by
    by_cases h : 2 ≤ (S.erase x).card
    · obtain ⟨i, hi, j, hj, distinct⟩ := two_members (S.erase x) h
      have a := mem_erase.mp hi
      have b := mem_erase.mp hj
      exact ⟨i, j, distinct, a.1.symm, b.1.symm, iff_of_true a.2 b.2⟩
    · have erased := card_erase_of_mem hx
      have spare : 2 ≤ (univ \ S).card := by
        rw [card_sdiff_of_subset (subset_univ S), card_univ]
        omega
      obtain ⟨i, hi, j, hj, distinct⟩ := two_members (univ \ S) spare
      have a := (mem_sdiff.mp hi).2
      have b := (mem_sdiff.mp hj).2
      exact ⟨i, j, distinct, fun e => a (e ▸ hx), fun e => b (e ▸ hx), iff_of_false a b⟩
  obtain ⟨i, j, distinct, hi, hj, same⟩ := pair
  rw [← uniformRank_menu_probability S x hx]
  apply rankParity_eventMass_eq_uniform _ distinct _ even
  intro r
  rw [winner_swap S same r x, Equiv.swap_apply_of_ne_of_ne hi hj]

end WhichStep.Basic.Choice

end
