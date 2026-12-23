module

public import WhichStep.Replay.FewTimeSearch
public import WhichStep.Replay.RescueCouplingSearch

/-! # Cost of the integer coupling search, including unsuccessful trials -/

@[expose] public section

namespace WhichStep.Replay.CouplingSearch

open Basic.Probability (IsProbVec)
open scoped Finset

variable {V : Type} [Fintype V] [DecidableEq V] {D s : ℕ} {p q : V → ℕ}

/-- A proposed table cannot overspend either margin. This applies even when the
final equality test rejects the table. -/
theorem integerPeel_le (r : ℕ) (S : Finset (V × V)) {J : V → V → ℕ}
    (hJ : (integerPeel r S p q).value = some J) :
    (∀ i, ∑ j, J i j ≤ p i) ∧ (∀ j, ∑ i, J i j ≤ q j) := by
  induction r generalizing S p q J with
  | zero => simp [integerPeel] at hJ; simp [← hJ]
  | succ r ih =>
    cases h : leaf S with
    | none => simp [integerPeel, h] at hJ
    | some c =>
      simp only [integerPeel, h, Option.map_eq_some_iff] at hJ
      obtain ⟨K, hk, rfl⟩ := hJ
      obtain ⟨rows, cols⟩ := ih _ hk
      rcases c with ⟨a,b⟩
      have hw₁ : min (p a) (q b) ≤ p a := min_le_left _ _
      have hw₂ : min (p a) (q b) ≤ q b := min_le_right _ _
      constructor
      · intro i
        have u := rows i
        by_cases hi : i = a
        · subst i
          simp [deduct] at u
          simp [restore, Finset.sum_add_distrib]
          omega
        · simpa [restore, deduct, hi] using u
      · intro j
        have u := cols j
        by_cases hj : j = b
        · subst j
          simp [deduct] at u
          simp [restore, Finset.sum_add_distrib]
          omega
        · simpa [restore, deduct, hj] using u

private theorem peel_max (r : ℕ) (S : Finset (V × V)) (hp : ∀ i, p i ≤ D)
    (hq : ∀ i, q i ≤ D) (hv : (Fintype.card V)^2 ≤ D) (hs : #S ≤ D) :
    (integerPeel r S p q).largest ≤ D := by
  induction r generalizing S p q with
  | zero => exact hv
  | succ r ih =>
    have ht : ((integerPeel (r+1) S p q).value.elim 0 fun J =>
        Finset.univ.sup fun i => Finset.univ.sup (J i)) ≤ D := by
      cases he : (integerPeel (r+1) S p q).value with
      | none => exact Nat.zero_le _
      | some J =>
        have hrow := (integerPeel_le _ _ he).1
        exact Finset.sup_le fun i _ => Finset.sup_le fun j _ =>
          (Finset.single_le_sum (f := J i) (fun k _ => Nat.zero_le _) (Finset.mem_univ j)).trans
            ((hrow i).trans (hp i))
    cases h : leaf S with
    | none => simpa [integerPeel, h] using hs
    | some c =>
      simp only [integerPeel, h] at ht ⊢
      exact max_le hs (max_le ((min_le_left _ _).trans (hp _))
        (max_le ht (ih (S.erase c)
          (fun i => (Nat.sub_le _ _).trans (hp i)) (fun j => (Nat.sub_le _ _).trans (hq j))
          (Finset.card_erase_le.trans hs))))

private theorem peel_steps (r : ℕ) (S : Finset (V × V)) (a : ℕ) (hs : #S ≤ a) :
    (integerPeel r S p q).steps ≤ (Fintype.card V)^2 + r * pivotWork (Fintype.card V) a := by
  induction r generalizing S p q with
  | zero => simp [integerPeel]
  | succ r ih =>
    have hp : pivotWork (Fintype.card V) #S ≤ pivotWork (Fintype.card V) a := by
      unfold pivotWork
      gcongr
    rw [Nat.succ_mul]
    cases h : leaf S with
    | none => simp only [integerPeel, h]; omega
    | some c =>
      simp only [integerPeel, h]
      apply (Nat.add_le_add hp (ih (S.erase c) (Finset.card_erase_le.trans hs))).trans
      omega

private theorem trial_bounds (S : Finset (V × V)) (a : ℕ) (hs : #S ≤ a)
    (hp : ∀ i, p i ≤ D) (hq : ∀ i, q i ≤ D) (hv : (Fintype.card V)^2 ≤ D) :
    (integerTrial p q S).steps ≤ trialWork (Fintype.card V) a ∧
      (integerTrial p q S).largest ≤ D := by
  have hb := peel_max #S S hp hq hv ((Finset.card_le_univ S).trans (by simpa [sq] using hv))
  have hc := (peel_steps (p := p) (q := q) #S S a hs).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _)
  simp only [integerTrial]
  cases h : (integerPeel #S S p q).value with
  | none => exact ⟨hc.trans (Nat.le_add_right _ _), hb⟩
  | some J =>
    obtain ⟨hrow, hcol⟩ := integerPeel_le _ _ h
    exact ⟨Nat.add_le_add_right hc _, max_le hb (max_le
      (Finset.sup_le fun i _ => (hrow i).trans (hp i))
      (Finset.sup_le fun i _ => (hcol i).trans (hq i)))⟩

private theorem enum_counts (hp : ∑ i, p i = D) (hq : ∑ i, q i = D)
    (hs : #({i | 0 < p i} : Finset V) ≤ s) (ht : #({i | 0 < q i} : Finset V) ≤ s) :
    (integerEnumeration p q).steps ≤ enumerationWork (Fintype.card V) s ∧
    (integerEnumeration p q).largest ≤ max (2^(s*s) * (Fintype.card V + 1)^2) D := by
  let v := Fintype.card V
  let a := s*s
  let m := max (2^a * (v+1)^2) D
  have hv : v^2 ≤ m := by
    refine le_trans ?_ (le_max_left _ _)
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  have hp' (i : V) : p i ≤ m :=
    (Finset.single_le_sum (f := p) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (hp.le.trans (le_max_right _ _))
  have hq' (i : V) : q i ≤ m :=
    (Finset.single_le_sum (f := q) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (hq.le.trans (le_max_right _ _))
  have ha : #(cells p q) ≤ a := by
    rw [cells, Finset.card_product]
    exact Nat.mul_le_mul hs ht
  have hm : #(cells p q).powerset ≤ 2^a := by
    rw [Finset.card_powerset]
    exact Nat.pow_le_pow_right (by decide) ha
  have hu (S : Finset (V × V)) (hS : S ∈ (cells p q).powerset) :=
    trial_bounds S a ((Finset.card_le_card (Finset.mem_powerset.mp hS)).trans ha) hp' hq' hv
  simp only [integerEnumeration, enumerationWork]
  constructor
  · apply Nat.add_le_add
    · unfold maskWork
      gcongr
    · apply le_trans _ (Nat.mul_le_mul_right _ hm)
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun S hS => Nat.add_le_add (hu S hS).1 ?_
      exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hm)
  · exact max_le ((Nat.mul_le_mul_right _ hm).trans (le_max_left _ _))
      (max_le (max_le (Finset.sup_le fun i _ => hp' i) (Finset.sup_le fun i _ => hq' i))
        (Finset.sup_le fun S hS => (hu S hS).2))

private theorem width (v s D : ℕ) :
    (max (2^(s*s) * (v+1)^2) D).size + 1 ≤ enumerationBits v s D := by
  apply Nat.succ_le_succ
  apply Nat.size_le.mpr
  apply max_lt_iff.mpr
  constructor
  · rw [Nat.add_assoc, Nat.pow_add, Nat.pow_add, Nat.mul_comm 2, pow_mul 2 (v+1).size 2]
    apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_left _ (by positivity))
    exact Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left (Nat.lt_size_self (v+1)) (by decide : 2 ≠ 0)) (by positivity)
  · exact (Nat.lt_size_self D).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem integerEnumeration_bounds (hp : ∑ i, p i = D) (hq : ∑ i, q i = D)
    (hs : #{i | 0 < p i} ≤ s) (ht : #{i | 0 < q i} ≤ s) :
    (integerEnumeration p q).steps ≤ enumerationWork (Fintype.card V) s ∧
    (integerEnumeration p q).largest.size + 1 ≤ enumerationBits (Fintype.card V) s D ∧
    bitWork (integerEnumeration p q) ≤
      enumerationWork (Fintype.card V) s * enumerationBits (Fintype.card V) s D := by
  obtain ⟨h, m⟩ := enum_counts hp hq hs ht
  have w := (Nat.succ_le_succ (Nat.size_le_size m)).trans (width _ _ _)
  exact ⟨h, w, Nat.mul_le_mul h w⟩

omit [DecidableEq V] in
theorem law_of_total (hD : 0 < D) (hp : ∑ i, p i = D) :
    IsProbVec fun i => (p i : ℝ) / D := by
  refine ⟨fun i => by positivity, ?_⟩
  rw [← Finset.sum_div, ← Nat.cast_sum, hp, div_self (by positivity)]

/-- **Correctness, word operations and bit charges for integer enumeration.** -/
theorem integerSearchTime : IntegerSearchTime := by
  intro V _ _ p q D s hD hp hq hs ht
  refine ⟨?_, integerEnumeration_bounds hp hq hs ht⟩
  rw [integerEnumeration_image p q hD]
  exact Set.ext fun _ => mem_couplingSearch (law_of_total hD hp) (law_of_total hD hq)

end WhichStep.Replay.CouplingSearch
