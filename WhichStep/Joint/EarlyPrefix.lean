module

public import WhichStep.Joint.EarlyPrefixStatement

/-! # Sorting the answers without changing the label law -/

@[expose] public section

namespace WhichStep.Joint.EarlyLabels

open Finset Basic.Probability

variable {X K : Type} [Fintype X]

private theorem order_inj (cap : X → ℝ) : Function.Injective (capOrder cap) := by
  intro x y e
  exact (Fintype.equivFin X).injective (congrArg (fun w => (ofLex w).2) e)

private theorem cap_of_order {cap : X → ℝ} {x y : X} (lt : capOrder cap x < capOrder cap y) :
    cap y ≤ cap x := by
  rcases Prod.Lex.lt_iff.mp lt with h | ⟨h, _⟩
  · exact (neg_lt_neg_iff.mp h).le
  · exact (neg_injective h).symm.le

private theorem rank_lt {key : X → K} {cap : X → ℝ} {x y : X} (same : key x = key y)
    (before : capOrder cap x < capOrder cap y) : capRank key cap x < capRank key cap y := by
  classical
  unfold capRank
  apply card_lt_card
  refine ⟨?_, ?_⟩
  · intro z h
    obtain ⟨hit, lt⟩ := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_univ _, hit.trans same, lt.trans before⟩
  · intro sub
    have h := sub (mem_filter.mpr ⟨mem_univ x, same, before⟩)
    exact lt_irrefl _ (mem_filter.mp h).2.2

/-- Even tied caps have distinct positions in one class. -/
theorem capRank_inj {key : X → K} {cap : X → ℝ} {x y : X} (same : key x = key y)
    (eq : capRank key cap x = capRank key cap y) : x = y := by
  rcases lt_trichotomy (capOrder cap x) (capOrder cap y) with h | h | h
  · exact (ne_of_lt (rank_lt same h) eq).elim
  · exact order_inj cap h
  · exact (ne_of_lt (rank_lt same.symm h) eq.symm).elim

/-- Minimize the sum of ranks of heavy answers over the feasible permutations.
A heavy answer behind a light answer would give a strictly cheaper swap. -/
private theorem ordered (key : X → K) (cap p : X → ℝ) (τ : ℝ) (ok : ∀ x, p x ≤ cap x) :
    ∃ σ : Equiv.Perm X, (∀ x, key (σ x) = key x) ∧ (∀ x, p x ≤ cap (σ x)) ∧
      ∀ x y, key (σ x) = key (σ y) → capOrder cap (σ x) < capOrder cap (σ y) →
        τ < p y → τ < p x := by
  classical
  let pool := univ.filter fun σ : Equiv.Perm X => (∀ x, key (σ x) = key x) ∧
    ∀ x, p x ≤ cap (σ x)
  let heavy := univ.filter fun x => τ < p x
  have start : pool.Nonempty := ⟨Equiv.refl X, mem_filter.mpr ⟨mem_univ _, fun _ => rfl, ok⟩⟩
  obtain ⟨σ, mem, best⟩ := exists_min_image pool
    (fun σ => ∑ x ∈ heavy, capRank key cap (σ x)) start
  obtain ⟨fixed, fits⟩ := (mem_filter.mp mem).2
  refine ⟨σ, fixed, fits, ?_⟩
  intro x y same before large
  by_contra small
  let π := (Equiv.swap x y).trans σ
  have left : π x = σ y := by simp [π]
  have right : π y = σ x := by simp [π]
  have other (z) (hx : z ≠ x) (hy : z ≠ y) : π z = σ z := by
    simp [π, Equiv.swap_apply_of_ne_of_ne hx hy]
  have inPool : π ∈ pool := by
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro z
      by_cases hx : z = x
      · rw [hx, left, ← same, fixed]
      by_cases hy : z = y
      · rw [hy, right, same, fixed]
      rw [other z hx hy, fixed]
    · intro z
      by_cases hx : z = x
      · rw [hx, left]
        exact (le_of_not_gt small).trans (large.le.trans (fits y))
      by_cases hy : z = y
      · rw [hy, right]
        exact (fits y).trans (cap_of_order before)
      rw [other z hx hy]
      exact fits z
  have improves : capRank key cap (π y) < capRank key cap (σ y) := by
    rw [right]
    exact rank_lt same before
  apply (best π inPool).not_gt
  refine sum_lt_sum ?_ ⟨y, mem_filter.mpr ⟨mem_univ _, large⟩, improves⟩
  intro z hz
  by_cases hy : z = y
  · exact hy.symm ▸ improves.le
  have hx : z ≠ x := fun e => small (e ▸ (mem_filter.mp hz).2)
  rw [other z hx hy]

theorem heavyPrefix : HeavyPrefix := by
  classical
  intro X K _ key cap p τ hp ok pos
  obtain ⟨σ, fixed, fits, sorted⟩ := ordered key cap p τ ok
  let H (k : K) := univ.filter fun y => key y = k ∧ τ < p (σ.symm y)
  refine ⟨σ, fun k => #(H k), fixed, fits, ?_, ?_⟩
  · intro k
    apply Nat.le_floor
    rw [le_div_iff₀ pos]
    calc
      (#(H k) : ℝ) * τ = ∑ _y ∈ H k, τ := by simp
      _ ≤ ∑ y ∈ H k, p (σ.symm y) := sum_le_sum fun y hy => (mem_filter.mp hy).2.2.le
      _ ≤ ∑ y, p (σ.symm y) := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun _ _ _ => hp.nonneg _
      _ = 1 := (σ.symm.sum_comp p).trans hp.sum_eq_one
  · intro x
    unfold capRank
    constructor
    · intro large
      apply card_lt_card
      refine ⟨?_, ?_⟩
      · intro y hy
        obtain ⟨same, before⟩ := (mem_filter.mp hy).2
        refine mem_filter.mpr ⟨mem_univ _, same.trans (fixed x), ?_⟩
        exact sorted (σ.symm y) x (by simpa) (by simpa) large
      · intro sub
        have hit := sub (show σ x ∈ H (key x) from
          mem_filter.mpr ⟨mem_univ _, fixed x, by simpa⟩)
        exact lt_irrefl _ (mem_filter.mp hit).2.2
    · intro lt
      by_contra small
      apply lt.not_ge
      apply card_le_card
      intro y hy
      obtain ⟨same, large⟩ := (mem_filter.mp hy).2
      refine mem_filter.mpr ⟨mem_univ _, same.trans (fixed x).symm, ?_⟩
      rcases lt_trichotomy (capOrder cap y) (capOrder cap (σ x)) with h | h | h
      · exact h
      · rw [order_inj cap h, σ.symm_apply_apply] at large
        exact (small large).elim
      · exact (small (sorted x (σ.symm y) (by rw [σ.apply_symm_apply, same, fixed])
          (by simpa) large)).elim

/-- Counting padded guesses requires no factor depending on the answer alphabet. -/
theorem card_prefixGuesses {I S P L : Type} [Fintype I] [Fintype S] [Fintype P] [Fintype L]
    [DecidableEq I] [DecidableEq S] [DecidableEq P] [DecidableEq L] (m : ℕ) :
    Fintype.card (I → PrefixGuess S P L m) =
      (Fintype.card L ^ Fintype.card S *
        ((m + 1) * Fintype.card L ^ m) ^ (Fintype.card P ^ Fintype.card L)) ^ Fintype.card I := by
  simp [PrefixGuess]

private theorem schedules {S P L : Type} [Nonempty L] [DecidableEq S] {m : ℕ}
    (tag : X → Option S) (pen : X → L → P) (cap p : X → ℝ) (τ : ℝ) (f : X → L)
    (n : Option S × (L → P) → ℕ)
    (uniq : ∀ x y s, tag x = some s → tag y = some s → x = y)
    (size : ∀ k, n k ≤ m)
    (atFront : ∀ x, τ < p x ↔ capRank (fun y => (tag y, pen y)) cap x < n (tag x, pen x)) :
    ∃ g : PrefixGuess S P L m, ∀ x, prefixSchedule tag pen cap g x =
      if tag x ≠ none ∨ τ < p x then some (f x) else none := by
  classical
  let key (x : X) := (tag x, pen x)
  let rank := capRank key cap
  let special (s : S) := if h : ∃ y, tag y = some s then f h.choose else Classical.arbitrary L
  let entry (v : L → P) (j : Fin m) :=
    if h : ∃ y, key y = (none, v) ∧ rank y = j.val then f h.choose else Classical.arbitrary L
  let len (v : L → P) : Fin (m + 1) := ⟨n (none, v), Nat.lt_succ_of_le (size _)⟩
  refine ⟨(special, fun v => (len v, entry v)), ?_⟩
  intro x
  unfold prefixSchedule
  cases htag : tag x with
  | some s =>
    have hit : ∃ y, tag y = some s := ⟨x, htag⟩
    have eq := uniq hit.choose x s hit.choose_spec htag
    simp [special, hit, eq]
  | none =>
    have atx := atFront x
    rw [htag] at atx
    have lookup (j : Fin m) (hj : rank x = j.val) : entry (pen x) j = f x := by
      have hx : key x = (none, pen x) := by simp [key, htag]
      have hit : ∃ y, key y = (none, pen x) ∧ rank y = j.val := ⟨x, hx, hj⟩
      have eq := capRank_inj (hit.choose_spec.1.trans hx.symm)
        (show capRank key cap hit.choose = capRank key cap x from hit.choose_spec.2.trans hj.symm)
      simp [entry, hit, eq]
    by_cases h : τ < p x
    · simp only [ne_eq, not_true_eq_false, false_or, len, dite_eq_left (atx.mp h), ite_eq_left h,
        Option.some.injEq]
      exact lookup _ rfl
    · simp [len, h, mt atx.mpr h]

omit [Fintype X] in
private theorem push_perm {Z : Type} [Fintype Z] [DecidableEq X]
    (σ : Equiv.Perm X) (a : Z → X) (q : Z → ℝ) (x : X) :
    pushMass (σ ∘ a) q x = pushMass a q (σ.symm x) := by
  simp only [pushMass, Function.comp_apply, ← Equiv.eq_symm_apply]

theorem prefixAssignments : PrefixAssignments := by
  classical
  intro I X S P L Z _ _ _ _ _ tag pen cap a l q τ hq pos uniq fits
  let key (i : I) (x : X) := (tag i x, pen i x)
  choose σ n hs using fun i => heavyPrefix (key i) (cap i) (pushMass (a i) q) τ
    (isProbVec_pushMass (a i) hq) (fits i) pos
  let f (i : I) (x : X) := l i ((σ i).symm x)
  have atFront (i : I) (x : X) : τ < pushMass (σ i ∘ a i) q x ↔
      capRank (key i) (cap i) x < n i (key i x) := by
    rw [push_perm, (hs i).2.2.2]
    have h := (hs i).1 ((σ i).symm x)
    rw [Equiv.apply_symm_apply] at h
    rw [Equiv.apply_symm_apply, h]
  choose g hg using fun i => schedules (tag i) (pen i) (cap i)
    (pushMass (σ i ∘ a i) q) τ (f i) (n i) (uniq i) (hs i).2.2.1 (atFront i)
  refine ⟨σ, f, g, ?_, ?_, hg⟩
  · intro i x
    have eq := (hs i).1 x
    exact ⟨congrArg Prod.fst eq, congrArg Prod.snd eq, by simp [f]⟩
  · intro i x
    rw [push_perm]
    simpa using (hs i).2.1 ((σ i).symm x)

/-- A fixed label per answer gives the allocation required by the tuple program,
with no mass in any other label. -/
theorem prefixCoupling {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] {q : Z → ℝ} (hq : IsProbVec q) (a : Z → X)
    (f : X → Y) (label : Z → Y) (same : ∀ z, f (a z) = label z) :
    ∃ J : X → Y → ℝ, IsCoupling (pushMass a q) (pushMass label q) J ∧
      ∀ x y, J x y ≠ 0 → f x = y := by
  refine ⟨_, isCoupling_pushMass_pair hq.nonneg a label, ?_⟩
  intro x y nz
  by_contra ne
  apply nz
  unfold pushMass
  refine sum_eq_zero fun z _ => ite_eq_right ?_
  intro eq
  exact ne (by rw [← (Prod.mk.inj eq).1, same, (Prod.mk.inj eq).2])

/-- A grid guess for every joint label table. Each coordinate rounds down, losing at
most one unit of the denominator and preserving a probability of one exactly. -/
theorem tupleGuess {D : Type} {T : D → Type} [∀ j, Fintype (T j)]
    {u : ∀ j, T j → ℝ} (hu : ∀ j, IsProbVec (u j)) {Q : ℕ} (pos : 0 < Q) :
    ∃ g : ∀ j, T j → Fin (Q + 1), ∀ j a, 0 ≤ ((g j a).val : ℝ) / Q ∧
      ((g j a).val : ℝ) / Q ≤ u j a ∧ u j a ≤ ((g j a).val : ℝ) / Q + 1 / Q := by
  have q : (0 : ℝ) < Q := by exact_mod_cast pos
  have nn (j a) : 0 ≤ u j a * Q := mul_nonneg ((hu j).nonneg a) q.le
  have lt (j a) : ⌊u j a * Q⌋₊ < Q + 1 := by
    rw [Nat.floor_lt (nn j a), Nat.cast_add, Nat.cast_one]
    exact lt_of_le_of_lt (mul_le_of_le_one_left q.le ((hu j).le_one a)) (lt_add_one _)
  refine ⟨fun j a => ⟨_, lt j a⟩, ?_⟩
  intro j a
  refine ⟨div_nonneg (Nat.cast_nonneg _) q.le,
    (div_le_iff₀ q).mpr (Nat.floor_le (nn j a)), ?_⟩
  rw [← add_div, le_div_iff₀ q]
  exact (Nat.lt_floor_add_one _).le

/-- At most `N` tuple entries per depth require at most this many joint guesses.
The option alphabet does not enter the exponent. -/
theorem card_tupleGuesses {D : Type} {T : D → Type} [Fintype D] [DecidableEq D]
    [∀ j, Fintype (T j)] [∀ j, DecidableEq (T j)] {N : ℕ}
    (size : ∀ j, Fintype.card (T j) ≤ N) (Q : ℕ) :
    Fintype.card (∀ j, T j → Fin (Q + 1)) ≤ (Q + 1) ^ (Fintype.card D * N) := by
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ _ : D, (Q + 1) ^ N := by
      refine prod_le_prod fun j _ => ?_
      rw [Fintype.card_fun, Fintype.card_fin]
      exact Nat.pow_le_pow_right (Nat.succ_pos Q) (size j)
    _ = _ := by rw [prod_const, card_univ, ← pow_mul, mul_comm N]

/-- Feasibility for rows at different depths, with an arbitrary coding of labels.
Each new answer uses only the original draw at its own depth. The allocation has
the original label marginal, the guessed schedules and feasible answer masses. -/
theorem depthAllocations {D I X S P L Y : Type} {Z : D → Type}
    [∀ j, Fintype (Z j)] [Fintype X] [DecidableEq X] [Nonempty L] [DecidableEq S]
    [Fintype Y] [DecidableEq Y] (depth : I → D)
    (tag : I → X → Option S) (pen : I → X → L → P) (cap : I → X → ℝ)
    (a : ∀ i, Z (depth i) → X) (l : I → X → L) (q : ∀ j, Z j → ℝ) (τ : ℝ)
    (hq : ∀ j, IsProbVec (q j)) (pos : 0 < τ)
    (uniq : ∀ i x y s, tag i x = some s → tag i y = some s → x = y)
    (fits : ∀ i x, pushMass (a i) (q (depth i)) x ≤ cap i x)
    (code : I → L → P → Option S → Y) :
    ∃ (σ : I → Equiv.Perm X) (f : I → X → L) (g : I → PrefixGuess S P L ⌊1 / τ⌋₊)
      (J : I → X → Y → ℝ), ∀ i,
      let p := pushMass (σ i ∘ a i) (q (depth i))
      let label := fun z => code i (l i (a i z)) (pen i (a i z) (l i (a i z))) (tag i (a i z))
      (∀ x, tag i (σ i x) = tag i x ∧ pen i (σ i x) = pen i x ∧ f i (σ i x) = l i x) ∧
      (∀ x, p x ≤ cap i x) ∧
      (∀ x, prefixSchedule (tag i) (pen i) (cap i) (g i) x =
        if tag i x ≠ none ∨ τ < p x then some (f i x) else none) ∧
      IsCoupling p (pushMass label (q (depth i))) (J i) ∧
      (∀ x y, J i x y ≠ 0 → code i (f i x) (pen i x (f i x)) (tag i x) = y) := by
  classical
  choose π b guess same ok assigns using fun i =>
    prefixAssignments (I := Unit) (fun _ => tag i) (fun _ => pen i) (fun _ => cap i)
      (fun _ => a i) (fun _ => l i) (q (depth i)) τ (hq _) pos
      (fun _ => uniq i) (fun _ => fits i)
  let σ (i) := π i ()
  let f (i) := b i ()
  let after (i x) := code i (f i x) (pen i x (f i x)) (tag i x)
  let before (i) (z : Z (depth i)) :=
    code i (l i (a i z)) (pen i (a i z) (l i (a i z))) (tag i (a i z))
  have equal (i) (z : Z (depth i)) : after i ((σ i ∘ a i) z) = before i z := by
    obtain ⟨tagEq, penEq, listEq⟩ := same i () (a i z)
    simp only [after, before, σ, f, Function.comp_apply, tagEq, penEq, listEq]
  choose J joint support using fun i =>
    prefixCoupling (hq (depth i)) (σ i ∘ a i) (after i) (before i) (equal i)
  exact ⟨σ, f, fun i => guess i (), J, fun i =>
    ⟨same i (), ok i (), assigns i (), joint i, support i⟩⟩

end WhichStep.Joint.EarlyLabels
