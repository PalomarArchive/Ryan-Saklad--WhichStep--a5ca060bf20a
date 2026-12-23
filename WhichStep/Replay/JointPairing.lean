module

public import WhichStep.Replay.JointForcedStatement
public import WhichStep.Replay.ListsWithZeros

/-! # Which lists of laws force the joint law of all answers

All laws of a finite list are answered with one noise, by a sampler that is exact and stable on the
list. This file says when all such samplers give the answers the same joint law.

* `jointIsForcedIffPairs`: even with zeros, the joint law is forced exactly if each pair is.
  Suppose each pair is forced. Remove the laws with certain answers. If any remaining law uses
  four tokens, the remaining list must be a star. Otherwise at most three tokens occur in it.

For laws with full support there are also these descriptions.

* `jointIsForcedIffMiddle`: for three tokens, exactly if the list contains the law in the middle
  between every two of its laws.
* `jointIsForcedIffStar`: for four or more tokens, exactly if the list is a star. For three tokens
  a star is enough, too (`jointIsForced_of_isStar`).
* `jointIsForced_iff_forall_pair`: in all cases the joint law is forced exactly if the law of every
  pair of answers is.

The proof uses the laws in the middle. If the list contains them, then for every token `a` and every
two laws of the list there is one law of the list that has the answer `a` exactly if both have it.
So the event that all answers are as in a given table is an event about one law for each token in
the table. If the table has at most two tokens, this is an event about a pair of answers. On a star
other tables have probability zero. For three tokens a table can contain all of them. Then take the
event about the laws of the first two tokens, and split it by the answer to the third law. The parts
in which this answer is the first or the second token are again events about a pair.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Probability (IsFullSupport IsProbVec)
open Basic.Sampling (IsCalibratedOn MeasurableFibres)

universe u

variable {n : ℕ} {F : Set (Fin (n + 3) → ℝ)} {c p q : Fin (n + 3) → ℝ}

/-! ### Tables of answers -/

/-- The table `t` of answers is stable on `F`: between two laws of `F` the token changes only to
one whose odds rise. -/
private def IsStableTable (F : Set (Fin (n + 3) → ℝ))
    (t : (Fin (n + 3) → ℝ) → Fin (n + 3)) : Prop :=
  ∀ p ∈ F, ∀ q ∈ F, t p ≠ t q → q (t p) * p (t q) < q (t q) * p (t p)

/-- A forced joint law forces the law of every pair. -/
theorem JointIsForced.pair (fin : F.Finite) (forced : JointIsForced.{u} F) (hp : p ∈ F)
    (hq : q ∈ F) : PairIsForced.{u} F p q := by
  classical
  intro Ω Ω' _ _ μ μ' _ _ S S' fib fib' cal cal' stab stab' a b
  have := fin.to_subtype
  have := Fintype.ofFinite F
  let A : Finset (F → Fin (n + 3)) := {t | t ⟨p, hp⟩ = a ∧ t ⟨q, hq⟩ = b}
  have sum {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
      {S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)} (fib : ∀ r, MeasurableFibres (S r)) :
      μ {ω | S p ω = a ∧ S q ω = b} = ∑ t ∈ A, μ {ω | ∀ r : F, S r ω = t r} := by
    have eq (t : F → Fin (n + 3)) :
        {ω | ∀ r : F, S r ω = t r} = (fun ω (r : F) => S r ω) ⁻¹' {t} := by
      ext ω
      simp [funext_iff]
    simp only [eq]
    rw [sum_measure_preimage_singleton A fun t _ => ?_]
    · congr 1
      ext ω
      simp [A]
    · rw [← eq, ofPred_forall]
      exact .iInter fun r => fib r (t r)
  rw [sum μ fib, sum μ' fib']
  refine Finset.sum_congr rfl fun t _ => ?_
  have h := forced fib fib' cal cal' stab stab' fun r => if hr : r ∈ F then t ⟨r, hr⟩ else 0
  have eq {Ω : Type u} (S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)) :
      {ω | ∀ r ∈ F, S r ω = if hr : r ∈ F then t ⟨r, hr⟩ else 0} =
        {ω | ∀ r : F, S r ω = t r} := by
    ext ω
    simp only [mem_ofPred_eq, Subtype.forall]
    exact forall₂_congr fun r hr => by rw [dite_eq_left hr]
  rwa [eq, eq] at h

/-- Let `F` contain the law in the middle between `p` and `q`. Then there is a law `r` in `F` such
that in every stable table `p` and `q` both have the answer `a` exactly if `r` has it. -/
private theorem exists_common (laws : ∀ r ∈ F, IsProbVec r) (hp : p ∈ F) (hq : q ∈ F)
    (mid : HasMiddle F p q) (a : Fin (n + 3)) :
    ∃ r ∈ F, ∀ t, IsStableTable F t → (t p = a ∧ t q = a ↔ t r = a) := by
  obtain ⟨i, j, ρ, ne, rest, gain, lose, hm⟩ := mid
  obtain ⟨up, down⟩ := odds_of_middle (laws p hp).1 (laws q hq).1 rest gain lose rfl
  set m : Fin (n + 3) → ℝ := fun a => max (ρ * p a) (q a) / ∑ b, max (ρ * p b) (q b)
  have left {t} (ht : IsStableTable F t) (h : t m ≠ i) : t p = t m :=
    by_contra fun ne => (ht p hp m hm ne).not_ge (up _ h _)
  have right {t} (ht : IsStableTable F t) (h : t m ≠ j) : t q = t m :=
    by_contra fun ne => (ht q hq m hm ne).not_ge (down _ h _)
  by_cases hi : a = i
  · refine ⟨p, hp, fun t ht => ⟨And.left, fun h => ⟨h, ?_⟩⟩⟩
    grind
  · by_cases hj : a = j
    · refine ⟨q, hq, fun t ht => ⟨And.right, fun h => ⟨?_, h⟩⟩⟩
      grind
    · refine ⟨m, hm, fun t ht => ?_⟩
      grind

/-- Let `F` contain the law in the middle between every two of its laws, and let some law of `F`
have the property `P`. Then there is a law `r` in `F` such that in every stable table all laws of
`F` with the property `P` have the answer `a` exactly if `r` has it. -/
private theorem exists_common_of_set (fin : F.Finite) (laws : ∀ r ∈ F, IsProbVec r)
    (mid : ∀ p ∈ F, ∀ q ∈ F, HasMiddle F p q) (P : (Fin (n + 3) → ℝ) → Prop) (hp : p ∈ F)
    (hP : P p) (a : Fin (n + 3)) :
    ∃ r ∈ F, ∀ t, IsStableTable F t → ((∀ s ∈ F, P s → t s = a) ↔ t r = a) := by
  have key : ∀ G ⊆ F, G.Finite → ∃ r ∈ F, ∀ t, IsStableTable F t →
      ((t p = a ∧ ∀ s ∈ G, P s → t s = a) ↔ t r = a) := by
    intro G hG finG
    induction G, finG using Set.Finite.induction_on with
    | empty => exact ⟨p, hp, fun t _ => by simp⟩
    | @insert s G _ _ ih =>
      obtain ⟨r, hr, h⟩ := ih ((subset_insert _ _).trans hG)
      by_cases hs : P s
      · obtain ⟨r', hr', h'⟩ := exists_common laws hr (hG (mem_insert _ _)) (mid _ hr _
          (hG (mem_insert _ _))) a
        refine ⟨r', hr', fun t ht => ?_⟩
        rw [← h' t ht, ← h t ht, forall_mem_insert]
        tauto
      · refine ⟨r, hr, fun t ht => ?_⟩
        rw [← h t ht, forall_mem_insert]
        tauto
  obtain ⟨r, hr, h⟩ := key F subset_rfl fin
  exact ⟨r, hr, fun t ht => (h t ht).symm.trans ⟨And.right, fun h => ⟨h p hp hP, h⟩⟩ |>.symm⟩

/-! ### From the middle laws to the joint law -/

/-- When only three answers are possible, the probability of an event is the sum of three parts, one
for each answer. -/
private theorem measureReal_split {Ω V : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {σ : Ω → V} (fib : MeasurableFibres σ) {a b c : V} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (all : ∀ᵐ ω ∂μ, σ ω = a ∨ σ ω = b ∨ σ ω = c)
    (E : Set Ω) :
    μ.real E = μ.real (E ∩ {ω | σ ω = a}) + μ.real (E ∩ {ω | σ ω = b}) +
      μ.real (E ∩ {ω | σ ω = c}) := by
  rw [← measureReal_inter_add_sdiff (s := E) (fib a),
    ← measureReal_inter_add_sdiff (s := E \ {ω | σ ω = a}) (fib b), ← add_assoc]
  congr 1
  · congr 2
    ext ω
    grind
  apply measureReal_congr
  filter_upwards [all] with ω hω
  simp only [mem_sdiff, mem_inter_iff, mem_ofPred_eq]
  grind

/-- For both samplers the table of answers has the property `P` with the same probability. -/
private def Agree {Ω Ω' : Type u} [MeasurableSpace Ω] [MeasurableSpace Ω'] (μ : Measure Ω)
    (μ' : Measure Ω') (S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3))
    (S' : (Fin (n + 3) → ℝ) → Ω' → Fin (n + 3))
    (P : ((Fin (n + 3) → ℝ) → Fin (n + 3)) → Prop) : Prop :=
  μ.real {ω | P fun r => S r ω} = μ'.real {ω | P fun r => S' r ω}

/-- An answer almost surely has positive mass under its law. -/
private theorem ae_answer_pos {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)}
    (cal : IsCalibratedOn F μ S) (hp : p ∈ F) (vp : IsProbVec p) :
    ∀ᵐ ω ∂μ, 0 < p (S p ω) := by
  have each (a) : ∀ᵐ ω ∂μ, S p ω = a → 0 < p a := by
    rcases (vp.1 a).eq_or_lt with zero | pos
    · have null := (cal p hp a).trans zero.symm
      rw [measureReal_eq_zero_iff] at null
      exact (measure_eq_zero_iff_ae_notMem.mp null).mono fun _ h e => (h e).elim
    · exact ae_of_all _ fun _ _ => pos
  exact (ae_all_iff.mpr each).mono fun _ h => h _ rfl

/-- A token in the support of some law in the list. -/
private def Used (F : Set (Fin (n + 3) → ℝ)) (a : Fin (n + 3)) : Prop :=
  ∃ p ∈ F, 0 < p a

/-- Let `F` contain the law in the middle between every two of its laws. Suppose that there are
at most three tokens in the union of the supports, or that a stable table has at most two
different answers on `F`. Then the joint law is forced. -/
private theorem jointIsForced_of_middle (fin : F.Finite)
    (laws : ∀ r ∈ F, IsProbVec r) (mid : ∀ p ∈ F, ∀ q ∈ F, HasMiddle F p q)
    (few : (∀ a b c d, Used F a → Used F b → Used F c → Used F d →
        a ≠ b → a ≠ c → b ≠ c → d = a ∨ d = b ∨ d = c) ∨
      ∀ t, IsStableTable F t → ∃ a b, ∀ r ∈ F, t r = a ∨ t r = b) :
    JointIsForced.{u} F := by
  intro Ω Ω' _ _ μ μ' _ _ S S' fib fib' cal cal' stab stab' t₀
  have table {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
      {S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)} (stab : IsStableOn F μ S) :
      ∀ᵐ ω ∂μ, IsStableTable F fun r => S r ω :=
    (ae_ball_iff fin.countable).mpr fun p hp => (ae_ball_iff fin.countable).mpr fun q hq =>
      stab.ae_odds_rise hp hq
  have congr {P Q} (h : ∀ t, IsStableTable F t → (P t ↔ Q t)) (agree : Agree μ μ' S S' Q) :
      Agree μ μ' S S' P := by
    have eq : {ω | P fun r => S r ω} =ᵐ[μ] {ω | Q fun r => S r ω} := by
      filter_upwards [table stab] with ω hω using h _ hω
    have eq' : {ω | P fun r => S' r ω} =ᵐ[μ'] {ω | Q fun r => S' r ω} := by
      filter_upwards [table stab'] with ω hω using h _ hω
    exact (measureReal_congr eq).trans (agree.trans (measureReal_congr eq').symm)
  have pair {u v} (hu : u ∈ F) (hv : v ∈ F) (a b) :
      Agree μ μ' S S' fun t => t u = a ∧ t v = b := by
    obtain ⟨i, j, ρ, ne, rest, gain, lose, hm⟩ := mid u hu v hv
    obtain ⟨up, down⟩ := odds_of_middle (laws u hu).1 (laws v hv).1 rest gain lose rfl
    exact congrArg ENNReal.toReal
      (pairIsForced_of_middle hu hm hv ne up down fib fib' cal cal' stab stab' a b)
  suffices agree : Agree μ μ' S S' fun t => ∀ r ∈ F, t r = t₀ r from
    (measureReal_eq_measureReal_iff).mp agree
  rcases F.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp [Agree]
  by_cases used : ∀ p ∈ F, Used F (t₀ p)
  case neg =>
    push Not at used
    obtain ⟨r, hr, no⟩ := used
    have zero {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)} (cal : IsCalibratedOn F μ S) :
        μ {ω | ∀ s ∈ F, S s ω = t₀ s} = 0 := by
      refine measure_eq_zero_iff_ae_notMem.mpr ?_
      filter_upwards [ae_answer_pos cal hr (laws r hr)] with ω pos h
      exact no ⟨r, hr, (h r hr) ▸ pos⟩
    exact congrArg ENNReal.toReal ((zero cal).trans (zero cal').symm)
  have common {p} (hp : p ∈ F) :=
    exists_common_of_set fin laws mid (fun s => t₀ s = t₀ p) hp rfl (t₀ p)
  obtain ⟨u, hu, hu'⟩ := common hp
  by_cases one : ∀ r ∈ F, t₀ r = t₀ p
  · refine congr (fun t ht => ?_) (pair hu hu (t₀ p) (t₀ p))
    rw [← hu' t ht]
    grind
  push Not at one
  obtain ⟨q, hq, hqp⟩ := one
  obtain ⟨v, hv, hv'⟩ := common hq
  by_cases two : ∀ r ∈ F, t₀ r = t₀ p ∨ t₀ r = t₀ q
  · refine congr (fun t ht => ?_) (pair hu hv (t₀ p) (t₀ q))
    rw [← hu' t ht, ← hv' t ht]
    grind
  push Not at two
  obtain ⟨r, hr, hrp, hrq⟩ := two
  rcases few with small | few
  · obtain ⟨w, hw, hw'⟩ := common hr
    have all (x) (hx : Used F x) := small _ _ _ x (used _ hp) (used _ hq) (used _ hr)
      hx hqp.symm hrp.symm hrq.symm
    obtain ⟨u₁, hu₁, h₁⟩ := exists_common laws hu hw (mid u hu w hw) (t₀ p)
    obtain ⟨v₁, hv₁, h₂⟩ := exists_common laws hv hw (mid v hv w hw) (t₀ q)
    have whole := pair hu hv (t₀ p) (t₀ q)
    have first : Agree μ μ' S S' fun t => (t u = t₀ p ∧ t v = t₀ q) ∧ t w = t₀ p :=
      congr (fun t ht => by rw [← h₁ t ht]; tauto) (pair hu₁ hv (t₀ p) (t₀ q))
    have second : Agree μ μ' S S' fun t => (t u = t₀ p ∧ t v = t₀ q) ∧ t w = t₀ q :=
      congr (fun t ht => by rw [← h₂ t ht]; tauto) (pair hu hv₁ (t₀ p) (t₀ q))
    refine congr (Q := fun t => (t u = t₀ p ∧ t v = t₀ q) ∧ t w = t₀ r) (fun t ht => ?_) ?_
    · rw [← hu' t ht, ← hv' t ht, ← hw' t ht]
      refine ⟨fun h => ⟨⟨?_, ?_⟩, ?_⟩, fun h s hs => ?_⟩
      · exact fun s hs e => (h s hs).trans e
      · exact fun s hs e => (h s hs).trans e
      · exact fun s hs e => (h s hs).trans e
      · rcases all (t₀ s) (used s hs) with e | e | e
        · exact (h.1.1 s hs e).trans e.symm
        · exact (h.1.2 s hs e).trans e.symm
        · exact (h.2 s hs e).trans e.symm
    · have split := measureReal_split μ (fib w) hqp.symm hrp.symm hrq.symm
        ((ae_answer_pos cal hw (laws w hw)).mono fun _ h => all _ ⟨w, hw, h⟩)
        {ω | S u ω = t₀ p ∧ S v ω = t₀ q}
      have split' := measureReal_split μ' (fib' w) hqp.symm hrp.symm hrq.symm
        ((ae_answer_pos cal' hw (laws w hw)).mono fun _ h => all _ ⟨w, hw, h⟩)
        {ω | S' u ω = t₀ p ∧ S' v ω = t₀ q}
      simp only [Agree, ofPred_and] at *
      linarith
  · refine congr (Q := fun _ => False) (fun t ht => ⟨fun h => ?_, False.elim⟩) (by simp [Agree])
    obtain ⟨a, b, only⟩ := few t ht
    have := only p hp
    have := only q hq
    have := only r hr
    grind

/-! ### Stars -/

/-- Let `c`, `p` and `q` be laws in `F`, and let `p` and `q` lower the odds of at most one token of
`c` each. Then `F` contains the law in the middle between `p` and `q`. -/
theorem hasMiddle_of_lowersOne_of_prob (laws : ∀ r ∈ F, IsProbVec r) (hc : c ∈ F)
    (hp : p ∈ F) (hq : q ∈ F) (lowersp : LowersOne c p) (lowersq : LowersOne c q) :
    HasMiddle F p q := by
  obtain ⟨i, σ, restp, lowp⟩ := lowersp
  obtain ⟨j, τ, restq, lowq⟩ := lowersq
  have hσ := (lowersOne_factor_pos (laws c hc) (laws p hp) restp lowp).1
  have hτ := (lowersOne_factor_pos (laws c hc) (laws q hq) restq lowq).1
  have mem {r} (hr : r ∈ F) {κ : ℝ} (hκ : 0 < κ)
      (eq : ∀ a, max (τ / σ * p a) (q a) = κ * r a) :
      (fun a => max (τ / σ * p a) (q a) / ∑ b, max (τ / σ * p b) (q b)) ∈ F := by
    simp only [eq, ← Finset.mul_sum, (laws r hr).2, mul_one]
    convert hr using 2
    field_simp
  have scaled (a) (ha : a ≠ i) : τ / σ * p a = τ * c a := by
    rw [restp a ha]
    field_simp
  by_cases hij : i = j
  · subst hij
    obtain ⟨k, hk⟩ := exists_ne i
    have rest (a) (ha : a ≠ i) : q a = τ / σ * p a := by rw [restq a ha, scaled a ha]
    rcases le_total (q i) (τ / σ * p i) with le | le
    · refine ⟨k, i, τ / σ, hk, fun a _ ha => rest a ha, (rest k hk).ge, le,
        mem hp (div_pos hτ hσ) fun a => max_eq_left ?_⟩
      by_cases ha : a = i
      · exact ha ▸ le
      · exact (rest a ha).le
    · refine ⟨i, k, τ / σ, hk.symm, fun a ha _ => rest a ha, le, (rest k hk).le,
        mem hq one_pos fun a => (max_eq_right ?_).trans (one_mul _).symm⟩
      by_cases ha : a = i
      · exact ha ▸ le
      · exact (rest a ha).ge
  · have high : τ / σ * p i ≤ τ * c i := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hσ]
      nlinarith
    refine ⟨i, j, τ / σ, hij, fun a hai haj => by rw [restq a haj, scaled a hai],
      high.trans_eq (restq i hij).symm, lowq.trans_eq (scaled j (Ne.symm hij)).symm,
      mem hc hτ fun a => ?_⟩
    by_cases ha : a = i
    · subst ha
      rw [restq a hij, max_eq_right high]
    · rw [scaled a ha]
      refine max_eq_left ?_
      by_cases haj : a = j
      · exact haj ▸ lowq
      · exact (restq a haj).le

/-- A common centre gives a middle law for every pair of positive laws. -/
theorem hasMiddle_of_lowersOne (laws : ∀ r ∈ F, IsProbVec r ∧ IsFullSupport r) (hc : c ∈ F)
    (hp : p ∈ F) (hq : q ∈ F) (lowersp : LowersOne c p) (lowersq : LowersOne c q) :
    HasMiddle F p q :=
  hasMiddle_of_lowersOne_of_prob (fun r hr => (laws r hr).1) hc hp hq lowersp lowersq

/-- On a star a stable table has at most two different answers. -/
private theorem IsStar.two_answers (laws : ∀ r ∈ F, IsProbVec r) (star : IsStar F)
    {t : (Fin (n + 3) → ℝ) → Fin (n + 3)} (ht : IsStableTable F t) :
    ∃ a b, ∀ r ∈ F, t r = a ∨ t r = b := by
  obtain ⟨c, hc, star⟩ := star
  have lowered {u} (hu : u ∈ F) (h : t u ≠ t c) : ∃ ρ, ∀ a, a ≠ t c → u a = ρ * c a := by
    obtain ⟨j, ρ, rest, low⟩ := star u hu
    by_cases hj : t c = j
    · exact ⟨ρ, fun a ha => rest a (hj ▸ ha)⟩
    · exfalso
      have le : u (t u) ≤ ρ * c (t u) := by
        by_cases huj : t u = j
        · exact huj ▸ low
        · exact (rest _ huj).le
      have lt := ht c hc u hu h.symm
      rw [rest _ hj] at lt
      nlinarith [mul_le_mul_of_nonneg_right le ((laws c hc).1 (t c))]
  by_cases same : ∀ r ∈ F, t r = t c
  · exact ⟨t c, t c, fun r hr => .inl (same r hr)⟩
  · push Not at same
    obtain ⟨u, hu, hut⟩ := same
    refine ⟨t c, t u, fun r hr => or_iff_not_imp_left.mpr fun hrt => by_contra fun ne => ?_⟩
    obtain ⟨σ, hσ⟩ := lowered hu hut
    obtain ⟨τ, hτ⟩ := lowered hr hrt
    have lt := ht r hr u hu ne
    rw [hσ _ hut, hσ _ hrt, hτ _ hut, hτ _ hrt] at lt
    exact lt.ne (by ring)

/-- If one law uses at least four tokens, none is a point mass and the middle laws are
present, then the list is a star. -/
private theorem isStar_of_middle (fin : F.Finite) (laws : ∀ r ∈ F, IsProbVec r)
    (two : ∀ r ∈ F, ∀ i, ∃ a, a ≠ i ∧ 0 < r a)
    (mid : ∀ p ∈ F, ∀ q ∈ F, HasMiddle F p q) (hp : p ∈ F)
    (four : ∀ i j k, ∃ a, a ≠ i ∧ a ≠ j ∧ a ≠ k ∧ 0 < p a) : IsStar F := by
  let Raises (p r : Fin (n + 3) → ℝ) (i : Fin (n + 3)) : Prop :=
    ∃ σ, (∀ a, a ≠ i → r a = σ * p a) ∧ σ * p i < r i
  have centre {c} (hc : c ∈ F) (top : ∀ r ∈ F, ∀ i, ¬ Raises c r i) : IsStar F := by
    refine ⟨c, hc, fun p hp => ?_⟩
    obtain ⟨i, j, ρ, ne, rest, gain, lose, hm⟩ := mid c hc p hp
    have total : 0 < ∑ b, max (ρ * c b) (p b) :=
      lt_of_lt_of_le (by rw [(laws p hp).2]; exact one_pos : 0 < ∑ b, p b)
        (Finset.sum_le_sum fun _ _ => le_max_right _ _)
    have le : p i ≤ ρ * c i := by
      by_contra! lt
      refine top _ hm i ⟨ρ / ∑ b, max (ρ * c b) (p b), fun a ha => ?_, ?_⟩
      · dsimp only
        rw [(max_of_middle rest gain lose).1 a ha, div_mul_eq_mul_div]
      · dsimp only
        rw [max_eq_right gain, div_mul_eq_mul_div]
        exact div_lt_div_of_pos_right lt total
    refine ⟨j, ρ, fun a ha => ?_, lose⟩
    by_cases hai : a = i
    · exact hai ▸ le_antisymm le gain
    · exact rest a hai ha
  by_contra no
  have up {p} (hp : p ∈ F) : ∃ r ∈ F, ∃ i, Raises p r i := by
    by_contra! top
    exact no (centre hp top)
  obtain ⟨r₀, hr₀, i, h₀⟩ := up hp
  obtain ⟨o, ho, po⟩ := two p hp i
  obtain ⟨r, ⟨hr, σ, restr, gtr⟩, largest⟩ := {r ∈ F | Raises p r i}.exists_max_image
    (fun r => r i / r o) (fin.subset (sep_subset _ _)) ⟨r₀, hr₀, h₀⟩
  obtain ⟨s, hs, k, τ, rests, gts⟩ := up hr
  have hτ : 0 < τ := by
    obtain ⟨a, ha, sa⟩ := two s hs k
    exact pos_of_mul_pos_left (rests a ha ▸ sa) ((laws r hr).1 a)
  by_cases hki : k = i
  · subst k
    have le := largest s ⟨hs, τ * σ, fun a ha => by rw [rests a ha, restr a ha, mul_assoc], by
      nlinarith⟩
    have hσ : 0 < σ := by
      obtain ⟨a, ha, ra⟩ := two r hr i
      exact pos_of_mul_pos_left (restr a ha ▸ ra) ((laws p hp).1 a)
    have ro : 0 < r o := (restr o ho).symm ▸ mul_pos hσ po
    have so : 0 < s o := (rests o ho).symm ▸ mul_pos hτ ro
    rw [div_le_div_iff₀ so ro, rests o ho] at le
    nlinarith
  · obtain ⟨i', j', ρ, ne', rest, gain, lose, -⟩ := mid p hp s hs
    obtain ⟨c, hci, hck, hcj, pc⟩ := four i k j'
    have small : ρ ≤ τ * σ := by
      have le : ρ * p c ≤ s c := by
        by_cases h : c = i'
        · exact h ▸ gain
        · exact (rest c h hcj).ge
      rw [rests c hck, restr c hci, ← mul_assoc] at le
      exact le_of_mul_le_mul_right le pc
    have large (e) (he : e ≠ i') (gt : τ * σ * p e < s e) : False := by
      have le : s e ≤ ρ * p e := by
        by_cases h : e = j'
        · exact h ▸ lose
        · exact (rest e he h).le
      exact (lt_of_mul_lt_mul_right (gt.trans_le le) ((laws p hp).1 e)).not_ge small
    by_cases h : i = i'
    · refine large k (fun e => hki (e.trans h.symm)) ?_
      rwa [mul_assoc, ← restr k hki]
    · refine large i h ?_
      rw [rests i (Ne.symm hki), mul_assoc]
      exact mul_lt_mul_of_pos_left gtr hτ

/-! ### The theorems -/

/-- **A star forces the joint law.** Take a finite list of laws on at least three tokens in which
every token has positive probability. If the list is a star, then the joint law of all answers is
forced. -/
theorem jointIsForced_of_isStar (fin : F.Finite) (laws : ∀ r ∈ F, IsProbVec r ∧ IsFullSupport r)
    (star : IsStar F) : JointIsForced.{u} F :=
  have ⟨_, hc, lowers⟩ := star
  jointIsForced_of_middle fin (fun r hr => (laws r hr).1)
    (fun p hp q hq => hasMiddle_of_lowersOne laws hc hp hq (lowers p hp) (lowers q hq))
    (.inr fun _ ht => star.two_answers (fun r hr => (laws r hr).1) ht)

/-- A list that forces the joint law contains the law in the middle between every two of its
laws. -/
private theorem JointIsForced.hasMiddle (fin : F.Finite)
    (laws : ∀ r ∈ F, IsProbVec r ∧ IsFullSupport r) (forced : JointIsForced.{u} F) :
    ∀ p ∈ F, ∀ q ∈ F, HasMiddle F p q :=
  fun p hp q hq => (pairIsForcedIff fin laws p hp q hq).mp (forced.pair fin hp hq)

/-- **Three tokens.** For a finite list of laws on three tokens in which every token has positive
probability, the joint law of all answers is forced if and only if the list contains the law in
the middle between every two of its laws. -/
theorem jointIsForcedIffMiddle : JointIsForcedIffMiddle.{u} :=
  fun fin laws => ⟨JointIsForced.hasMiddle fin laws,
    fun mid => jointIsForced_of_middle (n := 0) fin (fun r hr => (laws r hr).1) mid
      (.inl (by intro a b c d _ _ _ _ h₁ h₂ h₃; lia))⟩

/-- **Four or more tokens.** For a nonempty finite list of laws on at least four tokens in which
every token has positive probability, the joint law of all answers is forced if and only if the
list is a star. -/
theorem jointIsForcedIffStar : JointIsForcedIffStar.{u} :=
  fun {n} {_} fin ne laws => by
    refine ⟨fun forced => ?_, jointIsForced_of_isStar fin laws⟩
    obtain ⟨p, hp⟩ := ne
    refine isStar_of_middle fin (fun r hr => (laws r hr).1) ?_ (forced.hasMiddle fin laws) hp ?_
    · intro r hr i
      obtain ⟨a, ha⟩ := exists_ne i
      exact ⟨a, ha, (laws r hr).2 a⟩
    · intro i j k
      obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := {i, j, k}) (t := (Finset.univ : Finset (Fin (n + 4))))
        (Finset.card_le_three.trans_lt (by simp))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      exact ⟨a, ha.1, ha.2.1, ha.2.2, (laws p hp).2 a⟩

/-- Lowering a token does not enlarge the support. -/
private theorem support_of_lower (hc : c ∈ F) (laws : ∀ r ∈ F, IsProbVec r)
    (low : LowersOne c p) (a) (ha : 0 < p a) : 0 < c a := by
  obtain ⟨i, ρ, rest, loss⟩ := low
  have le : p a ≤ ρ * c a := if e : a = i then e ▸ loss else (rest a e).le
  by_contra! h
  rw [le_antisymm h ((laws c hc).1 a), mul_zero] at le
  exact ha.not_ge le

/-- Suppose every law has at least two possible answers and each pair has a common centre.
Then any four tokens in the list's support can be used by a single law, so either at most three
tokens occur or the list is a star. In both cases the joint law is forced. -/
private theorem joint_of_centres (fin : F.Finite) (laws : ∀ r ∈ F, IsProbVec r)
    (two : ∀ r ∈ F, ∀ i, ∃ a, a ≠ i ∧ 0 < r a)
    (centres : ∀ p ∈ F, ∀ q ∈ F, ∃ m ∈ F, LowersOne m p ∧ LowersOne m q) :
    JointIsForced.{u} F := by
  have mid : ∀ p ∈ F, ∀ q ∈ F, HasMiddle F p q := by
    intro p hp q hq
    obtain ⟨_, hm, l, r⟩ := centres p hp q hq
    exact hasMiddle_of_lowersOne_of_prob laws hm hp hq l r
  refine @jointIsForced_of_middle n F fin laws mid ?_
  apply or_iff_not_imp_left.mpr
  intro no
  push Not at no
  obtain ⟨a, b, c, d, ⟨p, hp, pa⟩, ⟨q, hq, qb⟩, ⟨r, hr, rc⟩, ⟨s, hs, sd⟩,
    ab, ac, bc, da, db, dc⟩ := no
  obtain ⟨_, hx, xp, xq⟩ := centres _ hp _ hq
  obtain ⟨_, hy, yr, ys⟩ := centres _ hr _ hs
  obtain ⟨m, hm, mx, my⟩ := centres _ hx _ hy
  have ma := support_of_lower hm laws mx _ (support_of_lower hx laws xp _ pa)
  have mb := support_of_lower hm laws mx _ (support_of_lower hx laws xq _ qb)
  have mc := support_of_lower hm laws my _ (support_of_lower hy laws yr _ rc)
  have md := support_of_lower hm laws my _ (support_of_lower hy laws ys _ sd)
  have four (i j k) : ∃ z, z ≠ i ∧ z ≠ j ∧ z ≠ k ∧ 0 < m z := by
    by_contra! no
    have ha := no a
    have hb := no b
    have hc := no c
    have hd := no d
    grind
  exact fun _ ht => (isStar_of_middle fin laws two mid hm four).two_answers laws ht

/-- Remove the laws with sure answers. Reinserting them preserves joint uniqueness. -/
private theorem joint_of_nonsure (fin : F.Finite)
    (joint : JointIsForced.{u} {p ∈ F | ∀ a, p a ≠ 1}) : JointIsForced.{u} F := by
  intro Ω Ω' _ _ μ μ' _ _ S S' fib fib' cal cal' stab stab' t
  let G := {p ∈ F | ∀ a, p a ≠ 1}
  have sub : G ⊆ F := sep_subset _ _
  have sure {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)}
      (fib : ∀ r, MeasurableFibres (S r)) (cal : IsCalibratedOn F μ S) :
      ∀ᵐ ω ∂μ, ∀ p ∈ F, ∀ a, p a = 1 → S p ω = a := by
    refine (ae_ball_iff fin.countable).mpr fun p hp => ae_all_iff.mpr fun a => ?_
    by_cases one : p a = 1
    · have h : ∀ᵐ ω ∂μ, S p ω = a := (mem_ae_iff_prob_eq_one (fib p a)).mpr
        ((ENNReal.toReal_eq_one_iff _).mp ((cal p hp a).trans one))
      exact h.mono fun _ hw _ => hw
    · exact ae_of_all _ fun _ h => (one h).elim
  let A := ∀ p ∈ F, ∀ a, p a = 1 → t p = a
  have eq {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)}
      (fib : ∀ r, MeasurableFibres (S r)) (cal : IsCalibratedOn F μ S) :
      μ {ω | ∀ p ∈ F, S p ω = t p} = μ {ω | A ∧ ∀ p ∈ G, S p ω = t p} := by
    apply measure_congr
    filter_upwards [sure fib cal] with ω h
    refine ⟨fun all => ⟨fun p hp a ha => (all p hp).symm.trans (h p hp a ha),
      fun p hp => all p (sub hp)⟩, fun ⟨good, all⟩ p hp => ?_⟩
    by_cases np : ∀ a, p a ≠ 1
    · exact all p ⟨hp, np⟩
    · push Not at np
      obtain ⟨a, ha⟩ := np
      exact (h p hp a ha).trans (good p hp a ha).symm
  rw [eq fib cal, eq fib' cal']
  by_cases h : A
  · simp only [h, true_and]
    exact joint fib fib' (cal.mono sub) (cal'.mono sub)
      (fun p hp q hq => stab p (sub hp) q (sub hq))
      (fun p hp q hq => stab' p (sub hp) q (sub hq)) t
  · simp [h]

/-- The law of all answers is forced exactly when the law of every pair is forced, including
when some probabilities vanish. -/
theorem jointIsForcedIffPairs : JointIsForcedIffPairs.{u} := by
  intro n F fin laws
  refine ⟨fun forced p hp q hq => forced.pair fin hp hq, fun pairs => joint_of_nonsure fin ?_⟩
  refine @joint_of_centres n {p ∈ F | ∀ a, p a ≠ 1} (fin.subset (sep_subset _ _))
    (fun p hp => laws p hp.1) (fun p hp => exists_other_of_not_point (laws p hp.1) hp.2) ?_
  rintro p ⟨hp, np⟩ q ⟨hq, nq⟩
  rcases (pairIsForcedIffLowersOne fin laws p hp q hq).mp (pairs p hp q hq) with
    ⟨a, ha⟩ | ⟨a, ha⟩ | ⟨m, hm, l, r⟩
  · exact (np a ha).elim
  · exact (nq a ha).elim
  refine ⟨m, ⟨hm, fun i hi => ?_⟩, l, r⟩
  obtain ⟨a, ne, ha⟩ := exists_other_of_not_point (laws p hp) np i
  have ma := support_of_lower hm laws l _ ha
  have le := (laws m hm).sum_le_one {a, i}
  rw [Finset.sum_pair ne, hi] at le
  linarith

/-- For a finite list of laws, discard the laws with sure answers. Every two of the remaining
laws must come from a common law on the list by lowering at most one token each. This is both
necessary and sufficient to force the joint law of all answers. -/
theorem jointIsForced_iff_lowersOne {n : ℕ} {F : Set (Fin (n + 3) → ℝ)} (fin : F.Finite)
    (laws : ∀ p ∈ F, IsProbVec p) :
    JointIsForced.{u} F ↔ ∀ p ∈ F, ∀ q ∈ F,
      (∃ a, p a = 1) ∨ (∃ a, q a = 1) ∨ ∃ m ∈ F, LowersOne m p ∧ LowersOne m q := by
  rw [jointIsForcedIffPairs fin laws]
  exact forall_congr' fun p => forall_congr' fun hp => forall_congr' fun q =>
    forall_congr' fun hq => pairIsForcedIffLowersOne fin laws p hp q hq

/-- **Pairs decide.** For a finite list of laws on at least three tokens in which every token has
positive probability, the joint law of all answers is forced if and only if the pairing of every
two laws of the list is forced. -/
theorem jointIsForced_iff_forall_pair (fin : F.Finite)
    (laws : ∀ r ∈ F, IsProbVec r ∧ IsFullSupport r) :
    JointIsForced.{u} F ↔ ∀ p ∈ F, ∀ q ∈ F, PairIsForced.{u} F p q :=
  jointIsForcedIffPairs fin (fun r hr => (laws r hr).1)

end WhichStep.Replay
