module

public import WhichStep.Replay.BlameCorollaries
public import WhichStep.Replay.WideIntervalStatement

/-! # The interval for the blame of a step is wide

The ends of the interval are the worst case (`worst`) and the best case (`best`) of the backward
pass, and `value` is the expected outcome of plain reruns. Only the probabilities `α r` of the
tokens that the run took after the change matter. Outcomes are `0` and `1` here.

* `lowerTail_le_of_weights`, `lowerTail_le_of_tilt`: two ways to bound the mean over the worst part
  of a law from above.
* `exists_worst_eq_zero`: let one of `d` nonnegative outcomes be `0` for every complete run, and let
  every `α r` be at most `1 / d`. Then one of them has the worst case `0`.
* `blameIsWide`: so for `α r` at most one half, the interval reaches `0` or `1`.
* `worst_le_value_rpow`, `le_best_of_value_rpow`: let `v` be the success chance and let every `α r`
  be at most `β`. Then the worst case is at most `v ^ (1 / β)` and the best case is at least
  `1 - (1 - v) ^ (1 / β)`.
* `blameIsFar_rpow`, `blameIsFar`: the same for the interval of the blame, for every number `β` in
  `(0, 1]` and for `1 / k`. For `1 / k` the bounds are the chance that all of `k` independent reruns
  succeed and the chance that one of them succeeds.
* `worstBlame_lt_bestBlame_rpow`, `worstBlame_lt_bestBlame`: if the success chances of two changes
  are not far apart, then the lower end of the one interval is below the upper end of the other.
* `exists_blame_lt`: then some sampler gives the first change less blame than the second. So an
  agent ranks two changes for all samplers only if their success chances are far apart.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Bounds (envelope_compact lowerTail rowEnvelope)
open Basic.Probability (IsProbVec IsRowStochastic)
open Basic.Sequence (TokenKernel before)

universe u

/-! ### Upper bounds for the mean over the worst part of a law -/

section Tail

variable {V : Type*} [Fintype V] {q : V → ℝ} {α : ℝ}

/-- **Weights.** Take weights `ψ` between `0` and `1 / α` whose mean under `q` is at least one. If
the mean of `ψ a * (w a - c)` is not positive, then the mean of `w` over the worst part of `q` of
mass `α` is at most `c`. -/
theorem lowerTail_le_of_weights (hq : IsProbVec q) {ψ w : V → ℝ} {c : ℝ} (nonneg : ∀ a, 0 ≤ ψ a)
    (cap : ∀ a, 0 < q a → ψ a ≤ 1 / α) (mass : 1 ≤ ∑ a, q a * ψ a)
    (mean : ∑ a, q a * ψ a * (w a - c) ≤ 0) : lowerTail q α w ≤ c := by
  let N := ∑ a, q a * ψ a
  have pos : 0 < N := one_pos.trans_le mass
  have hr : (fun a => q a * ψ a / N) ∈ rowEnvelope q α := by
    refine ⟨fun a => ⟨div_nonneg (mul_nonneg (hq.nonneg a) (nonneg a)) pos.le, ?_⟩, ?_⟩
    · rcases (hq.nonneg a).eq_or_lt with zero | ha
      · simp [← zero]
      · refine (div_le_self (mul_nonneg ha.le (nonneg a)) mass).trans ?_
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (cap a ha) ha.le
    · rw [← Finset.sum_div, div_self pos.ne']
  have cont : Continuous fun r : V → ℝ => ∑ a, r a * w a := by fun_prop
  refine (csInf_le ((envelope_compact q α).image cont).bddBelow ⟨_, hr, rfl⟩).trans ?_
  have split : ∑ a, q a * ψ a / N * w a = c + (∑ a, q a * ψ a * (w a - c)) / N := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, div_mul_eq_mul_div,
      ← Finset.sum_div]
    change _ = c + (_ - N * c) / N
    field_simp
    ring
  dsimp only
  rw [split]
  exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg mean pos.le)

/-- **Tilted weights.** Let `m` be the mean of `X`, let `θ` and `s` be nonnegative, and take the
weights `1 - θ * (X a - m)`, cut off at `0`. If they are at most `1 / α`, and if `w a - c` times the
weight is at most `s * (X a - m)` wherever the weight is not cut off, then the mean of `w` over the
worst part of mass `α` is at most `c`. -/
theorem lowerTail_le_of_tilt (hq : IsProbVec q) (h0 : 0 < α) {X w : V → ℝ} {m θ s c : ℝ}
    (hm : ∑ a, q a * X a = m) (hθ : 0 ≤ θ) (hs : 0 ≤ s)
    (cap : ∀ a, 0 < q a → 1 - θ * (X a - m) ≤ 1 / α)
    (line : ∀ a, 0 < q a → 0 ≤ 1 - θ * (X a - m) →
      (1 - θ * (X a - m)) * (w a - c) ≤ s * (X a - m)) : lowerTail q α w ≤ c := by
  have centred (t : ℝ) : ∑ a, q a * (t * (X a - m)) = 0 := by
    simp only [mul_left_comm (q _) t, ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib, hm,
      ← Finset.sum_mul, hq.sum_eq_one, one_mul, sub_self]
  refine lowerTail_le_of_weights hq (ψ := fun a => max 0 (1 - θ * (X a - m)))
    (fun a => le_max_left _ _) (fun a ha => max_le (by positivity) (cap a ha)) ?_ ?_
  · calc (1 : ℝ) = ∑ a, q a * (1 - θ * (X a - m)) := by
          simp only [mul_sub (q _) 1, Finset.sum_sub_distrib, centred, mul_one, hq.sum_eq_one,
            sub_zero]
      _ ≤ _ := Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (le_max_right _ _) (hq.nonneg a)
  · refine (Finset.sum_le_sum fun a _ => ?_).trans_eq (centred s)
    rw [mul_assoc]
    rcases (hq.nonneg a).eq_or_lt with zero | ha
    · simp [← zero]
    refine mul_le_mul_of_nonneg_left ?_ ha.le
    rcases le_or_gt 0 (1 - θ * (X a - m)) with weight | cut
    · rw [max_eq_right weight]
      exact line a ha weight
    · rw [max_eq_left cut.le, zero_mul]
      exact mul_nonneg hs (pos_of_mul_pos_right (by linarith) hθ).le

/-- If the tokens of value at most `c` have total probability at least `α`, then the mean over the
worst part of mass `α` is at most `c`. -/
private theorem lowerTail_le_of_heavy (hq : IsProbVec q) (h0 : 0 < α) {w : V → ℝ} {c : ℝ}
    (heavy : α ≤ ∑ a, {a | w a ≤ c}.indicator q a) : lowerTail q α w ≤ c := by
  refine lowerTail_le_of_weights hq (ψ := {a | w a ≤ c}.indicator fun _ => 1 / α)
    (indicator_nonneg fun a _ => by positivity)
    (fun a _ => indicator_apply_le' (fun _ => le_rfl) fun _ => by positivity) ?_ ?_
  · have split (a : V) : q a * {a | w a ≤ c}.indicator (fun _ => 1 / α) a =
        {a | w a ≤ c}.indicator q a / α := by
      by_cases ha : w a ≤ c <;> simp [ha, div_eq_mul_inv]
    simp only [split, ← Finset.sum_div]
    exact (one_le_div h0).mpr heavy
  · refine Finset.sum_nonpos fun a _ => ?_
    by_cases ha : w a ≤ c
    · rw [indicator_of_mem ha]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hq.nonneg a) (by positivity))
        (sub_nonpos.mpr ha)
    · simp [ha]

/-- For `X ≥ 0` and `1 ≤ p ≤ 1 / α`, the mean of `X ^ p` over the worst part of mass `α` is at most
the mean of `X`, raised to the power `p`. -/
theorem lowerTail_le_mean_rpow (hq : IsProbVec q) (h0 : 0 < α) {p : ℝ} (hp : 1 ≤ p)
    (small : p ≤ 1 / α) {X w : V → ℝ} (hX : ∀ a, 0 ≤ X a) (hw : ∀ a, w a ≤ X a ^ p) :
    lowerTail q α w ≤ (∑ a, q a * X a) ^ p := by
  set m := ∑ a, q a * X a with hm
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun a _ => mul_nonneg (hq.nonneg a) (hX a)
  have hp0 : 0 < p := one_pos.trans_le hp
  rcases hm0.eq_or_lt with zero | pos
  · refine lowerTail_le_of_tilt hq h0 hm.symm le_rfl le_rfl (fun a _ => ?_) fun a ha _ => ?_
    · simpa using hp.trans small
    · have none := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        mul_nonneg (hq.nonneg a) (hX a)).mp (hm.symm.trans zero.symm) a (Finset.mem_univ a)
      have none : X a = 0 := (mul_eq_zero.mp none).resolve_left ha.ne'
      simpa [none, ← zero] using hw a
  · have hθ : 0 ≤ (p - 1) / m := div_nonneg (sub_nonneg.mpr hp) pos.le
    refine lowerTail_le_of_tilt hq h0 (s := p * m ^ p / m) hm.symm hθ (by positivity)
      (fun a _ => ?_) fun a _ weight => ?_
    · have : (p - 1) / m * m = p - 1 := div_mul_cancel₀ _ pos.ne'
      linarith [mul_nonneg hθ (hX a)]
    · refine (mul_le_mul_of_nonneg_left (sub_le_sub_right (hw a) _) weight).trans ?_
      -- Bernoulli's inequality for the ratio of `m` and `X a`
      have means : X a ^ p * (p * m - (p - 1) * X a) ≤ m ^ p * X a := by
        rcases (hX a).eq_or_lt with none | some
        · simp [← none, Real.zero_rpow hp0.ne']
        · have bernoulli := one_add_mul_self_le_rpow_one_add (s := m / X a - 1)
            (by linarith [div_pos pos some]) hp
          rw [add_sub_cancel, Real.div_rpow pos.le some.le,
            le_div_iff₀ (Real.rpow_pos_of_pos some p)] at bernoulli
          refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right bernoulli some.le)
          field_simp
          ring
      have weight_eq : 1 - (p - 1) / m * (X a - m) = (p * m - (p - 1) * X a) / m := by
        field_simp
        ring
      rw [weight_eq, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right pos]
      linear_combination means

end Tail

/-! ### The backward pass -/

section Pass

variable {V : Type u} [Fintype V] {K : TokenKernel V} {α : ℕ → ℝ}

/-- **One of the worst cases is trivial.** Take finitely many nonnegative outcomes such that every
complete run has the value `0` for one of them. If there are `d` outcomes and every later step may
draw from a part of its law of mass at most `1 / d`, then one of the outcomes has the worst case
`0`. -/
theorem exists_worst_eq_zero (hK : IsRowStochastic K) (h0 : ∀ r, 0 < α r) (h1 : ∀ r, α r ≤ 1)
    {ι : Type*} [Fintype ι] {g : ι → List V → ℝ} (nonneg : ∀ i h, 0 ≤ g i h)
    (one_zero : ∀ h, ∃ i, g i h = 0) (n : ℕ) (h : List V)
    (small : ∀ r, h.length ≤ r → r < h.length + n → α r ≤ 1 / Fintype.card ι) :
    ∃ i, worst K α (g i) n h = 0 := by
  induction n generalizing h with
  | zero => exact one_zero h
  | succ n ih =>
    have next (b : V) : ∃ i, worst K α (g i) n (h ++ [b]) = 0 := by
      refine ih (h ++ [b]) fun r low high => small r ?_ ?_ <;>
        simp only [List.length_append, List.length_singleton] at low high <;> omega
    let part (i : ι) : Set V := {b | worst K α (g i) n (h ++ [b]) ≤ 0}
    have : Nonempty ι := ⟨(one_zero h).choose⟩
    -- the parts cover all tokens, so one of them has probability at least `1 / d`
    have cover : ∑ _i : ι, (1 / Fintype.card ι : ℝ) ≤ ∑ i, ∑ b, (part i).indicator (K h) b := by
      rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one_div_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ← hK.sum_eq_one h]
      refine Finset.sum_le_sum fun b _ => ?_
      obtain ⟨i, zero⟩ := next b
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => (part i).indicator (K h) b)
        (fun i _ => indicator_nonneg (fun b _ => hK.nonneg h b) b) (Finset.mem_univ i))
      rw [indicator_of_mem (show b ∈ part i from zero.le)]
    obtain ⟨i, -, heavy⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty cover
    exact ⟨i, le_antisymm (lowerTail_le_of_heavy (hK h) (h0 _)
      ((small _ le_rfl (by omega)).trans heavy)) (le_worst hK h0 h1 (nonneg i) (n + 1) h)⟩

variable {g : List V → ℝ}

/-- **The worst case is far below.** Let the outcome be `0` or `1`, and let every later step draw
from a part of its law of mass at most `β`. If the success chance is `v`, then the worst case is at
most `v ^ (1 / β)`. For `β = 1 / k` this is the chance that `k` independent reruns all succeed. -/
theorem worst_le_value_rpow (hK : IsRowStochastic K) (h0 : ∀ r, 0 < α r) (h1 : ∀ r, α r ≤ 1)
    (hg : ∀ h, g h = 0 ∨ g h = 1) {β : ℝ} (hβ : β ∈ Ioc (0 : ℝ) 1) (n : ℕ) (h : List V)
    (small : ∀ r, h.length ≤ r → r < h.length + n → α r ≤ β) :
    worst K α g n h ≤ value K g n h ^ (1 / β) := by
  have nonneg (n : ℕ) (h : List V) : 0 ≤ value K g n h :=
    (le_worst hK h0 h1 (fun h => by rcases hg h with e | e <;> simp [e]) n h).trans
      (worst_le_value hK h0 h1 g n h)
  induction n generalizing h with
  | zero =>
    rw [worst, value_at_end]
    rcases hg h with e | e <;> simp [e, hβ.1.ne']
  | succ n ih =>
    rw [worst, value_one_step]
    refine lowerTail_le_mean_rpow (hK h) (h0 _) ((one_le_div hβ.1).mpr hβ.2)
      (one_div_le_one_div_of_le (h0 _) (small _ le_rfl (by omega)))
      (fun b => nonneg n (h ++ [b])) fun b => ih (h ++ [b]) fun r low high => small r ?_ ?_ <;>
        simp only [List.length_append, List.length_singleton] at low high <;> omega

/-- **The best case is far above.** Let the outcome be `0` or `1`, and let every later step draw
from a part of its law of mass at most `β`. If the success chance is `v`, then the best case is at
least `1 - (1 - v) ^ (1 / β)`. For `β = 1 / k` this is the chance that one of `k` independent reruns
succeeds. -/
theorem le_best_of_value_rpow (hK : IsRowStochastic K) (h0 : ∀ r, 0 < α r) (h1 : ∀ r, α r ≤ 1)
    (hg : ∀ h, g h = 0 ∨ g h = 1) {β : ℝ} (hβ : β ∈ Ioc (0 : ℝ) 1) (n : ℕ) (h : List V)
    (small : ∀ r, h.length ≤ r → r < h.length + n → α r ≤ β) :
    1 - (1 - value K g n h) ^ (1 / β) ≤ best K α g n h := by
  have low := worst_le_value_rpow hK h0 h1 (g := fun h => 1 - g h)
    (fun h => by rcases hg h with e | e <;> simp [e]) hβ n h small
  rw [value_const_sub hK] at low
  rw [best_eq_sub_worst hK h0 h1 g 1]
  linarith

end Pass

/-! ### One run -/

/-- The number `1 / k` lies in `(0, 1]`. -/
theorem one_div_mem {k : ℕ} (hk : 0 < k) : (1 / k : ℝ) ∈ Ioc (0 : ℝ) 1 :=
  ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk) k.cast_nonneg⟩

section Run

variable {V : Type u} [Fintype V] {K : TokenKernel V} {T : ℕ} {s : Fin T → V}

omit [Fintype V] in
/-- A bound for the probabilities that the run gave to its tokens after step `t` bounds `taken` at
all steps that are drawn after the change. -/
theorem taken_le_of_later {t : Fin T} (a : V) {β : ℝ}
    (small : ∀ r, t < r → K (before [] s r) (s r) ≤ β) (r : ℕ)
    (low : (before [] s t ++ [a]).length ≤ r)
    (high : r < (before [] s t ++ [a]).length + (T - (t + 1))) : taken K s r ≤ β := by
  have := t.isLt
  simp only [List.length_append, List.length_singleton, length_before_nil] at low high
  rw [taken, dite_eq_left (by omega : r < T)]
  exact small _ (Fin.lt_def.mpr (by simpa using low))

variable {g : List V → ℝ}

/-- **The other end is far, for every bound.** If every token that the run took after step `t` had
probability at most `β`, and reruns after the change succeed with probability `v`, then the lower
end of the interval for the blame is at most `v ^ (1 / β)` and the upper end is at least
`1 - (1 - v) ^ (1 / β)`. -/
theorem blameIsFar_rpow (hK : IsRowStochastic K) (hg : ∀ h, g h = 0 ∨ g h = 1)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (t : Fin T) (a : V) {β : ℝ} (hβ : β ∈ Ioc (0 : ℝ) 1)
    (small : ∀ r, t < r → K (before [] s r) (s r) ≤ β) :
    worstBlame K g s t a ≤ rerunBlame K g s t a ^ (1 / β) ∧
      1 - (1 - rerunBlame K g s t a) ^ (1 / β) ≤ bestBlame K g s t a :=
  ⟨worst_le_value_rpow hK (taken_pos pos) (taken_le_one hK s) hg hβ _ _
      (taken_le_of_later a small),
    le_best_of_value_rpow hK (taken_pos pos) (taken_le_one hK s) hg hβ _ _
      (taken_le_of_later a small)⟩

/-- **Some sampler ranks the other way.** Take two different changes in one run. If the lower end of
the first interval is below the upper end of the second, then some sampler gives the first change
less blame than the second. This holds for every outcome. -/
theorem exists_blame_lt [DecidableEq V] (hK : IsRowStochastic K) (g : List V → ℝ)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) {t t' : Fin T} {a a' : V} (ha : a ≠ s t)
    (ha' : a' ≠ s t') (ne : (t, a) ≠ (t', a'))
    (overlap : worstBlame K g s t a < bestBlame K g s t' a') :
    ∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
      IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧ blame μ f g s t a < blame μ f g s t' a' := by
  by_contra none
  push Not at none
  exact overlap.not_ge ((blameRanking hK g s pos t t' a a' ha ha' ne).mp
    fun {U} _ {μ} prob {f} hf => none U _ μ f prob hf)

/-- **Ranking needs a large gap, for every bound.** Take two changes in one run. Reruns after the
first succeed with probability `v`, and every token that the run took after it had probability at
most `β`. For the second change let `v'` and `β'` be these numbers. If
`v ^ (1 / β) + (1 - v') ^ (1 / β') < 1`, then the lower end of the first interval is below the upper
end of the second. So, by `exists_blame_lt`, no agent with these numbers ranks the first change
above the second for every sampler. -/
theorem worstBlame_lt_bestBlame_rpow (hK : IsRowStochastic K) (hg : ∀ h, g h = 0 ∨ g h = 1)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) {t t' : Fin T} {a a' : V} {β β' : ℝ}
    (hβ : β ∈ Ioc (0 : ℝ) 1) (hβ' : β' ∈ Ioc (0 : ℝ) 1)
    (small : ∀ r, t < r → K (before [] s r) (s r) ≤ β)
    (small' : ∀ r, t' < r → K (before [] s r) (s r) ≤ β')
    (close : rerunBlame K g s t a ^ (1 / β) + (1 - rerunBlame K g s t' a') ^ (1 / β') < 1) :
    worstBlame K g s t a < bestBlame K g s t' a' :=
  (blameIsFar_rpow hK hg pos t a hβ small).1.trans_lt
    ((lt_sub_iff_add_lt.mpr close).trans_le (blameIsFar_rpow hK hg pos t' a' hβ' small').2)

/-- **Ranking needs a large gap.** Take two changes in one run. Reruns after the first succeed with
probability `v`, and every token that the run took after it had probability at most `1 / k`. For the
second change let `v'` and `k'` be these numbers. If `v ^ k + (1 - v') ^ k' < 1`, then the lower end
of the first interval is below the upper end of the second. So, by `exists_blame_lt`, no agent with
these numbers ranks the first change above the second for every sampler. -/
theorem worstBlame_lt_bestBlame (hK : IsRowStochastic K) (hg : ∀ h, g h = 0 ∨ g h = 1)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) {t t' : Fin T} {a a' : V} {k k' : ℕ} (hk : 0 < k)
    (hk' : 0 < k') (small : ∀ r, t < r → K (before [] s r) (s r) ≤ 1 / k)
    (small' : ∀ r, t' < r → K (before [] s r) (s r) ≤ 1 / k')
    (close : rerunBlame K g s t a ^ k + (1 - rerunBlame K g s t' a') ^ k' < 1) :
    worstBlame K g s t a < bestBlame K g s t' a' :=
  worstBlame_lt_bestBlame_rpow hK hg pos (one_div_mem hk) (one_div_mem hk') small small'
    (by simpa [Real.rpow_natCast] using close)

end Run

/-- **One end is trivial.** If every token that the run took after step `t` had probability at most
one half, then the lower end of the interval for the blame is `0` or the upper end is `1`. -/
theorem blameIsWide : BlameIsWide.{u} := by
  intro V _ K hK g hg T s pos t a small
  obtain ⟨i, zero⟩ := exists_worst_eq_zero hK (taken_pos pos) (taken_le_one hK s)
    (g := fun i : Bool => if i then g else fun h => 1 - g h)
    (fun i h => by cases i <;> rcases hg h with e | e <;> simp [e])
    (fun h => by rcases hg h with e | e <;> simp [e]) _ _
    (taken_le_of_later a (by simpa using small))
  cases i
  · right
    rw [bestBlame, best_eq_sub_worst hK (taken_pos pos) (taken_le_one hK s) g 1]
    simpa using zero
  · exact .inl (by simpa [worstBlame] using zero)

/-- **The other end is far.** If every token that the run took after step `t` had probability at
most `1 / k`, and reruns after the change succeed with probability `v`, then the lower end of the
interval for the blame is at most `v ^ k` and the upper end is at least `1 - (1 - v) ^ k`. -/
theorem blameIsFar : BlameIsFar.{u} := fun hK _ hg _ _ pos t a _ hk small => by
  simpa [Real.rpow_natCast] using blameIsFar_rpow hK hg pos t a (one_div_mem hk) small

end WhichStep.Replay
