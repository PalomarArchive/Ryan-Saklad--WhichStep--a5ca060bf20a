module

public import Mathlib.Analysis.Convex.Birkhoff
public import WhichStep.Replay.EquallyLikelyStatement
public import WhichStep.Replay.TwoWorldsRanking
public import WhichStep.Replay.TwoWorldsShort

/-! # Equally likely tokens: the recursion is exact for every number of steps

Two runs continue two different histories of equal length on one noise per step. Suppose that at
each later step all histories have the same number of possible tokens, and that these are equally
likely. Then the two ends of the recursion and all values between them occur, for every question
about the two complete runs and for every number of steps (`equallyLikelyRangeAttained`).

*Why.* The joint laws of two uniform laws on `N` tokens are the doubly stochastic matrices, up to
the factor `N`. By Birkhoff's theorem some permutation is optimal (`exists_perm_le_coupling`). When
the next tokens are paired by permutations, every history of one run has exactly one partner in the
other run. So no answer has to serve two partners, which is what makes the recursion too optimistic
for other kernels.

* `partners`: the two histories that are paired after the second run has drawn given tokens.
* `pairedAnswer`: the sampler. It reads one uniform number per step. A history of the first run
  reads its token by the inverse CDF. A history of the second run reads the token of its partner and
  applies the permutation.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Probability (IsCoupling IsProbVec IsRowStochastic isCoupling_mul)
open Basic.Sampling (sharedNoiseTable uniformRank)
open Basic.Sequence (TokenKernel)

universe u

/-! ### Joint laws of equally likely tokens -/

section Permutations

variable {V : Type*} [Fintype V] [DecidableEq V] {p q : V → ℝ} {N : ℕ}

omit [DecidableEq V] in
/-- A law whose tokens are equally likely, with the probability `1 / N`, has `N` possible tokens. -/
private theorem card_filter_eq (hp : IsProbVec p) (up : ∀ a, p a = 0 ∨ p a = 1 / N) :
    ((Finset.univ.filter fun a => p a ≠ 0).card : ℝ) = N ∧ (N : ℝ) ≠ 0 := by
  have hN : (N : ℝ) ≠ 0 := by
    intro zero
    have all : ∀ a, p a = 0 := fun a => (up a).elim id fun h => by rw [h, zero, div_zero]
    have := hp.sum_eq_one
    simp [all] at this
  refine ⟨?_, hN⟩
  have total : ∑ a, p a = ∑ a ∈ Finset.univ.filter fun a => p a ≠ 0, (1 / N : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : p a = 0
    · simp [h]
    · simp only [ne_eq, h, not_false_eq_true, ite_true]
      exact (up a).resolve_left h
  rw [hp.sum_eq_one, Finset.sum_const, nsmul_eq_mul] at total
  field_simp at total
  linarith

/-- **Birkhoff.** Take two laws whose tokens are equally likely, with the same number `N` of
possible tokens. For every cost some permutation of the tokens that carries the first law to the
second is at least as cheap as every joint law. -/
theorem exists_perm_le_coupling (hp : IsProbVec p) (hq : IsProbVec q)
    (up : ∀ a, p a = 0 ∨ p a = 1 / N) (uq : ∀ a, q a = 0 ∨ q a = 1 / N) (w : V → V → ℝ) :
    ∃ σ : Equiv.Perm V, (∀ a, q (σ a) = p a) ∧
      ∀ J, IsCoupling p q J → ∑ a, p a * w a (σ a) ≤ ∑ a, ∑ b, J a b * w a b := by
  obtain ⟨cardp, hN⟩ := card_filter_eq hp up
  obtain ⟨cardq, -⟩ := card_filter_eq hq uq
  have Npos : (0 : ℝ) < N := lt_of_le_of_ne (Nat.cast_nonneg N) hN.symm
  set d : ℝ := Fintype.card V - N with hd
  have zeros {r : V → ℝ} (card : ((Finset.univ.filter fun a => r a ≠ 0).card : ℝ) = N) :
      ((Finset.univ.filter fun a => r a = 0).card : ℝ) = d := by
    have split := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (p := fun a => r a = 0)
    rw [Finset.card_univ] at split
    have cast : ((Finset.univ.filter fun a => r a = 0).card : ℝ) +
        ((Finset.univ.filter fun a => r a ≠ 0).card : ℝ) = Fintype.card V := by
      exact_mod_cast split
    rw [card] at cast
    rw [hd]
    linarith
  -- every joint law is a mean over permutations that carry `p` to `q`
  have mean (J : V → V → ℝ) (hJ : IsCoupling p q J) : ∃ weight : Equiv.Perm V → ℝ,
      (∀ τ, 0 ≤ weight τ) ∧ ∑ τ, weight τ = 1 ∧ (∀ τ, weight τ ≠ 0 → ∀ a, q (τ a) = p a) ∧
        ∑ a, ∑ b, J a b * w a b = ∑ τ, weight τ * ∑ a, p a * w a (τ a) := by
    let M : Matrix V V ℝ := fun a b => N * J a b + if p a = 0 ∧ q b = 0 then 1 / d else 0
    have entry (a b : V) : M a b = N * J a b + if p a = 0 ∧ q b = 0 then 1 / d else 0 := rfl
    have nonneg (a : V) (zero : p a = 0) : 0 < d := by
      rw [← zeros cardp]
      exact_mod_cast Finset.card_pos.mpr ⟨a, by simp [zero]⟩
    have nonneg' (b : V) (zero : q b = 0) : 0 < d := by
      rw [← zeros cardq]
      exact_mod_cast Finset.card_pos.mpr ⟨b, by simp [zero]⟩
    have row (a : V) : ∑ b, M a b = 1 := by
      simp only [entry, Finset.sum_add_distrib, ← Finset.mul_sum, hJ.row]
      rcases up a with zero | one
      · have dpos := nonneg a zero
        rw [← Finset.sum_filter]
        simp only [zero, true_and, mul_zero, zero_add, Finset.sum_const, nsmul_eq_mul, zeros cardq]
        field_simp
      · have ne : p a ≠ 0 := by rw [one]; positivity
        simp only [ne, false_and, ite_false, Finset.sum_const_zero, add_zero]
        rw [one]
        field_simp
    have col (b : V) : ∑ a, M a b = 1 := by
      simp only [entry, Finset.sum_add_distrib, ← Finset.mul_sum, hJ.col]
      rcases uq b with zero | one
      · have dpos := nonneg' b zero
        rw [← Finset.sum_filter]
        simp only [zero, and_true, mul_zero, zero_add, Finset.sum_const, nsmul_eq_mul, zeros cardp]
        field_simp
      · have ne : q b ≠ 0 := by rw [one]; positivity
        simp only [ne, and_false, ite_false, Finset.sum_const_zero, add_zero]
        rw [one]
        field_simp
    have doubly : M ∈ doublyStochastic ℝ V := by
      rw [mem_doublyStochastic_iff_sum]
      refine ⟨fun a b => ?_, row, col⟩
      rw [entry]
      refine add_nonneg (mul_nonneg Npos.le (hJ.nonneg a b)) ?_
      split_ifs with h
      · exact (one_div_pos.mpr (nonneg a h.1)).le
      · exact le_rfl
    obtain ⟨weight, weight_nonneg, total, sum⟩ := exists_eq_sum_perm_of_mem_doublyStochastic doubly
    have value (a b : V) : M a b = ∑ τ, weight τ * if τ a = b then 1 else 0 := by
      rw [← sum, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun τ _ => ?_
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]
    have positive (τ : Equiv.Perm V) (ne : weight τ ≠ 0) (a : V) : M a (τ a) ≠ 0 := by
      have pos : 0 < weight τ := lt_of_le_of_ne (weight_nonneg τ) ne.symm
      rw [value]
      refine ne_of_gt (lt_of_lt_of_le pos ?_)
      have := Finset.single_le_sum (f := fun ρ => weight ρ * if ρ a = τ a then (1 : ℝ) else 0)
        (fun ρ _ => mul_nonneg (weight_nonneg ρ) (by split_ifs <;> norm_num)) (Finset.mem_univ τ)
      simpa using this
    refine ⟨weight, weight_nonneg, total, fun τ ne a => ?_, ?_⟩
    · have here := positive τ ne a
      rw [entry] at here
      rcases up a with zero | one
      · have none : J a (τ a) = 0 := le_antisymm ((hJ.le_left a _).trans_eq zero) (hJ.nonneg _ _)
        rw [none, mul_zero, zero_add] at here
        have both : p a = 0 ∧ q (τ a) = 0 := by
          by_contra h
          exact here (ite_eq_right h)
        rw [both.1, both.2]
      · have pa : p a ≠ 0 := by rw [one]; positivity
        simp only [pa, false_and, ite_false, add_zero] at here
        have some : J a (τ a) ≠ 0 := fun h => here (by rw [h, mul_zero])
        have qa : q (τ a) ≠ 0 := fun h => some
          (le_antisymm ((hJ.le_right a _).trans_eq h) (hJ.nonneg _ _))
        rw [(uq _).resolve_left qa, one]
    · have scale (a b : V) : J a b = p a * M a b := by
        rw [entry]
        rcases up a with zero | one
        · rw [zero, zero_mul]
          exact le_antisymm ((hJ.le_left a b).trans_eq zero) (hJ.nonneg a b)
        · have pa : p a ≠ 0 := by rw [one]; positivity
          simp only [pa, false_and, ite_false, add_zero]
          rw [one]
          field_simp
      calc ∑ a, ∑ b, J a b * w a b
          = ∑ a, ∑ b, ∑ τ, weight τ * (p a * ((if τ a = b then 1 else 0) * w a b)) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [scale, value, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun τ _ => by ring
        _ = ∑ a, ∑ τ, weight τ * (p a * w a (τ a)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [← Finset.mul_sum, ← Finset.mul_sum]
            simp
        _ = ∑ τ, weight τ * ∑ a, p a * w a (τ a) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun τ _ => by rw [Finset.mul_sum]
  let carries : Finset (Equiv.Perm V) := Finset.univ.filter fun τ => ∀ a, q (τ a) = p a
  have some : carries.Nonempty := by
    obtain ⟨weight, -, total, carry, -⟩ := mean _ (isCoupling_mul hp hq)
    by_contra none
    rw [Finset.not_nonempty_iff_eq_empty] at none
    have all (τ : Equiv.Perm V) : weight τ = 0 := by
      by_contra ne
      have : τ ∈ carries := by simpa [carries] using carry τ ne
      rw [none] at this
      exact absurd this (Finset.notMem_empty τ)
    simp [all] at total
  obtain ⟨σ, hσ, least⟩ := carries.exists_min_image (fun τ => ∑ a, p a * w a (τ a)) some
  refine ⟨σ, by simpa [carries] using hσ, fun J hJ => ?_⟩
  obtain ⟨weight, weight_nonneg, total, carry, eq⟩ := mean J hJ
  rw [eq, ← one_mul (∑ a, p a * w a (σ a)), ← total, Finset.sum_mul]
  refine Finset.sum_le_sum fun τ _ => ?_
  by_cases ne : weight τ = 0
  · simp [ne]
  · exact mul_le_mul_of_nonneg_left (least τ (by simpa [carries] using carry τ ne))
      (weight_nonneg τ)

end Permutations

/-! ### Every history has one partner -/

section Partners

variable {V : Type*} (σ : List V → List V → Equiv.Perm V) (h h' : List V)

/-- The two histories that are paired when the runs start from `h` and `h'` and the second run has
drawn the tokens `l`. After the paired histories `g` and `g'` the token `σ g g' a` of the second run
belongs to the token `a` of the first. -/
def partners (l : List V) : List V × List V :=
  l.foldl (fun s b => (s.1 ++ [(σ s.1 s.2).symm b], s.2 ++ [b])) (h, h')

/-- One more token of the second run adds its partner to the first run. -/
theorem partners_append (l : List V) (b : V) : partners σ h h' (l ++ [b]) =
    ((partners σ h h' l).1 ++ [(σ (partners σ h h' l).1 (partners σ h h' l).2).symm b],
      (partners σ h h' l).2 ++ [b]) := by
  simp only [partners, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The second history is the start of the second run followed by its tokens. -/
theorem partners_snd (l : List V) : (partners σ h h' l).2 = h' ++ l := by
  induction l using List.reverseRecOn with
  | nil => simp [partners]
  | append_singleton l b ih => rw [partners_append, ih, List.append_assoc]

/-- The first history starts with the start of the first run. -/
theorem prefix_partners_fst (l : List V) : h <+: (partners σ h h' l).1 := by
  induction l using List.reverseRecOn with
  | nil => simp [partners]
  | append_singleton l b ih =>
    rw [partners_append]
    exact ih.trans (List.prefix_append _ _)

/-- Paired histories have received equally many tokens. -/
theorem length_partners_fst (l : List V) :
    (partners σ h h' l).1.length = h.length + l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [partners]
  | append_singleton l b ih =>
    rw [partners_append]
    simp only [List.length_append, List.length_singleton, ih]
    omega

/-- The sampler that pairs the two runs. A history of the second run reads the token that `e` gives
to its partner and applies the permutation of this pair. Every other history reads `e`. -/
noncomputable def pairedAnswer [DecidableEq V] {U : Type*} (e : List V → U → V) (g : List V)
    (u : U) : V :=
  if h' <+: g then
    σ (partners σ h h' (g.drop h'.length)).1 (partners σ h h' (g.drop h'.length)).2
      (e (partners σ h h' (g.drop h'.length)).1 u)
  else e g u

end Partners

/-! ### The ends of the recursion are attained -/

section Attained

variable {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}

/-- When the next tokens after `g` and after `g'` are equally likely and equally many, some
permutation of the tokens attains the lower end of the recursion. -/
private theorem exists_perm_pairLow (hK : IsRowStochastic K) (c : List V → List V → ℝ) (k : ℕ)
    {g g' : List V} {N : ℕ} (eg : ∀ a, K g a = 0 ∨ K g a = 1 / N)
    (eg' : ∀ a, K g' a = 0 ∨ K g' a = 1 / N) :
    ∃ σ : Equiv.Perm V, (∀ a, K g' (σ a) = K g a) ∧
      pairLow (fun g => {K g}) (fun g => {K g}) c (k + 1) g g' =
        ∑ a, K g a * pairLow (fun g => {K g}) (fun g => {K g}) c k (g ++ [a]) (g' ++ [σ a]) := by
  obtain ⟨σ, hσ, least⟩ := exists_perm_le_coupling (hK g) (hK g') eg eg'
    fun a b => pairLow (fun g => {K g}) (fun g => {K g}) c k (g ++ [a]) (g' ++ [b])
  refine ⟨σ, hσ, le_antisymm ?_ ?_⟩
  · have coupled : IsCoupling (K g) (K g') fun a b => if b = σ a then K g a else 0 := by
      refine ⟨fun a b => ?_, fun a => by simp, fun b => ?_⟩
      · split_ifs
        · exact (hK g).nonneg a
        · exact le_rfl
      · rw [Finset.sum_eq_single (σ.symm b)]
        · rw [Equiv.apply_symm_apply, ite_eq_left rfl, ← hσ, Equiv.apply_symm_apply]
        · exact fun a _ ne => ite_eq_right fun eq => ne (by rw [eq, Equiv.symm_apply_apply])
        · exact fun out => absurd (Finset.mem_univ _) out
    refine (pairLow_succ_le (Q := fun g => {K g}) (Q' := fun g => {K g})
      (fun p hp => by rw [mem_singleton_iff.mp hp]; exact hK g) (mem_singleton _)
      (mem_singleton _) coupled c k).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun a _ => ?_
    simp
  · obtain ⟨J, hJ, eq⟩ := exists_coupling_pairLow_kernel hK c k g g'
    rw [eq]
    exact least J hJ

/-- **The lower end occurs.** Take two different histories of equal length. Suppose that at each of
the `m` later steps all histories have the same number of possible tokens, all equally likely. Then
some sampler that reads one uniform number per step attains the lower end of the recursion. -/
theorem exists_sampler_eq_pairLow (hK : IsRowStochastic K) (c : List V → List V → ℝ) {m : ℕ}
    {h h' : List V} (len : h.length = h'.length) (ne : h ≠ h') {N : ℕ → ℕ}
    (equal : ∀ g : List V, h.length ≤ g.length → g.length < h.length + m →
      ∀ a, K g a = 0 ∨ K g a = 1 / N g.length) :
    ∃ f : List V → ℝ → V, IsSampler K (h.length + m) uniformRank f ∧
      pairMean uniformRank f c m h h' =
        pairLow (fun g => {K g}) (fun g => {K g}) c m h h' := by
  -- a best permutation for every pair of histories, with `k + 1` tokens left
  have best (g g' : List V) : ∃ σ : Equiv.Perm V, ∀ k, g.length + (k + 1) = h.length + m →
      h.length ≤ g.length → g'.length = g.length → (∀ a, K g' (σ a) = K g a) ∧
        pairLow (fun g => {K g}) (fun g => {K g}) c (k + 1) g g' =
          ∑ a, K g a * pairLow (fun g => {K g}) (fun g => {K g}) c k (g ++ [a]) (g' ++ [σ a]) := by
    by_cases range : g.length < h.length + m ∧ h.length ≤ g.length ∧ g'.length = g.length
    · obtain ⟨short, start, same⟩ := range
      obtain ⟨σ, hσ⟩ := exists_perm_pairLow hK c (h.length + m - g.length - 1)
        (equal g start short) (by
          have := equal g' (by omega) (by omega)
          rwa [same] at this)
      refine ⟨σ, fun k hk _ _ => ?_⟩
      have : h.length + m - g.length - 1 = k := by omega
      rwa [this] at hσ
    · exact ⟨1, fun k hk start same => (range ⟨by omega, start, same⟩).elim⟩
  choose σ hσ using best
  choose e fibres law _ using fun g => exists_ranked_answer (hK g) 0
  have apart (g : List V) (start : h <+: g) : ¬ h' <+: g := fun start' =>
    ne ((List.prefix_of_prefix_length_le start start' len.le).eq_of_length len)
  have second (l : List V) (u : ℝ) : pairedAnswer σ h h' e (partners σ h h' l).2 u =
      σ (partners σ h h' l).1 (partners σ h h' l).2 (e (partners σ h h' l).1 u) := by
    have drop : (partners σ h h' l).2.drop h'.length = l := by
      rw [partners_snd, List.drop_left]
    have start : h' <+: (partners σ h h' l).2 := by
      rw [partners_snd]
      exact List.prefix_append _ _
    rw [pairedAnswer, ite_eq_left start, drop]
  have first (l : List V) (u : ℝ) : pairedAnswer σ h h' e (partners σ h h' l).1 u =
      e (partners σ h h' l).1 u := ite_eq_right (apart _ (prefix_partners_fst σ h h' l))
  have sampler : IsSampler K (h.length + m) uniformRank (pairedAnswer σ h h' e) := by
    refine ⟨fun g b => ?_, fun g short b => ?_⟩ <;> by_cases start : h' <+: g
    · obtain ⟨l, rfl⟩ := start
      rw [← partners_snd σ h h' l]
      simp only [second, ← Equiv.eq_symm_apply]
      exact fibres _ _
    · simp only [pairedAnswer, start, ite_false]
      exact fibres g b
    · obtain ⟨l, rfl⟩ := start
      have lengths := length_partners_fst σ h h' l
      have same : (partners σ h h' l).2.length = (partners σ h h' l).1.length := by
        rw [partners_snd, lengths, List.length_append, len]
      rw [List.length_append] at short
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (show l.length < m by omega)
      have carries := (hσ (partners σ h h' l).1 (partners σ h h' l).2 k (by omega) (by omega)
        same).1
      rw [← partners_snd σ h h' l]
      simp only [second, ← Equiv.eq_symm_apply]
      rw [law, ← carries, Equiv.apply_symm_apply]
    · simp only [pairedAnswer, start, ite_false]
      exact law g b
  have mean : ∀ k l, l.length + k = m →
      pairMean uniformRank (pairedAnswer σ h h' e) c k (partners σ h h' l).1
          (partners σ h h' l).2 =
        pairLow (fun g => {K g}) (fun g => {K g}) c k (partners σ h h' l).1
          (partners σ h h' l).2 := by
    intro k
    induction k with
    | zero =>
      intro l _
      simp [pairMean, pairLow]
    | succ k ih =>
      intro l hl
      have lengths := length_partners_fst σ h h' l
      have same : (partners σ h h' l).2.length = (partners σ h h' l).1.length := by
        rw [partners_snd, lengths, List.length_append, len]
      have table (a b : V) : sharedNoiseTable uniformRank
          (pairedAnswer σ h h' e (partners σ h h' l).1)
          (pairedAnswer σ h h' e (partners σ h h' l).2) a b =
            if b = σ (partners σ h h' l).1 (partners σ h h' l).2 a
              then K (partners σ h h' l).1 a else 0 := by
        rw [sharedNoiseTable]
        simp only [first, second]
        split_ifs with eq
        · rw [← law (partners σ h h' l).1 a]
          congr 1
          ext u
          simp only [mem_ofPred_eq, and_iff_left_iff_imp]
          intro hu
          rw [hu, eq]
        · have none : {u | e (partners σ h h' l).1 u = a ∧
              σ (partners σ h h' l).1 (partners σ h h' l).2 (e (partners σ h h' l).1 u) = b} =
                ∅ := by
            ext u
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
            intro hu hb
            exact eq (by rw [← hb, hu])
          rw [none, measureReal_empty]
      rw [pairMean_succ_eq_sum sampler.fibres,
        (hσ (partners σ h h' l).1 (partners σ h h' l).2 k (by omega) (by omega) same).2]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [table, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have next := partners_append σ h h' l (σ (partners σ h h' l).1 (partners σ h h' l).2 a)
      rw [Equiv.symm_apply_apply] at next
      have step := ih (l ++ [σ (partners σ h h' l).1 (partners σ h h' l).2 a])
        (by rw [List.length_append, List.length_singleton]; omega)
      rw [next] at step
      rw [step]
  exact ⟨_, sampler, by simpa [partners] using mean m [] (by simp)⟩

/-- **The upper end occurs.** The same for the upper end of the recursion. -/
theorem exists_sampler_eq_pairHigh (hK : IsRowStochastic K) (c : List V → List V → ℝ) {m : ℕ}
    {h h' : List V} (len : h.length = h'.length) (ne : h ≠ h') {N : ℕ → ℕ}
    (equal : ∀ g : List V, h.length ≤ g.length → g.length < h.length + m →
      ∀ a, K g a = 0 ∨ K g a = 1 / N g.length) :
    ∃ f : List V → ℝ → V, IsSampler K (h.length + m) uniformRank f ∧
      pairMean uniformRank f c m h h' =
        pairHigh (fun g => {K g}) (fun g => {K g}) c m h h' := by
  obtain ⟨f, sampler, eq⟩ := exists_sampler_eq_pairLow hK (fun g g' => -c g g') len ne equal
  refine ⟨f, sampler, ?_⟩
  rw [pairHigh_eq_neg_pairLow, ← eq]
  simp only [pairMean, integral_neg, neg_neg]

/-- **Equally likely tokens: every value occurs, for every number of steps.** Take two different
histories of equal length. Suppose that at each of the `m` later steps all histories have the same
number of possible tokens, all equally likely. Then for every question about the two complete runs
every number between `pairLow` and `pairHigh` is the mean under some sampler with this kernel. -/
theorem equallyLikelyRangeAttained : EquallyLikelyRangeAttained.{u} := by
  intro V _ _ K hK c m h h' len ne N equal r hr
  obtain ⟨f, hf, low⟩ := exists_sampler_eq_pairLow hK c len ne equal
  obtain ⟨f', hf', high⟩ := exists_sampler_eq_pairHigh hK c len ne equal
  exact exists_sampler_between hK c len hf hf' (by rwa [low, high])

end Attained

end WhichStep.Replay
