module

public import WhichStep.Replay.PartlyMeasured
public import WhichStep.Replay.RankedAnswers
public import WhichStep.Replay.ReplayPrice
public import WhichStep.Replay.ReplayPriceExactStatement

/-! # The exact test for omitting steps from a replay

The expected score along the line between two kernels is polynomial in the mixing weight.
So any dependence on a particular step persists somewhere arbitrarily close to a rerun.
There the testing bound for replay applies.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Bounds (nominal_mem_envelope rowEnvelope)
open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel before)

universe u v w z

variable {V : Type u} [Fintype V] {T : ℕ} {K J : TokenKernel V} {s : Fin T → V}
  {g : List V → ℝ} {t r : Fin T} {a : V}

private theorem redraw_all (hK : IsRowStochastic K) (pos : ∀ r, 0 < K (before [] s r) (s r))
    (M : Finset ℕ) (ok : ∀ r : Fin T, t < r → r.val ∉ M → CanRedraw K g s t a r)
    {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
    {f : List V → U → V} (hf : IsSampler K T μ f) :
    blame μ f g s t a = rerunBlame (measuredKernel K μ f s M) g s t a := by
  let C := fun N => measuredKernel K μ f s N
  have rows (N : Finset ℕ) (h : List V) :
      C N h ∈ rowEnvelope (K h) (taken K s h.length) := by
    unfold C
    by_cases hm : h.length ∈ N ∧ h.length < T
    · rw [measuredKernel_of_mem hf hm.2 hm.1]
      exact posteriorKernel_mem_rowEnvelope hK hf pos hm.2
    rw [measuredKernel_of_notMem hm]
    exact nominal_mem_envelope _ (hK h) (taken_pos pos _) (taken_le_one hK s _)
  have erase (B : Finset ℕ) (hb : ∀ i ∈ B, t.val < i ∧ i < T ∧ i ∉ M) :
      rerunBlame (C (B ∪ M)) g s t a = rerunBlame (C M) g s t a := by
    induction B using Finset.induction_on with
    | empty => simp
    | @insert i B fresh ih =>
      obtain ⟨gt, lt, miss⟩ := hb i (Finset.mem_insert_self _ _)
      have same : rerunAt K (C (insert i B ∪ M)) ⟨i, lt⟩ = C (B ∪ M) := by
        funext h
        by_cases len : h.length = i
        · rw [rerunAt, ite_eq_left len]
          exact (measuredKernel_of_notMem (by simp [len, fresh, miss])).symm
        · rw [rerunAt, ite_eq_right len]
          funext b
          simp [C, measuredKernel, len]
      rw [ok ⟨i, lt⟩ gt miss _ (rows _), same]
      exact ih fun j hj => hb j (Finset.mem_insert_of_mem hj)
  let B := (Finset.range T).filter fun i => t.val < i ∧ i ∉ M
  rw [blame_eq_value hf pos]
  refine Eq.trans ?_ (erase B (by simp [B]; grind))
  refine value_congr g _ _ fun h hp hl => ?_
  have low := hp.length_le
  simp only [List.length_append, List.length_singleton, length_before_nil] at low hl
  have mem : h.length ∈ B ∪ M := by
    by_cases hn : h.length ∈ M
    · exact Finset.mem_union_right _ hn
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by omega, hn⟩)
  exact (measuredKernel_of_mem hf (by omega) mem).symm

private def slide (K J : TokenKernel V) (x : ℝ) : TokenKernel V :=
  fun h b => (1 - x) * K h b + x * J h b

open Polynomial in
private theorem polynomial_slide (K J : TokenKernel V) (g : List V → ℝ) (n : ℕ) (h : List V) :
    ∃ p : ℝ[X], ∀ x, p.eval x = value (slide K J x) g n h := by
  induction n generalizing h with
  | zero => exact ⟨C (g h), fun x => by rw [eval_C, value_at_end]⟩
  | succ n ih =>
    choose p hp using fun b => ih (h ++ [b])
    refine ⟨∑ b, ((1 - X) * C (K h b) + X * C (J h b)) * p b, fun x => ?_⟩
    simp only [eval_finsetSum, eval_mul, eval_add, eval_sub, eval_one, eval_X, eval_C, hp,
      value_one_step, slide]

private theorem slide_near (ne : rerunBlame J g s t a ≠ rerunBlame (rerunAt K J r) g s t a)
    {c : ℝ} (hc : 0 < c) :
    ∃ x ∈ Ioo 0 c,
      rerunBlame (slide K J x) g s t a ≠ rerunBlame (slide K (rerunAt K J r) x) g s t a := by
  obtain ⟨p, hp⟩ := polynomial_slide K J g (T - (t + 1)) (before [] s t ++ [a])
  obtain ⟨q, hq⟩ := polynomial_slide K (rerunAt K J r) g (T - (t + 1)) (before [] s t ++ [a])
  by_contra! none
  have eq : p = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.Ioo_infinite hc).mono fun x hx => ?_
    rw [mem_ofPred_eq, hp, hq]
    exact none x hx
  have one (L : TokenKernel V) : slide K L 1 = L := by funext h b; simp [slide]
  apply ne
  unfold rerunBlame
  simpa only [hp, hq, one] using congrArg (Polynomial.eval 1) eq

/-- A change at a single depth can affect the mean only if some token at that depth
moves the conditional mean under the unaltered kernel. -/
private theorem move_pos {L : TokenKernel V} (hJ : IsRowStochastic J) (hL : IsRowStochastic L)
    (same : ∀ h : List V, h.length ≠ r.val → L h = J h)
    (supp : ∀ h : List V, h.length = r.val → ∀ b, J h b = 0 → L h b = 0)
    (later : t < r) (ne : rerunBlame L g s t a ≠ rerunBlame J g s t a) :
    0 < meanMove J g s t a r := by
  let gain := fun h : List V => ∑ b, J h b *
    |value J g (T - (r + 1)) (h ++ [b]) - value J g (T - r) h|
  have nn (d : ℕ) (h : List V) : 0 ≤ value J gain d h :=
    Finset.sum_nonneg fun _ _ => mul_nonneg
      (Basic.Sequence.traceMass_nonneg J hJ.nonneg _ _ _)
      (Finset.sum_nonneg fun b _ => mul_nonneg (hJ.nonneg _ b) (abs_nonneg _))
  have key (d : ℕ) (h : List V) (len : h.length + d = r) (zero : value J gain d h = 0) :
      value L g (T - h.length) h = value J g (T - h.length) h := by
    induction d generalizing h with
    | zero =>
      have e : h.length = r := by simpa using len
      rw [value_at_end] at zero
      have eq := (Finset.sum_eq_zero_iff_of_nonneg
        (fun b _ => mul_nonneg (hJ.nonneg h b) (abs_nonneg _))).mp
        (show (∑ b, J h b * |value J g (T - (r + 1)) (h ++ [b]) - value J g (T - r) h|) = 0
          from zero)
      rw [value_step _ g (by omega : h.length < T), e]
      calc _ = ∑ b, L h b * value J g (T - r) h := by
              refine Finset.sum_congr rfl fun b _ => ?_
              by_cases hb : J h b = 0
              · simp [supp h e b hb]
              have step := sub_eq_zero.mp
                (abs_eq_zero.mp ((mul_eq_zero.mp (eq b (Finset.mem_univ _))).resolve_left hb))
              have after : value L g (T - (r + 1)) (h ++ [b]) =
                  value J g (T - (r + 1)) (h ++ [b]) := by
                apply value_congr
                intro u pre _
                have le := pre.length_le
                simp only [List.length_append, List.length_singleton] at le
                exact same u (by omega)
              rw [after, step]
           _ = _ := by rw [← Finset.sum_mul, (hL h).sum_eq_one, one_mul]
    | succ d ih =>
      rw [value_one_step] at zero
      have eq := (Finset.sum_eq_zero_iff_of_nonneg
        (fun b _ => mul_nonneg (hJ.nonneg h b) (nn d (h ++ [b])))).mp zero
      have lt : h.length < T := by omega
      rw [value_step L g lt, value_step J g lt, same h (by omega)]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : J h b = 0
      · simp [hb]
      have next := ih (h ++ [b]) (by simp; omega)
        ((mul_eq_zero.mp (eq b (Finset.mem_univ _))).resolve_left hb)
      simp only [List.length_append, List.length_singleton] at next
      rw [next]
  refine (meanMove_nonneg hJ g s t a r).lt_of_ne ?_
  intro zero
  apply ne
  have eq := key (r - (t + 1)) (before [] s t ++ [a]) (by
    simp only [List.length_append, List.length_singleton, length_before_nil]; omega) zero.symm
  simpa only [List.length_append, List.length_singleton, length_before_nil, rerunBlame] using eq

private theorem slide_law (hK : IsRowStochastic K) (hJ : IsRowStochastic J) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : IsRowStochastic (slide K J x) := by
  intro h
  refine ⟨fun b => add_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) (hK.nonneg h b))
    (mul_nonneg hx.1 (hJ.nonneg h b)), ?_⟩
  simp only [slide, Finset.sum_add_distrib, ← Finset.mul_sum, (hK h).sum_eq_one,
    (hJ h).sum_eq_one]
  ring

/-- Every segment towards an admissible kernel starts with a segment of allowed leans.
At a depth where the segment stays fixed we can set the lean to zero. -/
private theorem small_slide (hK : IsRowStochastic K) (pos : ∀ r, 0 < K (before [] s r) (s r))
    (rows : ∀ h, J h ∈ rowEnvelope (K h) (taken K s h.length))
    (fixed : ∀ h : List V, h.length = r.val → J h = K h) :
    ∃ c ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Ioo 0 c,
      ∃ ψ β, IsDirection K ψ ∧ IsLean K s β ∧ β r = 0 ∧ slide K J x = leanRows K ψ β := by
  let A := taken K s
  have hp : ∀ i, 0 < A i := taken_pos pos
  have hl : ∀ i, A i ≤ 1 := taken_le_one hK s
  let d := fun i : Fin T => if A i = 1 then 1 else min (A i) (1 - A i) / 4
  obtain ⟨i, -, least⟩ := Finset.exists_min_image Finset.univ d ⟨r, Finset.mem_univ _⟩
  have bound : d i ∈ Ioc 0 1 := by
    by_cases e : A i = 1
    · simp [d, e]
    have lt := (hl i).lt_of_ne e
    unfold d
    rw [ite_eq_right e]
    exact ⟨by have := hp i; have := sub_pos.mpr lt; positivity,
      by linarith [min_le_left (A i) (1 - A i)]⟩
  refine ⟨d i, bound, ?_⟩
  intro x hx
  let β := fun j : ℕ => if j = r.val ∨ A j = 1 then 0 else x / A j
  let ψ := fun h b => (J h b - K h b) * A h.length / K h b
  have cap (h : List V) (b : V) : J h b * A h.length ≤ K h b :=
    (le_div_iff₀ (hp _)).mp ((rows h).1 b).2
  have zero (h : List V) (b : V) (e : K h b = 0) : J h b = 0 := by
    have le := ((rows h).1 b).2
    rw [e, zero_div] at le
    exact le_antisymm le ((rows h).1 b).1
  have num (h : List V) (b : V) : K h b * ψ h b = (J h b - K h b) * A h.length := by
    by_cases e : K h b = 0
    · simp [e, zero h b e]
    exact mul_div_cancel₀ _ e
  have dir : IsDirection K ψ := by
    constructor
    · intro h b
      rcases (hK.nonneg h b).eq_or_lt with e | gt
      · simp [ψ, ← e]
      rw [show ψ h b = _ from rfl, abs_div, abs_of_pos gt, div_le_iff₀ gt, one_mul, abs_le]
      have lo := mul_nonneg ((rows h).1 b).1 (hp h.length).le
      have hi := mul_le_mul_of_nonneg_left (hl h.length) gt.le
      have clip := cap h b
      have nonneg := mul_nonneg gt.le (hp h.length).le
      constructor <;> linarith
    · intro h
      simp only [num, ← Finset.sum_mul, Finset.sum_sub_distrib, (rows h).2, (hK h).sum_eq_one,
        sub_self, zero_mul]
  have small (j : Fin T) : 0 ≤ β j ∧ β j ≤ 1 / 4 ∧ β j * A j ≤ (1 - A j) / 4 := by
    unfold β
    split_ifs with e
    · exact ⟨le_rfl, by norm_num, by linarith [hl j]⟩
    have b := hx.2.le.trans (least j (Finset.mem_univ _))
    unfold d at b
    rw [ite_eq_right (fun h => e (.inr h))] at b
    refine ⟨div_nonneg hx.1.le (hp _).le, (div_le_iff₀ (hp _)).mpr ?_, ?_⟩
    · linarith [min_le_left (A j) (1 - A j)]
    rw [div_mul_cancel₀ _ (hp _).ne']
    linarith [min_le_right (A j) (1 - A j)]
  refine ⟨ψ, β, dir, ⟨fun j => (small j).1, fun j => (small j).2.1,
    fun j => (small j).2.2⟩, by simp [β], ?_⟩
  funext h b
  rw [slide, leanRows]
  by_cases e : h.length = r.val ∨ A h.length = 1
  · have eq : J h = K h := by
      rcases e with len | one
      · exact fixed _ len
      have row := rows h
      rw [show taken K s h.length = 1 from one, rowEnvelope_one (hK h)] at row
      exact row
    simp only [β, ite_eq_left e, eq]
    ring
  rw [show β h.length = x / A h.length from ite_eq_right e]
  calc _ = K h b + x / A h.length * ((J h b - K h b) * A h.length) := by
           have := (hp h.length).ne'
           field_simp
           ring
       _ = _ := by rw [← num]; ring

/-- Every step which cannot be omitted has a positive cost on some sampler of this agent. -/
theorem replayPriceExact [DecidableEq V] (hK : IsRowStochastic K)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (g : List V → ℝ) (t : Fin T) (ha : a ≠ s t) :
    ReplayPriceExact.{u, v, w, z} K g s t a := by
  refine ⟨fun M ok _ _ _ _ _ hf => redraw_all hK pos M ok hf, ?_⟩
  intro r later no
  unfold CanRedraw at no
  push Not at no
  obtain ⟨L, rows, diff⟩ := no
  let J := rerunAt K L r
  have fixed (h : List V) (hr : h.length = r.val) : J h = K h := ite_eq_left hr
  have one : taken K s r < 1 := by
    refine (taken_le_one hK s r).lt_of_ne fun eq => ?_
    apply diff
    suffices L = J by exact congrArg (fun R => rerunBlame R g s t a) this
    funext h
    by_cases hr : h.length = r.val
    · have row := rows h
      rw [hr, eq, rowEnvelope_one (hK h)] at row
      rw [fixed h hr]
      exact row
    exact (ite_eq_right hr).symm
  have adm (h : List V) : J h ∈ rowEnvelope (K h) (taken K s h.length) := by
    by_cases hr : h.length = r.val
    · rw [fixed h hr]
      exact nominal_mem_envelope _ (hK h) (taken_pos pos _) (taken_le_one hK s _)
    exact (show J h = L h from ite_eq_right hr).symm ▸ rows h
  obtain ⟨c, hc, small⟩ := small_slide hK pos adm fixed
  obtain ⟨x, hx, ne⟩ := slide_near diff hc.1
  obtain ⟨ψ, β, dir, lean, still, eq⟩ := small x hx
  have weight : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le.trans hc.2⟩
  have base := slide_law hK (J := J) (fun h => ⟨fun b => ((adm h).1 b).1, (adm h).2⟩) weight
  have other := slide_law hK (J := L) (fun h => ⟨fun b => ((rows h).1 b).1, (rows h).2⟩) weight
  have unchanged (h : List V) (hr : h.length = r.val) : slide K J x h = K h := by
    funext b
    rw [slide, fixed h hr]
    ring
  have moves : 0 < meanMove (slide K J x) g s t a r := by
    refine move_pos base other ?_ ?_ later ne
    · intro h hn
      funext b
      simp [slide, J, rerunAt, hn]
    intro h hr b hz
    rw [unchanged h hr] at hz
    have le := ((rows h).1 b).2
    rw [hz, zero_div] at le
    simp [slide, hz, le_antisymm le ((rows h).1 b).1]
  refine ⟨_, β, moves, one, ?_, replayPrice hK pos dir lean base eq g ha⟩
  have same : taken (slide K J x) s r = taken K s r := by
    rw [taken_fin, taken_fin, unchanged _ (length_before_nil s r)]
  rw [replayNeed, ite_eq_left still, moveNeed, ite_eq_left later, same]
  exact div_pos (mul_pos (sq_pos_of_pos moves) (sub_pos.mpr one)) (taken_pos pos _)

end WhichStep.Replay
