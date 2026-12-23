module

public import WhichStep.Replay.BlameCorollaries
public import WhichStep.Replay.WideIntervalStatement

/-! # Quick bounds for the blame of a step

`BlameCorollaries` bounds the blame by the success chance `v` of plain reruns and the product `Π` of
the probabilities that the run gave to its tokens after the change: no blame exceeds `v / Π`.

* `exists_stages`: an agent with two tokens that passes stages. After the change it passes stage `r`
  with probability `p r`, and it succeeds if it passes all stages. The success chance of reruns and
  both ends of the interval for the blame are products over the stages.
* `quickBoundAttained`: so the bound `v / Π` is attained, for all probabilities of the tokens of the
  run and for all `v`. With success and failure exchanged, `quickBoundAttained_lower` attains the
  bound `1 - (1 - v) / Π` from below.
* `pass_of_stages`: the same products for stages that follow any history of any kernel.
* `ends_one_step`: both ends when one token is left.
* `abs_value_sub_le`, `blameFewSteps`: a step at which no token can change the expected outcome by
  more than `D r` adds at most `(1 - α r) * D r` to the distance between the blame and `v`. Here
  `α r` is the probability that the run gave to its token at step `r`.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Bounds (lowerTail lowerTail_indicator rowEnvelope upperTail upperTail_indicator)
open Basic.Decision (expectation)
open Basic.Probability (IsProbVec IsRowStochastic bernoulliVec bernoulliVec_apply_true
  isProbVec_bernoulliVec)
open Basic.Sequence (TokenKernel before)

universe u v

/-- **Moving all factors of a product the same way.** Let `c r` be finitely many numbers in
`[0, 1]`, at least one, and let `z` be in `[0, 1]`. Some numbers in `[0, 1]` have the product `z`,
and either each of them is at least `c r`, or each of them is at most `c r`. -/
theorem exists_prod_eq {ι : Type*} {S : Finset ι} (ne : S.Nonempty) {c : ι → ℝ}
    (hc : ∀ r, c r ∈ Icc (0 : ℝ) 1) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    ∃ c' : ι → ℝ, (∀ r, c' r ∈ Icc (0 : ℝ) 1) ∧ ∏ r ∈ S, c' r = z ∧
      ((∀ r, c r ≤ c' r) ∨ ∀ r, c' r ≤ c r) := by
  rcases le_total z (∏ r ∈ S, c r) with le | le
  · have cont : ContinuousOn (fun x => ∏ r ∈ S, min (c r) x) (Icc 0 1) := by fun_prop
    obtain ⟨x, hx, eq⟩ := intermediate_value_Icc zero_le_one cont
      (show z ∈ Icc (∏ r ∈ S, min (c r) 0) (∏ r ∈ S, min (c r) 1) by
        simpa [min_eq_left (hc _).2, min_eq_right (hc _).1, ne.card_ne_zero] using ⟨hz.1, le⟩)
    exact ⟨_, fun r => ⟨le_min (hc r).1 hx.1, (min_le_left _ _).trans (hc r).2⟩, eq,
      .inr fun r => min_le_left _ _⟩
  · have cont : ContinuousOn (fun x => ∏ r ∈ S, max (c r) x) (Icc 0 1) := by fun_prop
    obtain ⟨x, hx, eq⟩ := intermediate_value_Icc zero_le_one cont
      (show z ∈ Icc (∏ r ∈ S, max (c r) 0) (∏ r ∈ S, max (c r) 1) by
        simpa [max_eq_right (hc _).2, max_eq_left (hc _).1] using ⟨le, hz.2⟩)
    exact ⟨_, fun r => ⟨(hc r).1.trans (le_max_left _ _), max_le (hc r).2 hx.2⟩, eq,
      .inl fun r => le_max_left _ _⟩

/-! ### An agent that passes stages -/

section Stages

/-- The kernel of the agent that passes stages. The first token is fair. After the first token
`true` the token `true` at step `i + 1` has probability `α i`, and after the first token `false` it
has probability `p i`. -/
private noncomputable def stageKernel (α p : ℕ → ℝ) : TokenKernel Bool
  | [] => bernoulliVec (1 / 2)
  | true :: h => bernoulliVec (α h.length)
  | false :: h => bernoulliVec (p h.length)

/-- The outcome of the agent that passes stages: `1` if the first token is `false` and all later
tokens are `true`, and `0` otherwise. -/
private def stageOutcome : List Bool → ℝ
  | false :: h => if h.all id then 1 else 0
  | _ => 0

/-- One stage that is passed with probability `p`: the means over the worst part and over the best
part of mass `α` of a function that is `y ≥ 0` after a passed stage and `0` after a failed one. -/
private theorem tails_two {p α y : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hα : α ∈ Ioc (0 : ℝ) 1)
    (hy : 0 ≤ y) {w : Bool → ℝ} (yes : w true = y) (no : w false = 0) :
    lowerTail (bernoulliVec p) α w = max 0 (1 - (1 - p) / α) * y ∧
      upperTail (bernoulliVec p) α w = min 1 (p / α) * y := by
  have scale : (fun r : Bool → ℝ => ∑ b, r b * w b) = fun r =>
      y • ∑ b, r b * if b ∈ ({true} : Finset Bool) then 1 else 0 := by
    funext r
    simp [yes, no, mul_comm]
  have hq := isProbVec_bernoulliVec hp.1 hp.2
  have low := lowerTail_indicator hq hα.1 hα.2 {true}
  have high := upperTail_indicator hq hα.1 hα.2 {true}
  rw [lowerTail] at low ⊢
  rw [upperTail] at high ⊢
  rw [scale, ← image_image (fun x => y • x), image_smul, Real.sInf_smul_of_nonneg hy,
    Real.sSup_smul_of_nonneg hy, low, high]
  simp [bernoulliVec_apply_true, mul_comm]

/-- One backward pass over the stages. If the tail of a function that is `0` after a failed stage
is `c i` times its value after a passed stage `i`, then the pass gives the product of the `c i`. -/
private theorem stages_pass {X : ℕ → List Bool → ℝ} {c : ℕ → ℝ} {N : ℕ} (hc : ∀ i, 0 ≤ c i)
    (done : ∀ h, X 0 h = stageOutcome h)
    (step : ∀ m w, w.length < N → 0 ≤ X m (false :: (w ++ [true])) →
      X m (false :: (w ++ [false])) = 0 →
      X (m + 1) (false :: w) = c w.length * X m (false :: (w ++ [true])))
    (m : ℕ) (w : List Bool) (fits : w.length + m ≤ N) :
    X m (false :: w) = if w.all id then ∏ i ∈ Finset.range m, c (w.length + i) else 0 := by
  induction m generalizing w with
  | zero => simp [done, stageOutcome]
  | succ m ih =>
    have yes := ih (w ++ [true]) (by simp; omega)
    have no := ih (w ++ [false]) (by simp; omega)
    have nonneg : 0 ≤ X m (false :: (w ++ [true])) := by
      rw [yes]
      split
      · exact Finset.prod_nonneg fun i _ => hc _
      · exact le_rfl
    rw [step m w (by omega) nonneg (by simpa using no), yes, Finset.prod_range_succ']
    simp [mul_comm, Nat.add_assoc, Nat.add_comm 1]

/-- **An agent that passes stages.** For all numbers `α r` in `(0, 1]` and `p r` in `[0, 1]` there
are an agent with two tokens and a run of positive probability with the following properties. The
later tokens of the run had the probabilities `α r`. Reruns after a change of the first step succeed
with probability `∏ r, p r`. The lower end of the interval for the blame is the product of
`max 0 (1 - (1 - p r) / α r)`, and the upper end is the product of `min 1 (p r / α r)`. -/
theorem exists_stages {n : ℕ} {α p : Fin n → ℝ} (hα : ∀ r, α r ∈ Ioc (0 : ℝ) 1)
    (hp : ∀ r, p r ∈ Icc (0 : ℝ) 1) :
    ∃ (K : TokenKernel Bool) (g : List Bool → ℝ) (s : Fin (n + 1) → Bool),
      IsRowStochastic K ∧ (∀ h, g h = 0 ∨ g h = 1) ∧ (∀ r, 0 < K (before [] s r) (s r)) ∧
      (∀ r : Fin n, K (before [] s r.succ) (s r.succ) = α r) ∧
      rerunBlame K g s 0 (!s 0) = ∏ r, p r ∧
      worstBlame K g s 0 (!s 0) = ∏ r, max 0 (1 - (1 - p r) / α r) ∧
      bestBlame K g s 0 (!s 0) = ∏ r, min 1 (p r / α r) := by
  let α' (i : ℕ) : ℝ := if h : i < n then α ⟨i, h⟩ else 1
  let p' (i : ℕ) : ℝ := if h : i < n then p ⟨i, h⟩ else 1
  have hα' (i : ℕ) : α' i ∈ Ioc (0 : ℝ) 1 := by
    simp only [α']
    split
    · exact hα _
    · exact right_mem_Ioc.mpr one_pos
  have hp' (i : ℕ) : p' i ∈ Icc (0 : ℝ) 1 := by
    simp only [p']
    split
    · exact hp _
    · exact right_mem_Icc.mpr zero_le_one
  let K := stageKernel α' p'
  let s : Fin (n + 1) → Bool := fun _ => true
  have hK : IsRowStochastic K := by
    rintro (_ | ⟨_ | _, h⟩)
    · exact isProbVec_bernoulliVec (by norm_num) (by norm_num)
    · exact isProbVec_bernoulliVec (hp' _).1 (hp' _).2
    · exact isProbVec_bernoulliVec (hα' _).1.le (hα' _).2
  have history (r : Fin (n + 1)) : before [] s r = List.replicate r true := by
    rw [before, List.nil_append, List.ofFn_const, List.take_replicate, min_eq_left r.is_lt.le]
  have later (r : Fin n) : K (before [] s r.succ) (s r.succ) = α r := by
    rw [history, Fin.val_succ, List.replicate_succ]
    change bernoulliVec (α' (List.replicate r.val true).length) true = α r
    simp [bernoulliVec_apply_true, α']
  have level {i : ℕ} (hi : i < n) : taken K s (i + 1) = α' i := by
    rw [taken, dite_eq_left (by omega : i + 1 < n + 1)]
    exact (later ⟨i, hi⟩).trans (by simp [α', hi])
  have start (X : ℕ → List Bool → ℝ) {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i)
      (done : ∀ h, X 0 h = stageOutcome h)
      (step : ∀ m w, w.length < n → 0 ≤ X m (false :: (w ++ [true])) →
        X m (false :: (w ++ [false])) = 0 →
        X (m + 1) (false :: w) = c w.length * X m (false :: (w ++ [true]))) :
      X n (before [] s 0 ++ [!s 0]) = ∏ r : Fin n, c r := by
    refine (stages_pass hc done step n [] (by simp)).trans ?_
    simp [Finset.prod_range]
  refine ⟨K, stageOutcome, s, hK, fun h => ?_, fun r => ?_, later, ?_, ?_, ?_⟩
  · unfold stageOutcome
    split
    · split <;> simp
    · simp
  · refine Fin.cases ?_ (fun r => ?_) r
    · change (0 : ℝ) < bernoulliVec (1 / 2) true
      norm_num [bernoulliVec_apply_true]
    · rw [later]
      exact (hα r).1
  · refine (start (value K stageOutcome) (fun i => (hp' i).1) (value_at_end K _)
      fun m w _ _ no => ?_).trans (by simp [p'])
    rw [value_one_step, Fintype.sum_bool]
    simp only [List.cons_append, no, mul_zero, add_zero]
    rfl
  · refine (start (worst K (taken K s) stageOutcome) (c := fun i => max 0 (1 - (1 - p' i) / α' i))
      (fun i => le_max_left _ _) (fun _ => rfl) fun m w hw yes no => ?_).trans (by simp [p', α'])
    exact (congrArg (fun x => lowerTail _ x _) (level hw)).trans
      (tails_two (hp' _) (hα' _) yes rfl no).1
  · refine (start (best K (taken K s) stageOutcome) (c := fun i => min 1 (p' i / α' i))
      (fun i => le_min zero_le_one (div_nonneg (hp' i).1 (hα' i).1.le)) (fun _ => rfl)
      fun m w hw yes no => ?_).trans (by simp [p', α'])
    exact (congrArg (fun x => upperTail _ x _) (level hw)).trans
      (tails_two (hp' _) (hα' _) yes rfl no).2

end Stages

/-- **The quick bound is best possible.** Let `Π` be the product of the probabilities `α r` of the
later tokens of a run. For all `α` (at least one) and all `v` in `[0, 1]`, an agent with two tokens
has a run with these probabilities, reruns that succeed with probability `v`, and the upper end
`min 1 (v / Π)`. -/
theorem quickBoundAttained : QuickBoundAttained := by
  intro n α hα v hv
  obtain ⟨p, hp, prod, move⟩ :=
    exists_prod_eq Finset.univ_nonempty (fun r => Ioc_subset_Icc_self (hα r)) hv
  obtain ⟨K, g, s, hK, hg, pos, later, rerun, -, high⟩ := exists_stages hα hp
  refine ⟨K, g, s, hK, hg, pos, later, rerun.trans prod, high.trans ?_⟩
  have all : 0 < ∏ r, α r := Finset.prod_pos fun r _ => (hα r).1
  rcases move with up | down
  · rw [Finset.prod_eq_one fun r _ => min_eq_left ((one_le_div (hα r).1).mpr (up r)), min_eq_left]
    rw [one_le_div all, ← prod]
    exact Finset.prod_le_prod₀ (fun r _ => (hα r).1.le) fun r _ => up r
  · rw [Finset.prod_congr rfl fun r _ => min_eq_right ((div_le_one (hα r).1).mpr (down r)),
      Finset.prod_div_distrib, prod, min_eq_right]
    rw [div_le_one all, ← prod]
    exact Finset.prod_le_prod₀ (fun r _ => (hp r).1) fun r _ => down r

/-! ### Only steps that matter count -/

section FewSteps

variable {V : Type u} [Fintype V]

/-- A law `r` that is at most `q / α` differs from `q` by a part of mass at most `1 - α`. If no two
possible tokens have values further apart than `D`, the mean grows by at most `(1 - α) * D`. -/
private theorem mean_sub_mean_le {q r X : V → ℝ} {α D : ℝ} (hq : IsProbVec q) (h0 : 0 < α)
    (hr : r ∈ rowEnvelope q α) (gap : ∀ b b', 0 < q b → 0 < q b' → X b - X b' ≤ D) :
    ∑ b, r b * X b - ∑ b, q b * X b ≤ (1 - α) * D := by
  have none {b : V} (zero : 0 = q b) : r b = 0 :=
    le_antisymm (by simpa [← zero] using (hr.1 b).2) (hr.1 b).1
  have rest (b : V) : 0 ≤ q b - α * r b := sub_nonneg.mpr ((le_div_iff₀' h0).mp (hr.1 b).2)
  have top {b' : V} (hb' : 0 < q b') : ∑ b, r b * X b ≤ X b' + D := by
    calc ∑ b, r b * X b ≤ ∑ b, r b * (X b' + D) := by
          refine Finset.sum_le_sum fun b _ => ?_
          rcases (hq.nonneg b).eq_or_lt with zero | hb
          · simp [none zero]
          · exact mul_le_mul_of_nonneg_left (by linarith [gap b b' hb hb']) (hr.1 b).1
      _ = X b' + D := by rw [← Finset.sum_mul, hr.2, one_mul]
  have mean : ∑ b, (q b - α * r b) * (∑ b, r b * X b) ≤ ∑ b, (q b - α * r b) * (X b + D) := by
    refine Finset.sum_le_sum fun b _ => ?_
    rcases (hq.nonneg b).eq_or_lt with zero | hb
    · simp [none zero, ← zero]
    · exact mul_le_mul_of_nonneg_left (top hb) (rest b)
  simp only [mul_add, sub_mul, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hq.sum_eq_one, hr.2] at mean
  linarith

/-- One of the two inequalities in `abs_value_sub_le`. -/
private theorem value_sub_value_le {K c : TokenKernel V} (hK : IsRowStochastic K) {α : ℕ → ℝ}
    (h0 : ∀ r, 0 < α r) {g : List V → ℝ} {D : ℕ → ℝ} {T : ℕ} (n : ℕ) (h : List V)
    (fits : h.length + n = T)
    (rows : ∀ h' : List V, h.length ≤ h'.length → h'.length < T →
      c h' ∈ rowEnvelope (K h') (α h'.length))
    (gap : ∀ (h' : List V) (b b' : V), h.length ≤ h'.length → h'.length < T → 0 < K h' b →
      0 < K h' b' → value K g (T - (h'.length + 1)) (h' ++ [b]) -
        value K g (T - (h'.length + 1)) (h' ++ [b']) ≤ D h'.length) :
    value c g n h - value K g n h ≤ ∑ r ∈ Finset.Ico h.length T, (1 - α r) * D r := by
  induction n generalizing h with
  | zero => simp [value_at_end, ← fits]
  | succ n ih =>
    have len (b : V) : (h ++ [b]).length = h.length + 1 := by simp
    have next (b : V) := ih (h ++ [b]) (by rw [len]; omega)
      (fun h' low => rows h' (by rw [len] at low; omega))
      fun h' b b' low => gap h' b b' (by rw [len] at low; omega)
    simp only [len] at next
    have row := rows h le_rfl (by omega)
    have here := mean_sub_mean_le (hK h) (h0 _) row fun b b' => gap h b b' le_rfl (by omega)
    rw [show T - (h.length + 1) = n by omega] at here
    have later := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (next b) (row.1 b).1
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, row.2, one_mul] at later
    rw [value_one_step, value_one_step, Finset.sum_eq_sum_Ico_succ_bot (by omega : h.length < T)]
    linarith

/-- **Only steps that matter count, for any rows.** Let every row of `c` be a law that is at most
the row of `K` divided by `α r`, where `r` is the length of the history. Let `D r` bound the
difference that the token of step `r` can make to the expected outcome under `K`. Then the expected
outcomes under `c` and under `K` differ by at most the sum of `(1 - α r) * D r` over the steps that
are still to come. -/
theorem abs_value_sub_le {K c : TokenKernel V} (hK : IsRowStochastic K) {α : ℕ → ℝ}
    (h0 : ∀ r, 0 < α r) {g : List V → ℝ} {D : ℕ → ℝ} {T : ℕ} (n : ℕ) (h : List V)
    (fits : h.length + n = T)
    (rows : ∀ h' : List V, h.length ≤ h'.length → h'.length < T →
      c h' ∈ rowEnvelope (K h') (α h'.length))
    (gap : ∀ (h' : List V) (b b' : V), h.length ≤ h'.length → h'.length < T → 0 < K h' b →
      0 < K h' b' → value K g (T - (h'.length + 1)) (h' ++ [b]) -
        value K g (T - (h'.length + 1)) (h' ++ [b']) ≤ D h'.length) :
    |value c g n h - value K g n h| ≤ ∑ r ∈ Finset.Ico h.length T, (1 - α r) * D r := by
  have flip (K : TokenKernel V) (n : ℕ) (h : List V) :
      value K (fun h => -g h) n h = -value K g n h := by
    simp [value, expectation, Finset.sum_neg_distrib]
  have below := value_sub_value_le hK h0 (g := fun h => -g h) n h fits rows
    fun h' b b' low high hb hb' => by
      rw [flip, flip]
      linarith [gap h' b' b low high hb' hb]
  rw [flip, flip] at below
  exact abs_le.mpr ⟨by linarith, value_sub_value_le hK h0 n h fits rows gap⟩

/-- **Only steps that matter count.** Let `D r` bound the difference that the token of step `r` can
make to the expected outcome. For every sampler, the blame of step `t` differs from the expected
outcome of plain reruns by at most the sum of `(1 - α r) * D r` over the later steps `r`, where
`α r` is the probability that the run gave to its token at step `r`. -/
theorem blameFewSteps : BlameFewSteps.{u, v} := by
  intro V _ _ K hK g T s pos t a _ D gap U _ μ _ f hf
  have := t.isLt
  have len : (before [] s t ++ [a]).length = t + 1 := by simp [length_before_nil]
  have bound := abs_value_sub_le hK (taken_pos pos) (T - (t + 1)) (before [] s t ++ [a])
    (by rw [len]; omega) (fun h _ high => posteriorKernel_mem_rowEnvelope hK hf pos high)
    fun h b b' low => gap h b b' (by rw [len] at low; omega)
  rw [len] at bound
  rwa [blame_eq_value hf pos]

end FewSteps

/-! ### The lower end -/

/-- **The lower end of the quick bound.** Let `Π` be the product of the probabilities `α r` of the
later tokens of a run. For all `α` (at least one) and all `v` in `[0, 1]`, an agent with two tokens
has a run with these probabilities, reruns that succeed with probability `v`, and the lower end
`max 0 (1 - (1 - v) / Π)`. It is the agent of `quickBoundAttained` for `1 - v`, with success and
failure exchanged. -/
theorem quickBoundAttained_lower (n : ℕ) (α : Fin (n + 1) → ℝ) (hα : ∀ r, α r ∈ Ioc (0 : ℝ) 1)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    ∃ (K : TokenKernel Bool) (g : List Bool → ℝ) (s : Fin (n + 2) → Bool),
      IsRowStochastic K ∧ (∀ h, g h = 0 ∨ g h = 1) ∧ (∀ r, 0 < K (before [] s r) (s r)) ∧
      (∀ r : Fin (n + 1), K (before [] s r.succ) (s r.succ) = α r) ∧
      rerunBlame K g s 0 (!s 0) = v ∧
      worstBlame K g s 0 (!s 0) = max 0 (1 - (1 - v) / ∏ r, α r) := by
  obtain ⟨K, g, s, hK, hg, pos, later, rerun, high⟩ :=
    quickBoundAttained n α hα (1 - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
  refine ⟨K, fun h => 1 - g h, s, hK, fun h => by rcases hg h with e | e <;> simp [e], pos, later,
    ?_, ?_⟩
  · refine (value_const_sub hK g 1 _ _).trans ?_
    change 1 - rerunBlame K g s 0 (!s 0) = v
    rw [rerun, sub_sub_cancel]
  · rw [bestBlame, best_eq_sub_worst hK (taken_pos pos) (taken_le_one hK s) g 1] at high
    change worst K (taken K s) (fun h => 1 - g h) _ _ = _
    have flip := max_sub_sub_left (1 : ℝ) 1 ((1 - v) / ∏ r, α r)
    rw [sub_self] at flip
    rw [flip, ← high, sub_sub_cancel]

/-! ### Stages after any history -/

/-- One backward pass over stages after the history `h`. If the tail of a function that is `0`
after a failed stage is `c i` times its value after a passed stage `i`, then the pass gives the
product of the `c i`. -/
private theorem stages_after {X : ℕ → List Bool → ℝ} {c : ℕ → ℝ} {h : List Bool} {n : ℕ}
    (hc : ∀ i, 0 ≤ c i)
    (done : ∀ w : List Bool, w.length = n → X 0 (h ++ w) = if w.all id then 1 else 0)
    (step : ∀ (m : ℕ) (w : List Bool), w.length < n → 0 ≤ X m (h ++ w ++ [true]) →
      X m (h ++ w ++ [false]) = 0 → X (m + 1) (h ++ w) = c w.length * X m (h ++ w ++ [true]))
    (m : ℕ) (w : List Bool) (fits : w.length + m = n) :
    X m (h ++ w) = if w.all id then ∏ i ∈ Finset.range m, c (w.length + i) else 0 := by
  induction m generalizing w with
  | zero => simpa using done w fits
  | succ m ih =>
    have yes := ih (w ++ [true]) (by simp; omega)
    have no := ih (w ++ [false]) (by simp; omega)
    rw [← List.append_assoc] at yes no
    have nonneg : 0 ≤ X m (h ++ w ++ [true]) := by
      rw [yes]
      split
      · exact Finset.prod_nonneg fun i _ => hc _
      · exact le_rfl
    rw [step m w (by omega) nonneg (by simpa using no), yes, Finset.prod_range_succ']
    simp [mul_comm, Nat.add_assoc, Nat.add_comm 1]

/-- **Stages after any history.** Let an agent with two tokens have `n` tokens left after the
history `h`. Let the token `true` have probability `p i` at the later step `i`, whatever the tokens
after `h` were, and let the outcome be `1` if all `n` later tokens are `true` and `0` otherwise.
Then the expected outcome is the product of the `p i`. The worst case is the product of
`max 0 (1 - (1 - p i) / α r)`, and the best case is the product of `min 1 (p i / α r)`, where
`r = h.length + i` is the number of the step. -/
theorem pass_of_stages {K : TokenKernel Bool} {α : ℕ → ℝ} (hα : ∀ r, α r ∈ Ioc (0 : ℝ) 1)
    {g : List Bool → ℝ} {h : List Bool} {n : ℕ} {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (row : ∀ w : List Bool, w.length < n → K (h ++ w) = bernoulliVec (p w.length))
    (out : ∀ w : List Bool, w.length = n → g (h ++ w) = if w.all id then 1 else 0) :
    value K g n h = ∏ i ∈ Finset.range n, p i ∧
      worst K α g n h =
        ∏ i ∈ Finset.range n, max 0 (1 - (1 - p i) / α (h.length + i)) ∧
      best K α g n h = ∏ i ∈ Finset.range n, min 1 (p i / α (h.length + i)) := by
  have start (X : ℕ → List Bool → ℝ) {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i)
      (done : ∀ h, X 0 h = g h)
      (step : ∀ (m : ℕ) (w : List Bool), w.length < n → 0 ≤ X m (h ++ w ++ [true]) →
        X m (h ++ w ++ [false]) = 0 →
        X (m + 1) (h ++ w) = c w.length * X m (h ++ w ++ [true])) :
      X n h = ∏ i ∈ Finset.range n, c i := by
    simpa using stages_after hc (fun w hw => (done _).trans (out w hw)) step n [] (by simp)
  refine ⟨start (value K g) (fun i => (hp i).1) (value_at_end K g) fun m w hw _ no => ?_,
    start (worst K α g) (c := fun i => max 0 (1 - (1 - p i) / α (h.length + i)))
      (fun i => le_max_left _ _) (fun _ => rfl) fun m w hw yes no => ?_,
    start (best K α g) (c := fun i => min 1 (p i / α (h.length + i)))
      (fun i => le_min zero_le_one (div_nonneg (hp i).1 (hα _).1.le)) (fun _ => rfl)
      fun m w hw yes no => ?_⟩
  · rw [value_one_step, Fintype.sum_bool, no, row w hw, bernoulliVec_apply_true]
    simp
  · rw [worst, row w hw, List.length_append]
    exact (tails_two (hp _) (hα _) yes rfl no).1
  · rw [best, row w hw, List.length_append]
    exact (tails_two (hp _) (hα _) yes rfl no).2

/-! ### One token left -/

/-- **One token left.** Let one token be left after the history `h`, and let it bring success
exactly if it lies in `B`. If this has the probability `q`, and the run gave its token at this step
the probability `α`, then the worst case is `max 0 (1 - (1 - q) / α)` and the best case is
`min 1 (q / α)`. -/
theorem ends_one_step {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}
    (hK : IsRowStochastic K) {α : ℕ → ℝ} (h0 : ∀ r, 0 < α r) (h1 : ∀ r, α r ≤ 1)
    {g : List V → ℝ} {h : List V} {B : Finset V}
    (out : ∀ b, g (h ++ [b]) = if b ∈ B then 1 else 0) :
    worst K α g 1 h = max 0 (1 - (1 - ∑ b ∈ B, K h b) / α h.length) ∧
      best K α g 1 h = min 1 ((∑ b ∈ B, K h b) / α h.length) := by
  simp only [worst, best, out]
  exact ⟨lowerTail_indicator (hK h) (h0 _) (h1 _) B, upperTail_indicator (hK h) (h0 _) (h1 _) B⟩

end WhichStep.Replay
