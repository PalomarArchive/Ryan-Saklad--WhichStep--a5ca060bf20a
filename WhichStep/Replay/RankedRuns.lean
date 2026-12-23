module

public import WhichStep.Replay.RankedAnswers
public import WhichStep.Replay.TwoWorldsRanking

/-! # One rule that is best for all pairs of histories at once

Two runs draw their next tokens from allowed laws, and the recursion over pairs of histories
(`pairLow`, `pairHigh`) chooses the best joint law at every pair. A sampler has less freedom: its
answer to one history cannot depend on the history of the other run. This file gives a condition
under which nothing is lost.

* `RankedRun`, `exists_rankedRun_best`, `exists_rankedRun_worst`: every step may draw from any
  part of its law of a given mass. One rule draws from the best part, another from the worst.
* `OrderedBy`: a better history stays better. If one history has a higher score than another one
  of equal length, then the next token leads to every level of the score at least as often.
* `RankedRun.pairLow_eq`: under this condition the ranked answers of two runs attain the recursion
  at all pairs of histories, for every number of steps and every question with decreasing
  differences in the two scores.
* `exists_ranking_of_orderedBy`: this for the question that the first run fails and the second
  succeeds, at both ends of the recursion.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Bounds (rowEnvelope)
open Basic.Probability (IsCoupling IsProbVec eventMass eventMass_compl_eq)
open Basic.Sampling (IsCalibrated MeasurableFibres ae_mem_Ico_uniformRank sharedNoiseTable
  uniformRank)

universe u

variable {V : Type u} [Fintype V]

/-! ### Runs whose answers are ranked -/

/-- **The ranked answers of one of two runs.** Runs have `N` tokens. The rows `Q` say which laws
the next token may have, and `W` is a set of histories that every allowed token keeps. The answers
`e` read one uniform number and have allowed laws. Let `S` be a score of histories, and let `D` be
`S` or `-S`. For the histories in `W` of length at least `q - 1`, the score of the next history
falls as the number grows, and among all allowed laws, listed by the same score, the answer `e` has
the largest `D` for every number. If two histories in `W` have equal length at least `q`, the one
with the higher score still has the higher score after the next token, for every number. -/
structure RankedRun (Q : List V → Set (V → ℝ)) (W : Set (List V)) (q N : ℕ) (S D : List V → ℝ)
    (e : List V → ℝ → V) : Prop where
  /-- The answers read one uniform number and have allowed laws. -/
  answers : AnswersFrom Q e
  /-- An allowed token leads to a history in `W`. -/
  closed : ∀ w ∈ W, ∀ p ∈ Q w, ∀ b, p b ≠ 0 → w ++ [b] ∈ W
  /-- The run prefers high scores or low scores. -/
  sign : D = S ∨ D = fun w => -S w
  /-- The next score falls as the number grows. -/
  anti : ∀ w ∈ W, q ≤ w.length + 1 → w.length < N →
    AntitoneOn (fun u => S (w ++ [e w u])) (Ico 0 1)
  /-- No other allowed law does better for any number. -/
  most : ∀ w ∈ W, q ≤ w.length + 1 → w.length < N → ∀ p ∈ Q w, ∃ d : ℝ → V,
    MeasurableFibres d ∧ IsCalibrated uniformRank d p ∧
      AntitoneOn (fun u => S (w ++ [d u])) (Ico 0 1) ∧
      ∀ u ∈ Ico (0 : ℝ) 1, D (w ++ [d u]) ≤ D (w ++ [e w u])
  /-- A higher score stays a higher score. -/
  mono : ∀ w ∈ W, ∀ k ∈ W, w.length = k.length → q ≤ w.length → w.length < N → S w ≤ S k →
    ∀ u ∈ Ico (0 : ℝ) 1, S (w ++ [e w u]) ≤ S (k ++ [e k u])

/-- The question `c` about two histories of length `L` falls when `D` rises for the first history
and when `D'` rises for the second, and it has decreasing differences in the scores `S` and
`S'`. -/
structure RankCost (W W' : Set (List V)) (S S' D D' : List V → ℝ) (L : ℕ)
    (c : List V → List V → ℝ) : Prop where
  /-- The question falls when `D` rises for the first history. -/
  left : ∀ w ∈ W, ∀ k ∈ W, ∀ w' ∈ W', w.length = L → k.length = L → w'.length = L →
    D w ≤ D k → c k w' ≤ c w w'
  /-- The question falls when `D'` rises for the second history. -/
  right : ∀ w ∈ W, ∀ w' ∈ W', ∀ k' ∈ W', w.length = L → w'.length = L → k'.length = L →
    D' w' ≤ D' k' → c w k' ≤ c w w'
  /-- The question has decreasing differences in the two scores. -/
  cross : ∀ w ∈ W, ∀ k ∈ W, ∀ w' ∈ W', ∀ k' ∈ W', w.length = L → k.length = L →
    w'.length = L → k'.length = L → S w ≤ S k → S' w' ≤ S' k' → c w w' + c k k' ≤ c w k' + c k w'

section Runs

variable {Q Q' : List V → Set (V → ℝ)} {W W' : Set (List V)} {q N : ℕ} {S S' D D' : List V → ℝ}
  {e e' : List V → ℝ → V}

omit [Fintype V] in
private theorem RankCost.congr {L : ℕ} {c c' : List V → List V → ℝ}
    (hc : RankCost W W' S S' D D' L c)
    (eq : ∀ w ∈ W, ∀ w' ∈ W', w.length = L → w'.length = L → c' w w' = c w w') :
    RankCost W W' S S' D D' L c' where
  left w hw k hk w' hw' l₁ l₂ l₃ le := by
    rw [eq k hk w' hw' l₂ l₃, eq w hw w' hw' l₁ l₃]
    exact hc.left w hw k hk w' hw' l₁ l₂ l₃ le
  right w hw w' hw' k' hk' l₁ l₂ l₃ le := by
    rw [eq w hw k' hk' l₁ l₃, eq w hw w' hw' l₁ l₂]
    exact hc.right w hw w' hw' k' hk' l₁ l₂ l₃ le
  cross w hw k hk w' hw' k' hk' l₁ l₂ l₃ l₄ le le' := by
    rw [eq w hw w' hw' l₁ l₃, eq k hk k' hk' l₂ l₄, eq w hw k' hk' l₁ l₄, eq k hk w' hw' l₂ l₃]
    exact hc.cross w hw k hk w' hw' k' hk' l₁ l₂ l₃ l₄ le le'

/-- For almost every number the next history stays in the set. -/
theorem RankedRun.ae_mem (he : RankedRun Q W q N S D e) {w : List V} (hw : w ∈ W) :
    ∀ᵐ u ∂uniformRank, w ++ [e w u] ∈ W := by
  obtain ⟨-, p, hp, law⟩ := he.answers w
  filter_upwards [ae_ne_zero_of_isCalibrated law] with u hu
  exact he.closed w hw p hp _ hu

omit [Fintype V] in
private theorem RankedRun.mono_sign (he : RankedRun Q W q N S D e) {w k : List V} (hw : w ∈ W)
    (hk : k ∈ W) (len : w.length = k.length) (hq : q ≤ w.length) (hN : w.length < N)
    (le : D w ≤ D k) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) : D (w ++ [e w u]) ≤ D (k ++ [e k u]) := by
  rcases he.sign with eq | eq
  · rw [eq] at le ⊢
    exact he.mono w hw k hk len hq hN le u hu
  · rw [eq] at le ⊢
    exact neg_le_neg (he.mono k hk w hw len.symm (len ▸ hq) (len ▸ hN) (neg_le_neg_iff.mp le) u hu)

omit [Fintype V] in
private theorem sign_eq (sign : D = S ∨ D = fun w => -S w) {w k : List V} (eq : S w = S k) :
    D w = D k := by
  rcases sign with h | h <;> simp only [h, eq]

/-- **One step.** If the question has decreasing differences after the next token, then the two
ranked answers have the smallest mean among all allowed joint laws of the two next tokens. -/
theorem RankedRun.mean_le (he : RankedRun Q W q N S D e) (he' : RankedRun Q' W' q N S' D' e')
    {c : List V → List V → ℝ} {L : ℕ} (hc : RankCost W W' S S' D D' (L + 1) c) {w w' : List V}
    (hw : w ∈ W) (hw' : w' ∈ W') (len : w.length = L) (len' : w'.length = L) (hq : q ≤ L + 1)
    (hN : L < N) {p r : V → ℝ} (hp : p ∈ Q w) (hr : r ∈ Q' w') {J : V → V → ℝ}
    (hJ : IsCoupling p r J) :
    ∑ b, ∑ b', sharedNoiseTable uniformRank (e w) (e' w') b b' * c (w ++ [b]) (w' ++ [b']) ≤
      ∑ b, ∑ b', J b b' * c (w ++ [b]) (w' ++ [b']) := by
  obtain ⟨d, fibres, law, anti, most⟩ := he.most w hw (by omega) (by omega) p hp
  obtain ⟨d', fibres', law', anti', most'⟩ := he'.most w' hw' (by omega) (by omega) r hr
  have next {b : V} (hb : p b ≠ 0) : w ++ [b] ∈ W := he.closed w hw p hp b hb
  have next' {b : V} (hb : r b ≠ 0) : w' ++ [b] ∈ W' := he'.closed w' hw' r hr b hb
  have one (b : V) : (w ++ [b]).length = L + 1 := by simp [len]
  have one' (b : V) : (w' ++ [b]).length = L + 1 := by simp [len']
  refine le_trans ?_ (ranked_mean_le (F := fun b b' => c (w ++ [b]) (w' ++ [b'])) fibres law anti
    fibres' law' anti' (fun b k b' hb hk hb' eq => ?_) (fun b b' k' hb hb' hk' eq => ?_)
    (fun b k b' k' hb hk hb' hk' le le' => hc.cross _ (next hb) _ (next hk) _ (next' hb') _
      (next' hk') (one _) (one _) (one' _) (one' _) le le') hJ)
  · rw [shared_mean_eq_integral (he.answers w).1 (he'.answers w').1
        fun b b' => c (w ++ [b]) (w' ++ [b']),
      shared_mean_eq_integral fibres fibres' fun b b' => c (w ++ [b]) (w' ++ [b'])]
    refine integral_mono_ae (integrable_shared (he.answers w).1 (he'.answers w').1
      fun b b' => c (w ++ [b]) (w' ++ [b'])) (integrable_shared fibres fibres'
      fun b b' => c (w ++ [b]) (w' ++ [b'])) ?_
    filter_upwards [ae_mem_Ico_uniformRank, he.ae_mem hw, he'.ae_mem hw',
      ae_ne_zero_of_isCalibrated law, ae_ne_zero_of_isCalibrated law'] with u hu h₁ h₁' h₂ h₂'
    exact (hc.left _ (next h₂) _ h₁ _ h₁' (one _) (one _) (one' _) (most u hu)).trans
      (hc.right _ (next h₂) _ (next' h₂') _ h₁' (one _) (one' _) (one' _) (most' u hu))
  · have both := sign_eq he.sign eq
    exact le_antisymm
      (hc.left _ (next hk) _ (next hb) _ (next' hb') (one _) (one _) (one' _) both.ge)
      (hc.left _ (next hb) _ (next hk) _ (next' hb') (one _) (one _) (one' _) both.le)
  · have both := sign_eq he'.sign eq
    exact le_antisymm
      (hc.right _ (next hb) _ (next' hk') _ (next' hb') (one _) (one' _) (one' _) both.ge)
      (hc.right _ (next hb) _ (next' hb') _ (next' hk') (one _) (one' _) (one' _) both.le)

/-- **Decreasing differences are kept.** If a question has decreasing differences after the next
token, so has its mean under two ranked answers, at all histories where a higher score stays a
higher score. -/
private theorem RankCost.step (he : RankedRun Q W q N S D e) (he' : RankedRun Q' W' q N S' D' e')
    {c : List V → List V → ℝ} {L : ℕ} (hc : RankCost W W' S S' D D' (L + 1) c) (hq : q ≤ L)
    (hN : L < N) : RankCost W W' S S' D D' L fun w w' => ∑ b, ∑ b',
      sharedNoiseTable uniformRank (e w) (e' w') b b' * c (w ++ [b]) (w' ++ [b']) := by
  have mean (w w' : List V) := shared_mean_eq_integral (he.answers w).1 (he'.answers w').1
    fun b b' => c (w ++ [b]) (w' ++ [b'])
  have int (w w' : List V) := integrable_shared (he.answers w).1 (he'.answers w').1
    fun b b' => c (w ++ [b]) (w' ++ [b'])
  refine ⟨fun w hw k hk w' hw' l₁ l₂ l₃ le => ?_, fun w hw w' hw' k' hk' l₁ l₂ l₃ le => ?_,
    fun w hw k hk w' hw' k' hk' l₁ l₂ l₃ l₄ le le' => ?_⟩
  · rw [mean, mean]
    refine integral_mono_ae (int _ _) (int _ _) ?_
    filter_upwards [ae_mem_Ico_uniformRank, he.ae_mem hw, he.ae_mem hk, he'.ae_mem hw']
      with u hu h₁ h₂ h₃
    exact hc.left _ h₁ _ h₂ _ h₃ (by simp [l₁]) (by simp [l₂]) (by simp [l₃])
      (he.mono_sign hw hk (by omega) (by omega) (by omega) le hu)
  · rw [mean, mean]
    refine integral_mono_ae (int _ _) (int _ _) ?_
    filter_upwards [ae_mem_Ico_uniformRank, he.ae_mem hw, he'.ae_mem hw', he'.ae_mem hk']
      with u hu h₁ h₂ h₃
    exact hc.right _ h₁ _ h₂ _ h₃ (by simp [l₁]) (by simp [l₂]) (by simp [l₃])
      (he'.mono_sign hw' hk' (by omega) (by omega) (by omega) le hu)
  · rw [mean, mean, mean, mean, ← integral_add (int _ _) (int _ _),
      ← integral_add (int _ _) (int _ _)]
    refine integral_mono_ae ((int _ _).add (int _ _)) ((int _ _).add (int _ _)) ?_
    filter_upwards [ae_mem_Ico_uniformRank, he.ae_mem hw, he.ae_mem hk, he'.ae_mem hw',
      he'.ae_mem hk'] with u hu h₁ h₂ h₃ h₄
    exact hc.cross _ h₁ _ h₂ _ h₃ _ h₄ (by simp [l₁]) (by simp [l₂]) (by simp [l₃])
      (by simp [l₄]) (he.mono w hw k hk (by omega) (by omega) (by omega) le u hu)
      (he'.mono w' hw' k' hk' (by omega) (by omega) (by omega) le' u hu)

private theorem RankedRun.pairLow_succ_eq (he : RankedRun Q W q N S D e)
    (he' : RankedRun Q' W' q N S' D' e') {c : List V → List V → ℝ} {n L : ℕ}
    (hc : RankCost W W' S S' D D' (L + 1) (pairLow Q Q' c n)) {w w' : List V} (hw : w ∈ W)
    (hw' : w' ∈ W') (len : w.length = L) (len' : w'.length = L) (hq : q ≤ L + 1) (hN : L < N) :
    pairLow Q Q' c (n + 1) w w' = ∑ b, ∑ b', sharedNoiseTable uniformRank (e w) (e' w') b b' *
      pairLow Q Q' c n (w ++ [b]) (w' ++ [b']) := by
  obtain ⟨fibres, p, hp, law⟩ := he.answers w
  obtain ⟨fibres', r, hr, law'⟩ := he'.answers w'
  have shared := law.isCoupling law' fibres fibres'
  have prob : ∀ p ∈ Q w, IsProbVec p := fun p hp => by
    obtain ⟨d, fibres, law, -⟩ := he.most w hw (by omega) (by omega) p hp
    exact law.isProbVec fibres
  refine le_antisymm (pairLow_succ_le prob hp hr shared c n)
    (le_csInf ⟨_, p, hp, r, hr, _, shared, rfl⟩ ?_)
  rintro _ ⟨p', hp', r', hr', J, hJ, rfl⟩
  exact he.mean_le he' hc hw hw' len len' hq hN hp' hr' hJ

/-- **One rule for all pairs of histories.** Let the question about two complete runs of `N` tokens
fall when `D` rises for the first run and when `D'` rises for the second, and let it have
decreasing differences in the scores `S` and `S'`. Then the ranked answers of the two runs attain
the lower end of the recursion at every pair of histories of equal length at least `q - 1`, for
every number of tokens left. -/
theorem RankedRun.pairLow_eq (he : RankedRun Q W q N S D e) (he' : RankedRun Q' W' q N S' D' e')
    {c : List V → List V → ℝ} (hc : RankCost W W' S S' D D' N c) {n : ℕ} {w w' : List V}
    (hw : w ∈ W) (hw' : w' ∈ W') (len : w.length + (n + 1) = N) (len' : w'.length + (n + 1) = N)
    (hq : q ≤ w.length + 1) :
    pairLow Q Q' c (n + 1) w w' = ∑ b, ∑ b', sharedNoiseTable uniformRank (e w) (e' w') b b' *
      pairLow Q Q' c n (w ++ [b]) (w' ++ [b']) := by
  have costs : ∀ n L, L + n = N → q ≤ L → RankCost W W' S S' D D' L (pairLow Q Q' c n) := by
    intro n
    induction n with
    | zero =>
      intro L hL _
      obtain rfl : L = N := hL
      exact hc
    | succ n ih =>
      intro L hL hq
      have next := ih (L + 1) (by omega) (by omega)
      exact (next.step he he' hq (by omega)).congr fun w hw w' hw' l₁ l₂ =>
        he.pairLow_succ_eq he' next hw hw' l₁ l₂ (by omega) (by omega)
  exact he.pairLow_succ_eq he' (costs n (w.length + 1) (by omega) hq) hw hw' rfl (by omega) hq
    (by omega)

end Runs

/-! ### Steps that may draw from a part of their law -/

section Ordered

variable {κ κ' : List V → V → ℝ} {α α' : ℕ → ℝ} {W W' : Set (List V)} {q N : ℕ}
  {A : List V → ℝ}

/-- **A better history stays better.** Take two histories in `W` of equal length, at least `q` and
less than `N`. If the second has at least the score of the first, then for every level `z` the next
token leads to a score of at least `z` at least as often after the second as after the first. The
next token after `w` has the law `κ w`. -/
def OrderedBy (κ : List V → V → ℝ) (A : List V → ℝ) (W : Set (List V)) (q N : ℕ) : Prop :=
  ∀ w ∈ W, ∀ k ∈ W, w.length = k.length → q ≤ w.length → w.length < N → A w ≤ A k → ∀ z,
    eventMass (κ w) {b | z ≤ A (w ++ [b])} ≤ eventMass (κ k) {b | z ≤ A (k ++ [b])}

/-- The order is the same for the negative score. -/
theorem OrderedBy.neg (hκ : ∀ w, IsProbVec (κ w)) (h : OrderedBy κ A W q N) :
    OrderedBy κ (fun w => -A w) W q N := fun w hw k hk len hq hN le =>
  tails_neg (hκ k) (hκ w) (h k hk w hw len.symm (len ▸ hq) (len ▸ hN) (neg_le_neg_iff.mp le))

/-- Answers that list the tokens by the score `A` of the next history and read the numbers from
`s` to `s + α` are ranked answers of a run whose steps draw from parts of mass `α`. -/
private theorem rankedRun_of_parts {d : List V → ℝ → V}
    (hd : ∀ w, Ranks (fun b => A (w ++ [b])) (κ w) (d w)) (pos : ∀ n, 0 < α n) {s : ℕ → ℝ}
    (hs : ∀ n, 0 ≤ s n) (hs' : ∀ n, s n + α n ≤ 1)
    (closed : ∀ w ∈ W, ∀ b, κ w b ≠ 0 → w ++ [b] ∈ W) (order : OrderedBy κ A W q N)
    {D : List V → ℝ} (sign : D = A ∨ D = fun w => -A w)
    (most : ∀ w, ∀ r ∈ rowEnvelope (κ w) (α w.length), ∀ d', Ranks (fun b => A (w ++ [b])) r d' →
      ∀ u ∈ Ico (0 : ℝ) 1, D (w ++ [d' u]) ≤ D (w ++ [d w (s w.length + α w.length * u)])) :
    RankedRun (fun w => rowEnvelope (κ w) (α w.length)) W q N A D
      fun w u => d w (s w.length + α w.length * u) := by
  have inside (n : ℕ) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) : s n + α n * u ∈ Ico (0 : ℝ) 1 := by
    have h₁ := mul_nonneg (pos n).le hu.1
    have h₂ := mul_lt_mul_of_pos_left hu.2 (pos n)
    have h₃ := hs n
    have h₄ := hs' n
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun w => exists_part_of_answer (hd w).fibres (hd w).law (pos _) (hs _) (hs' _),
    fun w hw p hp b hb => closed w hw b fun zero => hb ?_, sign, fun w _ _ _ u hu v hv le => ?_,
    fun w _ _ _ p hp => ?_, fun w hw k hk len hq hN le u hu => ?_⟩
  · have h := hp.1 b
    rw [zero, zero_div] at h
    exact le_antisymm h.2 h.1
  · exact (hd w).anti (inside _ hu) (inside _ hv)
      (by linarith [mul_le_mul_of_nonneg_left le (pos w.length).le])
  · obtain ⟨d', hd'⟩ := exists_ranks (p := p) ⟨fun b => (hp.1 b).1, hp.2⟩ fun b => A (w ++ [b])
    exact ⟨d', hd'.fibres, hd'.law, hd'.anti, most w p hp d' hd'⟩
  · simp only [← len]
    exact (hd w).le_of_tails (hd k) (order w hw k hk len hq hN le) (inside _ hu)

/-- **The best part.** Every step may draw from any part of its law `κ w` of mass `α`. If a better
history stays better, then some ranked answers draw from the part with the highest scores. -/
theorem exists_rankedRun_best (hκ : ∀ w, IsProbVec (κ w)) (pos : ∀ n, 0 < α n)
    (le : ∀ n, α n ≤ 1) (closed : ∀ w ∈ W, ∀ b, κ w b ≠ 0 → w ++ [b] ∈ W)
    (order : OrderedBy κ A W q N) :
    ∃ e, RankedRun (fun w => rowEnvelope (κ w) (α w.length)) W q N A A e := by
  choose d hd using fun w => exists_ranks (hκ w) fun b => A (w ++ [b])
  refine ⟨_, rankedRun_of_parts hd pos (s := fun _ => 0) (fun _ => le_rfl)
    (fun n => by rw [zero_add]; exact le n) closed order (.inl rfl) fun w r hr d' hd' u hu => ?_⟩
  have big := ((hd'.reach u hu _).mp le_rfl).trans_le (eventMass_le_div_of_mem_rowEnvelope hr _)
  rw [lt_div_iff₀ (pos _)] at big
  have small := mul_lt_mul_of_pos_left hu.2 (pos w.length)
  refine ((hd w).reach _ ⟨?_, ?_⟩ _).mpr ?_
  · have := mul_nonneg (pos w.length).le hu.1
    linarith
  · have := le w.length
    linarith
  · linarith

/-- **The worst part.** Every step may draw from any part of its law `κ w` of mass `α`. If a better
history stays better, then some ranked answers draw from the part with the lowest scores. -/
theorem exists_rankedRun_worst (hκ : ∀ w, IsProbVec (κ w)) (pos : ∀ n, 0 < α n)
    (le : ∀ n, α n ≤ 1) (closed : ∀ w ∈ W, ∀ b, κ w b ≠ 0 → w ++ [b] ∈ W)
    (order : OrderedBy κ A W q N) :
    ∃ e, RankedRun (fun w => rowEnvelope (κ w) (α w.length)) W q N A (fun w => -A w) e := by
  choose d hd using fun w => exists_ranks (hκ w) fun b => A (w ++ [b])
  refine ⟨_, rankedRun_of_parts hd pos (s := fun n => 1 - α n) (fun n => sub_nonneg.mpr (le n))
    (fun n => by rw [sub_add_cancel]) closed order (.inr rfl) fun w r hr d' hd' u hu => ?_⟩
  have small := mul_lt_mul_of_pos_left hu.2 (pos w.length)
  have here : 1 - α w.length + α w.length * u ∈ Ico (0 : ℝ) 1 := by
    have h₁ := mul_nonneg (pos w.length).le hu.1
    have h₂ := le w.length
    exact ⟨by linarith, by linarith⟩
  have reached := ((hd w).reach _ here _).mp le_rfl
  refine neg_le_neg ((hd'.reach u hu _).mpr ?_)
  -- the chance of missing the level is at most the chance for the full law, divided by `α`
  have missed := eventMass_le_div_of_mem_rowEnvelope hr
    {b | A (w ++ [d w (1 - α w.length + α w.length * u)]) ≤ A (w ++ [b])}ᶜ
  rw [eventMass_compl_eq (p := r) ⟨fun b => (hr.1 b).1, hr.2⟩, eventMass_compl_eq (hκ w),
    le_div_iff₀ (pos _)] at missed
  by_contra far
  have := mul_le_mul_of_nonneg_right (not_lt.mp far) (pos w.length).le
  nlinarith

/-- **The first run fails and the second succeeds.** Two runs of `N` tokens draw from parts of
their laws, and in each of them a better history stays better, from length `q` on. The score is
the outcome when the run is complete. Then for each end of the recursion there are answers for the
first run and answers for the second that read one uniform number and attain this end at every pair
of histories of equal length at least `q - 1`. -/
theorem exists_ranking_of_orderedBy (hκ : ∀ w, IsProbVec (κ w)) (hκ' : ∀ w, IsProbVec (κ' w))
    (pos : ∀ n, 0 < α n) (pos' : ∀ n, 0 < α' n) (le : ∀ n, α n ≤ 1) (le' : ∀ n, α' n ≤ 1)
    {Q Q' : List V → Set (V → ℝ)} (hQ : ∀ w, Q w = rowEnvelope (κ w) (α w.length))
    (hQ' : ∀ w, Q' w = rowEnvelope (κ' w) (α' w.length))
    (closed : ∀ w ∈ W, ∀ b, κ w b ≠ 0 → w ++ [b] ∈ W)
    (closed' : ∀ w ∈ W', ∀ b, κ' w b ≠ 0 → w ++ [b] ∈ W') {g : List V → ℝ}
    (hg : ∀ h, g h ∈ Icc (0 : ℝ) 1) (last : ∀ w : List V, w.length = N → A w = g w)
    (order : OrderedBy κ A W q N) (order' : OrderedBy κ' A W' q N) :
    (∃ e e' : List V → ℝ → V, AnswersFrom Q e ∧ AnswersFrom Q' e' ∧
      ∀ n, ∀ w ∈ W, ∀ w' ∈ W', w.length + (n + 1) = N → w'.length + (n + 1) = N →
        q ≤ w.length + 1 → pairLow Q Q' (rescues g) (n + 1) w w' =
          ∑ b, ∑ b', sharedNoiseTable uniformRank (e w) (e' w') b b' *
            pairLow Q Q' (rescues g) n (w ++ [b]) (w' ++ [b'])) ∧
    ∃ e e' : List V → ℝ → V, AnswersFrom Q e ∧ AnswersFrom Q' e' ∧
      ∀ n, ∀ w ∈ W, ∀ w' ∈ W', w.length + (n + 1) = N → w'.length + (n + 1) = N →
        q ≤ w.length + 1 → pairHigh Q Q' (rescues g) (n + 1) w w' =
          ∑ b, ∑ b', sharedNoiseTable uniformRank (e w) (e' w') b b' *
            pairHigh Q Q' (rescues g) n (w ++ [b]) (w' ++ [b']) := by
  obtain rfl := funext hQ
  obtain rfl := funext hQ'
  constructor
  · obtain ⟨e, he⟩ := exists_rankedRun_best hκ pos le closed order
    obtain ⟨e', he'⟩ := exists_rankedRun_worst hκ' pos' le' closed' order'
    have cost : RankCost W W' A A A (fun w => -A w) N (rescues g) := by
      refine ⟨fun w _ k _ w' _ l₁ l₂ _ h => ?_, fun w _ w' _ k' _ _ l₂ l₃ h => ?_,
        fun w _ k _ w' _ k' _ l₁ l₂ l₃ l₄ h h' => ?_⟩
      · rw [last _ l₁, last _ l₂] at h
        exact mul_le_mul_of_nonneg_right (by linarith) (hg _).1
      · rw [neg_le_neg_iff, last _ l₂, last _ l₃] at h
        exact mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (hg _).2)
      · rw [last _ l₁, last _ l₂] at h
        rw [last _ l₃, last _ l₄] at h'
        simp only [rescues]
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')]
    exact ⟨e, e', he.answers, he'.answers, fun n w hw w' hw' len len' hq =>
      he.pairLow_eq he' cost hw hw' len len' hq⟩
  · obtain ⟨e, he⟩ := exists_rankedRun_best hκ pos le closed (order.neg hκ)
    obtain ⟨e', he'⟩ := exists_rankedRun_best hκ' pos' le' closed' order'
    have cost : RankCost W W' (fun w => -A w) A (fun w => -A w) A N
        fun h h' => -rescues g h h' := by
      refine ⟨fun w _ k _ w' _ l₁ l₂ _ h => ?_, fun w _ w' _ k' _ _ l₂ l₃ h => ?_,
        fun w _ k _ w' _ k' _ l₁ l₂ l₃ l₄ h h' => ?_⟩
      · rw [neg_le_neg_iff, last _ l₁, last _ l₂] at h
        exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (hg _).1)
      · rw [last _ l₂, last _ l₃] at h
        exact neg_le_neg (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (hg _).2))
      · rw [neg_le_neg_iff, last _ l₁, last _ l₂] at h
        rw [last _ l₃, last _ l₄] at h'
        simp only [rescues]
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')]
    refine ⟨e, e', he.answers, he'.answers, fun n w hw w' hw' len len' hq => ?_⟩
    simp only [pairHigh_eq_neg_pairLow, he.pairLow_eq he' cost hw hw' len len' hq, mul_neg,
      Finset.sum_neg_distrib]

end Ordered

end WhichStep.Replay
