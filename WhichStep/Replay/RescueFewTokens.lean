module

public import WhichStep.Replay.OrderedChances
public import WhichStep.Replay.RescueFewTokensChoices
public import WhichStep.Replay.UnlikelyTokens

/-! # Few tokens in the first two later steps

A run and its replay on the same noise start from two different histories. If few tokens are
possible at the first two later steps, the least and the greatest rescue probability are the best
values of an explicit number of linear programs of explicit size (`rescueFewTokens`). This holds
with five later tokens, and with more if the histories after each start are ordered from the fourth
later token on. The recursion over pairs of histories alone need not give these ends.

*Why.* Fix the laws of the answers at the third step. Then the mean is linear in the joint law of
the second tokens after each pair of first tokens, and so an extreme law is best. For fixed second
steps it is linear in the joint law of the first tokens, so an extreme law is best there too. The
pairs of tokens that an extreme joint law uses have no cycles. Because of this every choice of
second steps comes from one law on tables of answers, and the pairs of histories after two steps lie
in small groups that are arranged like a tree. So the third step is a linear program on laws of
small groups. From the fourth step on one rule for the noise is best for all pairs at once.

* `choiceMean`: the mean after three steps for a choice of the first two and a law of the third.
* `exists_extremeLaws_le`: some extreme choice is at least as good as given tables.
* `exists_tables_of_extremeLaws`: every extreme choice comes from tables.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open scoped Finset
open Basic.Probability (IsCoupling IsProbVec IsRowStochastic exists_coupling isProbVec_pushMass
  pushMass pushMass_comp)
open Basic.Sampling (sharedNoiseTable uniformRank)
open Basic.Sequence (TokenKernel)
open Basic.Compatibility (complete_star pairCostProgramExact pairMass pair_coupled
  rowPairMass_integral tablePolytope)
open Basic.Compatibility.ShortHorizon (realize_vertex)
open Basic.Coupling (exists_extreme_coupling_le mem_extremePoints_isCoupling_iff)

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V} {h h' : List V}

/-! ### The values of the linear programs -/

/-- **The mean after three steps.** The first two later steps are drawn by the choice `P`, and the
third one by the law `μ` on the answers to all histories after two more tokens. The number is the
mean of `w` after the third step. -/
def choiceMean (w : List V → List V → ℝ) (h h' : List V) (P : TwoStepLaws V)
    (μ : ((V × V) ⊕ (V × V) → V) → ℝ) : ℝ :=
  ∑ b, ∑ b', P.1 b b' * ∑ a, ∑ a', P.2 b b' a a' *
    ∑ d, ∑ d', pairMass μ (.inl (b, a)) (.inr (b', a')) d d' *
      w (h ++ [b] ++ [a] ++ [d]) (h' ++ [b'] ++ [a'] ++ [d'])

/-- The mean of the negative of `w` is the negative of the mean. -/
theorem choiceMean_neg (w : List V → List V → ℝ) (h h' : List V) (P : TwoStepLaws V)
    (μ : ((V × V) ⊕ (V × V) → V) → ℝ) :
    choiceMean (fun g g' => -w g g') h h' P μ = -choiceMean w h h' P μ := by
  simp only [choiceMean, mul_neg, Finset.sum_neg_distrib]

/-- The expected cost of the answers at the third step is the mean after three steps. -/
private theorem sum_thirdStepCost (w : List V → List V → ℝ) (h h' : List V) (P : TwoStepLaws V)
    (μ : ((V × V) ⊕ (V × V) → V) → ℝ) :
    ∑ x, μ x * ∑ i, ∑ j, thirdStepCost w h h' P i j (x i) (x j) = choiceMean w h h' P μ := by
  have swap : ∑ x, μ x * ∑ i, ∑ j, thirdStepCost w h h' P i j (x i) (x j) =
      ∑ i, ∑ j, ∑ d, ∑ d', pairMass μ i j d d' * thirdStepCost w h h' P i j d d' := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (rowPairMass_integral μ i j _).symm
  rw [swap]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, thirdStepCost, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero, zero_add, choiceMean]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ =>
    Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun d' _ => ?_
  ring

/-- **What the linear program computes.** If the groups fit the choice, the values of the linear
program are the means after three steps over all laws of the answers at the third step. -/
theorem mem_thirdStepProgram_values_iff (hK : IsRowStochastic K) {w : List V → List V → ℝ}
    {P : TwoStepLaws V} {G : HistoryGroups V} (fits : G.Fits P) {r : ℝ} :
    r ∈ (thirdStepProgram K w h h' P G).values ↔
      ∃ μ ∈ tablePolytope fun i => K (twoMore h h' i), choiceMean w h h' P μ = r := by
  have : Nonempty V := (hK h).nonempty
  have covered (i j : (V × V) ⊕ (V × V)) (ne : thirdStepCost w h h' P i j ≠ 0) :
      ∃ k < G.count, i ∈ G.group k ∧ j ∈ G.group k := by
    rcases i with ⟨b, a⟩ | ⟨b, a⟩ <;> rcases j with ⟨b', a'⟩ | ⟨b', a'⟩
    · exact absurd rfl ne
    · refine fits.covered b b' a a' (fun zero => ne ?_) fun zero => ne ?_ <;>
        · funext d d'
          simp [thirdStepCost, zero]
    · exact absurd rfl ne
    · exact absurd rfl ne
  rw [thirdStepProgram, pairCostProgramExact (rows := fun i => K (twoMore h h' i))
    (fun i => hK _) fits.running covered]
  constructor
  · rintro ⟨μ, prob, rows, rfl⟩
    exact ⟨μ, ⟨prob.nonneg, prob.sum_eq_one, fun i => congrFun (rows i)⟩,
      (sum_thirdStepCost w h h' P μ).symm⟩
  · rintro ⟨μ, hμ, rfl⟩
    exact ⟨μ, ⟨hμ.1, hμ.2.1⟩, fun i => funext (hμ.2.2 i), sum_thirdStepCost w h h' P μ⟩

/-! ### Tables and choices -/

/-- The histories after two more tokens as vectors of tokens. -/
private def twoMoreVector (len : h.length = h'.length) (i : (V × V) ⊕ (V × V)) :
    List.Vector V (h.length + 2) :=
  ⟨twoMore h h' i, by rcases i with ⟨b, a⟩ | ⟨b, a⟩ <;> simp [twoMore, len]⟩

omit [Fintype V] [DecidableEq V] in
/-- Different continuations of the two histories are different. -/
private theorem twoMoreVector_injective (len : h.length = h'.length) (ne : h ≠ h') :
    Function.Injective (twoMoreVector len) := by
  intro i j eq
  have same : twoMore h h' i = twoMore h h' j := congrArg Subtype.val eq
  rcases i with ⟨b, a⟩ | ⟨b, a⟩ <;> rcases j with ⟨b', a'⟩ | ⟨b', a'⟩ <;>
    simp only [twoMore] at same
  · simpa using same
  · exact (ne (List.append_inj_left' (List.append_inj_left' same rfl) rfl)).elim
  · exact (ne (List.append_inj_left' (List.append_inj_left' same rfl) rfl).symm).elim
  · simpa using same

/-- For tables with the kernel the mean is monotone in the question. -/
theorem HasKernel.tableMean_mono {M : AnswerTables V} (hM : HasKernel K M)
    {c d : List V → List V → ℝ} (le : ∀ w w', w.length = w'.length → c w w' ≤ d w w') (m : ℕ)
    {w w' : List V} (len : w.length = w'.length) :
    tableMean M c m w w' ≤ tableMean M d m w w' := by
  induction m generalizing w w' with
  | zero =>
    rw [tableMean_zero, tableMean_zero]
    exact le w w' len
  | succ m ih =>
    rw [tableMean_succ, tableMean_succ]
    exact Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun b' _ =>
      mul_le_mul_of_nonneg_left (ih (by simp [len])) ((hM.isCoupling len).nonneg b b')

/-- **Some extreme choice is at least as good.** For tables with the kernel `K` there are an extreme
choice for the first two steps and a law of the answers at the third step with a mean that is at
most the mean under the tables. -/
theorem exists_extremeLaws_le (hK : IsRowStochastic K) (len : h.length = h'.length)
    {M : AnswerTables V} (hM : HasKernel K M) (w : List V → List V → ℝ) :
    ∃ P ∈ extremeLaws K h h', ∃ μ ∈ tablePolytope fun i => K (twoMore h h' i),
      choiceMean w h h' P μ ≤ tableMean M w 3 h h' := by
  -- the answers to the histories after two more tokens
  let μ : ((V × V) ⊕ (V × V) → V) → ℝ :=
    pushMass (fun x i => x (twoMoreVector len i)) (M (h.length + 2))
  have prob : IsProbVec (M (h.length + 2)) := ⟨(hM _).1, (hM _).2.1⟩
  have hμ : μ ∈ tablePolytope fun i => K (twoMore h h' i) := by
    have law := isProbVec_pushMass (fun x i => x (twoMoreVector len i)) prob
    refine ⟨law.nonneg, law.sum_eq_one, fun i a => ?_⟩
    rw [pushMass_comp]
    exact (hM _).2.2 (twoMoreVector len i) a
  have third (b b' a a' : V) : pairMass μ (.inl (b, a)) (.inr (b', a')) =
      tablePair M (h ++ [b] ++ [a]) (h' ++ [b'] ++ [a']) := by
    refine Eq.trans ?_ (tablePair_apply M (twoMoreVector len (.inl (b, a)))
      (twoMoreVector len (.inr (b', a')))).symm
    funext d d'
    rw [pairMass, pushMass_comp]
    rfl
  -- the best extreme law after each pair of first tokens, and then for the first tokens
  let c₃ (b b' a a' : V) : ℝ := ∑ d, ∑ d', pairMass μ (.inl (b, a)) (.inr (b', a')) d d' *
    w (h ++ [b] ++ [a] ++ [d]) (h' ++ [b'] ++ [a'] ++ [d'])
  choose L hL second using fun b b' => exists_extreme_coupling_le (hK (h ++ [b])).sum_eq_one
    (hM.isCoupling (show (h ++ [b]).length = (h' ++ [b']).length by simp [len])) (c₃ b b')
  obtain ⟨J, hJ, first⟩ := exists_extreme_coupling_le (hK h).sum_eq_one (hM.isCoupling len)
    fun b b' => ∑ a, ∑ a', L b b' a a' * c₃ b b' a a'
  refine ⟨(J, fun b b' => if J b b' = 0 then 0 else L b b'), ⟨hJ, fun b b' => ⟨fun zero => ?_,
    fun ne => ?_⟩⟩, μ, hμ, ?_⟩
  · exact ite_eq_left zero
  · simp only [ite_eq_right ne]
    exact hL b b'
  calc choiceMean w h h' (J, fun b b' => if J b b' = 0 then 0 else L b b') μ
      = ∑ b, ∑ b', J b b' * ∑ a, ∑ a', L b b' a a' * c₃ b b' a a' := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
        by_cases zero : J b b' = 0
        · simp [zero]
        · simp only [ite_eq_right zero, c₃]
    _ ≤ ∑ b, ∑ b', tablePair M h h' b b' * ∑ a, ∑ a', L b b' a a' * c₃ b b' a a' := first
    _ ≤ ∑ b, ∑ b', tablePair M h h' b b' *
          ∑ a, ∑ a', tablePair M (h ++ [b]) (h' ++ [b']) a a' * c₃ b b' a a' :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun b' _ =>
          mul_le_mul_of_nonneg_left (second b b') ((hM.isCoupling len).nonneg b b')
    _ = tableMean M w 3 h h' := by
        simp only [tableMean_succ, tableMean_zero, c₃, third]

/-- **Every extreme choice comes from tables.** For an extreme choice for the first two steps and
a law of the answers at the third step some tables with the kernel `K` have the same means. -/
theorem exists_tables_of_extremeLaws (hK : IsRowStochastic K) (len : h.length = h'.length)
    (ne : h ≠ h') {P : TwoStepLaws V} (hP : P ∈ extremeLaws K h h')
    {μ : ((V × V) ⊕ (V × V) → V) → ℝ} (hμ : μ ∈ tablePolytope fun i => K (twoMore h h' i)) :
    ∃ M : AnswerTables V, HasKernel K M ∧ ∀ w, tableMean M w 3 h h' = choiceMean w h h' P μ := by
  obtain ⟨N, hN⟩ := exists_hasKernel hK
  obtain ⟨extreme, next⟩ := hP
  have coupled : IsCoupling (K h) (K h') P.1 := extreme.1
  -- the first step draws the two first tokens from the first part of the choice
  obtain ⟨m₁, hm₁, pair₁⟩ := complete_star (fun g : List.Vector V h.length => K g.1)
    (fun g => hK g.1) ⟨h, rfl⟩ {⟨h', len.symm⟩}
    (fun mem => ne (congrArg Subtype.val (Finset.mem_singleton.mp mem))) (fun _ => P.1)
    (fun j hj => by rw [Finset.mem_singleton.mp hj]; exact coupled)
  replace pair₁ := pair₁ _ (Finset.mem_singleton_self _)
  -- one law of answers to all histories after one more token has the joint laws of the second part
  let k : V ⊕ V → V → ℝ := Sum.elim (fun b => K (h ++ [b])) fun b' => K (h' ++ [b'])
  have hk : IsRowStochastic k := by rintro (b | b') <;> exact hK _
  choose D hD using fun s : V × V => exists_coupling (hK (h ++ [s.1])).nonneg
    (hK (h' ++ [s.2])).nonneg
    ((hK (h ++ [s.1])).sum_eq_one.trans (hK (h' ++ [s.2])).sum_eq_one.symm)
  let L (s : V × V) : V → V → ℝ := if P.1 s.1 s.2 = 0 then D s else P.2 s.1 s.2
  have hL (s : V × V) : IsCoupling (k (.inl s.1)) (k (.inr s.2)) (L s) := by
    simp only [L]
    split
    · exact hD s
    · exact ((next s.1 s.2).2 ‹_›).1
  obtain ⟨J, hJ, m₂, hm₂, path⟩ := realize_vertex (K h) (K h') k (hK h).sum_eq_one hk L hL
    ((mem_extremePoints_isCoupling_iff (hK h).sum_eq_one).mp extreme)
  have pair₂ {b b' : V} (used : P.1 b b' ≠ 0) :
      pairMass m₂ (.inl b) (.inr b') = P.2 b b' := by
    have drawn : IsCoupling (k (.inl b)) (k (.inr b')) (pairMass m₂ (.inl b) (.inr b')) :=
      pair_coupled hm₂ _ _
    have here (a a' : V) : P.1 b b' * P.2 b b' a a' =
        J (b, b') * pairMass m₂ (.inl b) (.inr b') a a' := by
      have := path (b, b') a a'
      simp only [L, ite_eq_right used] at this
      exact this
    have total {q r : V → ℝ} (hq : IsProbVec q) {F : V → V → ℝ} (hF : IsCoupling q r F) :
        ∑ a, ∑ a', F a a' = 1 :=
      (Finset.sum_congr rfl fun a _ => hF.row a).trans hq.sum_eq_one
    have weight : P.1 b b' = J (b, b') := by
      have sums : P.1 b b' * ∑ a, ∑ a', P.2 b b' a a' =
          J (b, b') * ∑ a, ∑ a', pairMass m₂ (.inl b) (.inr b') a a' := by
        simp only [Finset.mul_sum, here]
      rwa [total (hK (h ++ [b])) ((next b b').2 used).1, total (hK (h ++ [b])) drawn, mul_one,
        mul_one] at sums
    funext a a'
    refine mul_left_cancel₀ used ?_
    rw [here, weight]
  let e : V ⊕ V → List.Vector V (h.length + 1) :=
    Sum.elim (fun b => ⟨h ++ [b], by simp⟩) fun b' => ⟨h' ++ [b'], by simp [len]⟩
  have he : Function.Injective e := by
    rintro (b | b) (a | a) eq
    · have same : h ++ [b] = h ++ [a] := congrArg Subtype.val eq
      simpa using same
    · exact (ne (List.append_inj_left' (congrArg Subtype.val eq) rfl)).elim
    · exact (ne (List.append_inj_left' (congrArg Subtype.val eq) rfl).symm).elim
    · have same : h' ++ [b] = h' ++ [a] := congrArg Subtype.val eq
      simpa using same
  have rows : k = fun a => K (e a).1 := by
    funext a
    rcases a with b | b' <;> rfl
  rw [rows] at hm₂
  obtain ⟨M₂, hM₂, listed₂⟩ := exists_table_extension
    (p := fun g : List.Vector V (h.length + 1) => K g.1) (fun g => hK g.1) he hm₂
  -- the third step answers the histories after two more tokens from `μ`
  obtain ⟨M₃, hM₃, listed₃⟩ := exists_table_extension
    (p := fun g : List.Vector V (h.length + 2) => K g.1) (fun g => hK g.1)
    (twoMoreVector_injective len ne) (m := μ) hμ
  let M := Function.update (Function.update (Function.update N h.length m₁) (h.length + 1) M₂)
    (h.length + 2) M₃
  have hM : HasKernel K M := ((hN.update hm₁).update hM₂).update hM₃
  have step₁ : tablePair M h h' = P.1 := by
    have first : M h.length = m₁ := by
      simp only [M]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
    rw [tablePair_apply M ⟨h, rfl⟩ ⟨h', len.symm⟩, first, pair₁]
  have step₂ {b b' : V} (used : P.1 b b' ≠ 0) :
      tablePair M (h ++ [b]) (h' ++ [b']) = P.2 b b' := by
    have second : M (h.length + 1) = M₂ := by
      simp only [M]
      rw [Function.update_of_ne (by omega), Function.update_self]
    refine (tablePair_apply M (e (.inl b)) (e (.inr b'))).trans ?_
    rw [second, ← pair₂ used, ← listed₂]
    funext a a'
    simp only [pairMass]
    rw [pushMass_comp]
    rfl
  have step₃ (b b' a a' : V) : tablePair M (h ++ [b] ++ [a]) (h' ++ [b'] ++ [a']) =
      pairMass μ (.inl (b, a)) (.inr (b', a')) := by
    have third : M (h.length + 2) = M₃ := Function.update_self _ _ _
    refine (tablePair_apply M (twoMoreVector len (.inl (b, a)))
      (twoMoreVector len (.inr (b', a')))).trans ?_
    rw [third, ← listed₃]
    funext d d'
    simp only [pairMass]
    rw [pushMass_comp]
    rfl
  refine ⟨M, hM, fun w => ?_⟩
  simp only [tableMean_succ, tableMean_zero, step₁, step₃, choiceMean]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
  by_cases zero : P.1 b b' = 0
  · rw [zero, zero_mul, zero_mul]
  · rw [step₂ zero]

/-! ### The later steps -/

/-- **The later steps attain the recursion.** Suppose that `v` is one end of the recursion and that
ranked answers attain it at all pairs of histories after three more tokens. Then every mean of
`v j` after three steps is a mean of the question after `3 + j` steps. -/
private theorem exists_tables_continued (hK : IsRowStochastic K) (len : h.length = h'.length)
    (ne : h ≠ h') {v : ℕ → List V → List V → ℝ} {j : ℕ}
    (ranked : ∃ e e' : List V → ℝ → V, AnswersFrom (fun h => {K h}) e ∧
      AnswersFrom (fun h => {K h}) e' ∧ ∀ n < j, ∀ w w', Reaches K h w → Reaches K h' w' →
        w.length + (n + 1) = h.length + 3 + j → w'.length + (n + 1) = h.length + 3 + j →
          v (n + 1) w w' = ∑ b, ∑ b', sharedNoiseTable uniformRank (e w) (e' w') b b' *
            v n (w ++ [b]) (w' ++ [b'])) {M : AnswerTables V} (hM : HasKernel K M) :
    ∃ N : AnswerTables V, HasKernel K N ∧
      tableMean N (v 0) (3 + j) h h' = tableMean M (v j) 3 h h' := by
  let v' (n : ℕ) : List V → List V → ℝ :=
    if n ≤ j then v n else fun _ _ => tableMean M (v j) 3 h h'
  have early {n : ℕ} (hn : n ≤ j) : v' n = v n := ite_eq_left hn
  have last : v' (3 + j) = fun _ _ => tableMean M (v j) 3 h h' := ite_eq_right (by omega)
  obtain ⟨e, e', he, he', step⟩ := ranked
  obtain ⟨N, hN, eq⟩ := exists_tables_of_ranked_steps hK (v := v') (k := 3) (j := j) len ne
    ⟨M, hM, by rw [early le_rfl, last]⟩
    ⟨e, e', he, he', fun n hn w w' hw hw' l l' => by
      rw [early (show n + 1 ≤ j from hn), early hn.le]
      exact step n hn w w' hw hw' l l'⟩
  rw [early (Nat.zero_le j), last] at eq
  exact ⟨N, hN, eq⟩

/-! ### The two ends of the range -/

/-- **Few tokens in the first two later steps.** The least and the greatest rescue probability are
the best values of at most `n₁ ^ (2 n₁) * n₂ ^ (4 n₁ n₂)` linear programs of explicit size. -/
theorem rescueFewTokens : RescueFewTokens.{u} := by
  intro V _ _ K hK g hg h h' len ne j order n₁ n₂ left₁ right₁ left₂ right₂
  refine ⟨ncard_extremeLaws_le hK left₁ right₁ left₂ right₂,
    fun P hP => exists_groups_fit hK left₁ right₁ left₂ right₂ hP, ?_⟩
  obtain ⟨low, high, le, values⟩ := exists_pairValues_eq_Icc hK (rescues g) (3 + j) len
  refine ⟨low, high, le, values, fun G fits => ?_⟩
  -- one rule for the noise is best at all pairs of histories after three more tokens
  have ordered (w : List V) (hw : j ≤ 2 ∨
      OrderedChances K g (h.length + (3 + j)) {k | Reaches K w k} (h.length + 4)) :
      OrderedChances K g (h.length + (3 + j)) {k | Reaches K w k} (h.length + 4) :=
    hw.elim (fun short => orderedChances_last hK hg (by omega) _) id
  have rows (w : List V) := (rowEnvelope_one (hK w)).symm
  obtain ⟨⟨e, e', he, he', lower⟩, d, d', hd, hd', upper⟩ := exists_ranking_of_orderedBy
    (α := fun _ => 1) (α' := fun _ => 1) hK hK (fun _ => one_pos) (fun _ => one_pos)
    (fun _ => le_rfl) (fun _ => le_rfl) rows rows
    (fun w (hw : Reaches K h w) b hb => hw.next_of_ne_zero hK hb)
    (fun w (hw : Reaches K h' w) b hb => hw.next_of_ne_zero hK hb)
    (fun w => by rcases hg w with e | e <;> rw [e] <;> norm_num)
    (fun w hw => chance_of_length_eq hw)
    (orderedChances_iff.mp (ordered h (order.imp_right And.left)))
    (orderedChances_iff.mp (ordered h' (order.imp_right And.right)))
  let lo := pairLow (fun g => {K g}) (fun g => {K g}) (rescues g)
  let hi := pairHigh (fun g => {K g}) (fun g => {K g}) (rescues g)
  have attained {v : ℕ → List V → List V → ℝ} (hv : v = lo ∨ v = hi) {M : AnswerTables V}
      (hM : HasKernel K M) : tableMean M (v j) 3 h h' ∈ Icc low high := by
    have goal : ∃ N : AnswerTables V, HasKernel K N ∧
        tableMean N (v 0) (3 + j) h h' = tableMean M (v j) 3 h h' := by
      rcases hv with rfl | rfl
      · exact exists_tables_continued hK len ne ⟨e, e', he, he', fun n hn w w' hw hw' l l' =>
          lower n w hw w' hw' (by omega) (by omega) (by omega)⟩ hM
      · exact exists_tables_continued hK len ne ⟨d, d', hd, hd', fun n hn w w' hw hw' l l' =>
          upper n w hw w' hw' (by omega) (by omega) (by omega)⟩ hM
    obtain ⟨N, hN, eq⟩ := goal
    have start : v 0 = rescues g := by rcases hv with rfl | rfl <;> rfl
    rw [start] at eq
    obtain ⟨U, space, μ, f, prob, sampler, mean⟩ :=
      exists_sampler_of_tableMean hK hN (h.length + (3 + j))
    rw [← eq, ← values]
    exact ⟨U, space, μ, f, prob, sampler, mean _ _ len le_rfl⟩
  -- the value of a program is a value of the rescue probability
  have inside {v : ℕ → List V → List V → ℝ} (hv : v = lo ∨ v = hi) {r : ℝ}
      (hr : r ∈ ⋃ P ∈ extremeLaws K h h', (thirdStepProgram K (v j) h h' P (G P)).values) :
      r ∈ Icc low high := by
    simp only [mem_iUnion] at hr
    obtain ⟨P, hP, hr⟩ := hr
    obtain ⟨μ, hμ, rfl⟩ := (mem_thirdStepProgram_values_iff hK (fits P hP)).mp hr
    obtain ⟨M, hM, eq⟩ := exists_tables_of_extremeLaws hK len ne hP hμ
    rw [← eq]
    exact attained hv hM
  have program {w : List V → List V → ℝ} {P : TwoStepLaws V} (hP : P ∈ extremeLaws K h h')
      {μ : ((V × V) ⊕ (V × V) → V) → ℝ} (hμ : μ ∈ tablePolytope fun i => K (twoMore h h' i)) :
      choiceMean w h h' P μ ∈
        ⋃ P ∈ extremeLaws K h h', (thirdStepProgram K w h h' P (G P)).values := by
    simp only [mem_iUnion]
    exact ⟨P, hP, (mem_thirdStepProgram_values_iff hK (fits P hP)).mpr ⟨μ, hμ, rfl⟩⟩
  -- tables for a value of the rescue probability
  have tables {r : ℝ} (hr : r ∈ Icc low high) : ∃ M : AnswerTables V, HasKernel K M ∧
      tableMean M (tableMean M (rescues g) j) 3 h h' = r := by
    rw [← values] at hr
    obtain ⟨U, _, μ, f, _, sampler, rfl⟩ := hr
    obtain ⟨M, hM, mean⟩ := exists_tables_of_sampler hK sampler
    exact ⟨M, hM, (tableMean_add _ _ _ _ _ _).symm.trans (mean _ _ len le_rfl)⟩
  constructor
  · obtain ⟨M, hM, eq⟩ := tables (left_mem_Icc.mpr le)
    obtain ⟨P, hP, μ, hμ, best⟩ := exists_extremeLaws_le hK len hM (lo j)
    have mono := hM.tableMean_mono (c := lo j) (d := tableMean M (rescues g) j)
      (fun w w' l => (hM.tableMean_mem_Icc hK _ j l).1) 3 len
    have mem := program (w := lo j) hP hμ
    have here := le_antisymm (best.trans (mono.trans eq.le)) (inside (v := lo) (.inl rfl) mem).1
    exact ⟨here ▸ mem, fun r hr => (inside (v := lo) (.inl rfl) hr).1⟩
  · obtain ⟨M, hM, eq⟩ := tables (right_mem_Icc.mpr le)
    obtain ⟨P, hP, μ, hμ, best⟩ := exists_extremeLaws_le hK len hM fun w w' => -hi j w w'
    rw [choiceMean_neg, tableMean_neg, neg_le_neg_iff] at best
    have mono := hM.tableMean_mono (c := tableMean M (rescues g) j) (d := hi j)
      (fun w w' l => (hM.tableMean_mem_Icc hK _ j l).2) 3 len
    have mem := program (w := hi j) hP hμ
    have here := le_antisymm (inside (v := hi) (.inr rfl) mem).2 (eq.ge.trans (mono.trans best))
    exact ⟨here ▸ mem, fun r hr => (inside (v := hi) (.inr rfl) hr).2⟩

end WhichStep.Replay
