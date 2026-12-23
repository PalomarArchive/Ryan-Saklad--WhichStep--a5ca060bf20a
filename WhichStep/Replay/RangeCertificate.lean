module

public import WhichStep.Replay.TwoChangesTables

/-! # Both ends of the exact range come from tables that can be written down

Two runs share their noise, and a question about them has a mean. The mean depends on the sampler.
There are two cases. In the first, two runs continue two histories of equal length (`pairValues`).
In the second, one run is replayed with two different changes, and the mean is given the run
(`pairBlameValues`). This file says how a sampler with the least mean, or with the greatest, can be
given by a short list of numbers.

What matters about a sampler is the law of its table of answers at each step (`AnswerTables`). There
are upper bounds for the probabilities of the answers in this table. In the first case they are the
probabilities of the kernel. In the second case they are divided by the probability that the token
of the run had at this step. So the possible laws of one table form a polytope. With the tables of
all other steps fixed, the mean is an affine function of the law of the table of one step
(`exists_tableMean_update_eq`). So one can go to a vertex of the polytope, one step after another
(`exists_extreme_tables`). A vertex has few atoms, and its weights have small denominators.

* `HasShortTables M D`: for an alphabet `V` the table of step `r` has at most `1 + |V| ^ (r + 1)`
  values, and their weights are multiples of `1 / (Δ j)` with `Δ ≤ (1 + |V| ^ (r + 1))!` and
  `j ≤ D`.
* `exists_least_certificate`, `exists_greatest_certificate`: one change. If all probabilities of the
  kernel are multiples of `1 / D`, then the least and the greatest mean are means under short
  tables.
* `exists_least_twoChanges_certificate`, `exists_greatest_twoChanges_certificate`: the same for two
  changes in one run.

The mean under given tables is computed one step after another on pairs of histories
(`tableMean_succ`). For a fixed number of steps all these numbers have a length that is a polynomial
in the size of the tables of the kernel. This is the finite part of a proof that it is a problem in
NP to decide whether some sampler reaches a given value. A machine that checks the tables is not
part of this file.
-/

@[expose] public section

namespace WhichStep.Replay

open Set
open scoped Finset Nat
open Basic.Probability (IsRowStochastic pushMass)
open Basic.Sequence (TokenKernel before)
open Basic.Compatibility (cappedPolytope capped_vertex_atom_bound capped_vertex_weights_eq_div
  isCompact_cappedPolytope pairMass)

universe u

/-! ### Going to a vertex, one step after another -/

/-- A linear function on a nonempty compact set has its least value at some extreme point. -/
private theorem exists_extreme_le {A : Type*} [Fintype A] {S : Set (A → ℝ)} (compact : IsCompact S)
    (nonempty : S.Nonempty) (L : (A → ℝ) →ₗ[ℝ] ℝ) :
    ∃ q ∈ S.extremePoints ℝ, ∀ p ∈ S, L q ≤ L p := by
  let l : (A → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (-L)
  have exposed : IsExposed ℝ S {y ∈ S | ∀ z ∈ S, l z ≤ l y} := fun _ => ⟨l, rfl⟩
  obtain ⟨a, ha, greatest⟩ := compact.exists_isMaxOn nonempty l.continuous.continuousOn
  obtain ⟨q, hq⟩ := (exposed.isCompact compact).extremePoints_nonempty ⟨a, ha, greatest⟩
  refine ⟨q, exposed.isExtreme.extremePoints_subset_extremePoints hq, fun p hp => ?_⟩
  have le : -L p ≤ -L q := hq.1.2 p hp
  linarith

variable {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}

/-- **One step enters in an affine way.** With the tables of all other steps fixed, the mean of a
question is a linear function of the law of the tables of step `r`, plus a constant. -/
theorem exists_tableMean_update_eq (M : AnswerTables V) (c : List V → List V → ℝ) (r m : ℕ)
    (h h' : List V) :
    ∃ (L : ((List.Vector V r → V) → ℝ) →ₗ[ℝ] ℝ) (k : ℝ),
      ∀ x, tableMean (Function.update M r x) c m h h' = L x + k := by
  induction m generalizing h h' with
  | zero => exact ⟨0, c h h', fun x => by simp⟩
  | succ m ih =>
    by_cases e : h.length = r
    · subst e
      have later (x : (List.Vector V h.length → V) → ℝ) (b b' : V) :
          tableMean (Function.update M h.length x) c m (h ++ [b]) (h' ++ [b']) =
            tableMean M c m (h ++ [b]) (h' ++ [b']) :=
        tableMean_congr c fun r hr _ => by
          rw [List.length_append, List.length_singleton] at hr
          exact Function.update_of_ne (by omega) _ _
      by_cases len : h'.length = h.length
      · have pair (x : (List.Vector V h.length → V) → ℝ) :
            tablePair (Function.update M h.length x) h h' = pairMass x ⟨h, rfl⟩ ⟨h', len⟩ := by
          have key := tablePair_apply (Function.update M h.length x)
            (⟨h, rfl⟩ : List.Vector V h.length) ⟨h', len⟩
          rwa [Function.update_self] at key
        refine ⟨{ toFun := fun x => ∑ b, ∑ b', pairMass x ⟨h, rfl⟩ ⟨h', len⟩ b b' *
                    tableMean M c m (h ++ [b]) (h' ++ [b'])
                  map_add' := fun x y => ?_
                  map_smul' := fun t x => ?_ }, 0, fun x => ?_⟩
        · simp only [← Finset.sum_add_distrib, ← add_mul]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
          congr 1
          simp only [pairMass, pushMass, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
        · simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum, ← mul_assoc]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
          congr 1
          simp only [pairMass, pushMass, Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
        · rw [tableMean_succ, add_zero, LinearMap.coe_mk, AddHom.coe_mk]
          simp only [pair, later]
      · refine ⟨0, 0, fun x => ?_⟩
        have none : tablePair (Function.update M h.length x) h h' = 0 := dite_eq_right len
        rw [tableMean_succ, none]
        simp
    · choose L k hL using fun b b' => ih (h ++ [b]) (h' ++ [b'])
      have pair (x : (List.Vector V r → V) → ℝ) :
          tablePair (Function.update M r x) h h' = tablePair M h h' := by
        unfold tablePair
        rw [Function.update_of_ne e]
      refine ⟨∑ b, ∑ b', tablePair M h h' b b' • L b b',
        ∑ b, ∑ b', tablePair M h h' b b' * k b b', fun x => ?_⟩
      rw [tableMean_succ]
      simp only [pair, hL, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib]

/-- **Extreme points are enough.** For the table of every step let a compact set of laws be given.
For every family of laws in these sets there is a family of extreme points of these sets, one for
each step, with a mean that is at most as large. -/
theorem exists_extreme_tables {Q : (r : ℕ) → Set ((List.Vector V r → V) → ℝ)}
    (compact : ∀ r, IsCompact (Q r)) (c : List V → List V → ℝ) (m : ℕ) (h h' : List V)
    {M : AnswerTables V} (hM : ∀ r, M r ∈ Q r) :
    ∃ N : AnswerTables V, (∀ r, N r ∈ (Q r).extremePoints ℝ) ∧
      tableMean N c m h h' ≤ tableMean M c m h h' := by
  choose v hv using fun r => (compact r).extremePoints_nonempty ⟨M r, hM r⟩
  have stage (s : Finset ℕ) : ∃ N : AnswerTables V, (∀ r, N r ∈ Q r) ∧
      (∀ r ∈ s, N r ∈ (Q r).extremePoints ℝ) ∧
        tableMean N c m h h' ≤ tableMean M c m h h' := by
    induction s using Finset.induction_on with
    | empty => exact ⟨M, hM, by simp, le_rfl⟩
    | @insert r s fresh ih =>
      obtain ⟨N, hN, vertices, le⟩ := ih
      obtain ⟨L, k, affine⟩ := exists_tableMean_update_eq N c r m h h'
      obtain ⟨q, hq, least⟩ := exists_extreme_le (compact r) ⟨N r, hN r⟩ L
      refine ⟨Function.update N r q, fun r' => ?_, fun r' hr' => ?_, le_trans ?_ le⟩
      · by_cases e : r' = r
        · subst e
          rw [Function.update_self]
          exact hq.1
        · rw [Function.update_of_ne e]
          exact hN r'
      · by_cases e : r' = r
        · subst e
          rwa [Function.update_self]
        · rw [Function.update_of_ne e]
          exact vertices r' (Finset.mem_of_mem_insert_of_ne hr' e)
      · calc tableMean (Function.update N r q) c m h h' = L q + k := affine q
          _ ≤ L (N r) + k := add_le_add_left (least _ (hN r)) k
          _ = tableMean N c m h h' := by rw [← affine, Function.update_eq_self]
  obtain ⟨N, -, vertices, le⟩ := stage (Finset.range (h.length + m))
  refine ⟨fun r => if r < h.length + m then N r else v r, fun r => ?_, le_trans (le_of_eq ?_) le⟩
  · by_cases hr : r < h.length + m
    · simp only [ite_eq_left hr]
      exact vertices r (Finset.mem_range.mpr hr)
    · simp only [ite_eq_right hr]
      exact hv r
  · exact tableMean_congr c fun r _ hr => ite_eq_left hr

/-! ### Short tables -/

/-- A family of tables is short for the number `D` if it has these two properties at every step `r`.
At most `1 + |V| ^ (r + 1)` tables have positive weight. And all weights are multiples of
`1 / (Δ j)` for two positive numbers `Δ` and `j`, where `Δ` is at most `(1 + |V| ^ (r + 1))!` and
`j` is at most `D`. -/
def HasShortTables (M : AnswerTables V) (D : ℕ) : Prop :=
  ∀ r, #{w | M r w ≠ 0} ≤ 1 + Fintype.card V ^ (r + 1) ∧
    ∃ Δ j : ℕ, 0 < Δ ∧ Δ ≤ (1 + Fintype.card V ^ (r + 1))! ∧ 0 < j ∧ j ≤ D ∧
      ∀ w, ∃ i : ℕ, M r w = i / (Δ * j)

variable {k : TokenKernel V} {D : ℕ}

/-- The laws of the table of step `r` in which every answer `b` to a history `h` has at most the
probability `k h b`. -/
private def tablesBelow (k : TokenKernel V) (r : ℕ) : Set ((List.Vector V r → V) → ℝ) :=
  cappedPolytope (fun w (d : List.Vector V r × V) => if w d.1 = d.2 then 1 else 0)
    fun d => k d.1.1 d.2

private theorem isBelow_iff {M : AnswerTables V} : IsBelow k M ↔ ∀ r, M r ∈ tablesBelow k r := by
  simp [IsBelow, tablesBelow, cappedPolytope, pushMass]

omit [DecidableEq V] in
private theorem card_answers_add_one (r : ℕ) :
    Fintype.card (List.Vector V r × V) + 1 = 1 + Fintype.card V ^ (r + 1) := by
  rw [Fintype.card_prod, card_vector, pow_succ, add_comm]

private theorem card_atoms_le {M : AnswerTables V} {r : ℕ}
    (vertex : M r ∈ (tablesBelow k r).extremePoints ℝ) :
    #{w | M r w ≠ 0} ≤ 1 + Fintype.card V ^ (r + 1) := by
  have atoms := capped_vertex_atom_bound vertex
  rw [card_answers_add_one] at atoms
  refine le_trans (le_of_eq ?_) atoms
  rw [Fintype.card_subtype]
  congr 1
  ext w
  have := vertex.1.1.nonneg w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ne => this.lt_of_ne' ne, fun lt => lt.ne'⟩

private theorem exists_weights_eq_div {M : AnswerTables V} {r j : ℕ} (posj : 0 < j)
    (multiples : ∀ h : List V, h.length = r → ∀ b, ∃ i : ℕ, k h b = i / j)
    (vertex : M r ∈ (tablesBelow k r).extremePoints ℝ) :
    ∃ Δ : ℕ, 0 < Δ ∧ Δ ≤ (1 + Fintype.card V ^ (r + 1))! ∧
      ∀ w, ∃ i : ℕ, M r w = i / (Δ * j) := by
  have key : ∃ Δ : ℕ, 0 < Δ ∧ Δ ≤ (Fintype.card (List.Vector V r × V) + 1)! ∧
      ∀ w, ∃ i : ℕ, M r w = i / (Δ * j) :=
    capped_vertex_weights_eq_div (fun w d => by split_ifs <;> simp) posj
      (fun d => multiples d.1.1 d.1.2 d.2) vertex
  rwa [card_answers_add_one] at key

/-- Vertices are short tables, if all bounds of one step have a common denominator that is at most
`D`. -/
private theorem hasShortTables_of_vertices
    (multiples : ∀ r, ∃ j : ℕ, 0 < j ∧ j ≤ D ∧
      ∀ h : List V, h.length = r → ∀ b, ∃ i : ℕ, k h b = i / j)
    {M : AnswerTables V} (vertices : ∀ r, M r ∈ (tablesBelow k r).extremePoints ℝ) :
    HasShortTables M D := by
  intro r
  obtain ⟨j, posj, le, multiples⟩ := multiples r
  obtain ⟨Δ, posΔ, leΔ, weights⟩ := exists_weights_eq_div posj multiples (vertices r)
  exact ⟨card_atoms_le (vertices r), Δ, j, posΔ, leΔ, posj, le, weights⟩

/-! ### Certificates -/

/-- **A certificate for the least mean below given bounds.** Take bounds `k` that leave room for a
law of answers after every history, and let all bounds of one step have a common denominator that is
at most `D`. The least mean of a question over all laws of answer tables below these bounds is its
mean under a family of short tables. -/
theorem exists_least_tableValues (nonneg : ∀ h b, 0 ≤ k h b) (mass : ∀ h, 1 ≤ ∑ b, k h b)
    (multiples : ∀ r, ∃ j : ℕ, 0 < j ∧ j ≤ D ∧
      ∀ h : List V, h.length = r → ∀ b, ∃ i : ℕ, k h b = i / j)
    (c : List V → List V → ℝ) (m : ℕ) (h h' : List V) :
    ∃ M : AnswerTables V, IsBelow k M ∧ HasShortTables M D ∧
      IsLeast (tableValues k c m h h') (tableMean M c m h h') := by
  obtain ⟨M₀, hM₀⟩ := exists_isBelow nonneg mass
  obtain ⟨_, ⟨N, hN, rfl⟩, least⟩ :=
    (isCompact_tableValues k c m h h').exists_isLeast ⟨_, M₀, hM₀, rfl⟩
  obtain ⟨M, vertices, below⟩ :=
    exists_extreme_tables (fun r => isCompact_cappedPolytope _ _) c m h h' (isBelow_iff.mp hN)
  have hM : IsBelow k M := isBelow_iff.mpr fun r => (vertices r).1
  exact ⟨M, hM, hasShortTables_of_vertices multiples vertices, ⟨M, hM, rfl⟩,
    fun r hr => below.trans (least hr)⟩

/-- **A certificate for the greatest mean below given bounds.** The setting is that of
`exists_least_tableValues`. -/
theorem exists_greatest_tableValues (nonneg : ∀ h b, 0 ≤ k h b) (mass : ∀ h, 1 ≤ ∑ b, k h b)
    (multiples : ∀ r, ∃ j : ℕ, 0 < j ∧ j ≤ D ∧
      ∀ h : List V, h.length = r → ∀ b, ∃ i : ℕ, k h b = i / j)
    (c : List V → List V → ℝ) (m : ℕ) (h h' : List V) :
    ∃ M : AnswerTables V, IsBelow k M ∧ HasShortTables M D ∧
      IsGreatest (tableValues k c m h h') (tableMean M c m h h') := by
  obtain ⟨M, hM, short, -, least⟩ :=
    exists_least_tableValues nonneg mass multiples (fun g g' => -c g g') m h h'
  refine ⟨M, hM, short, ⟨M, hM, rfl⟩, ?_⟩
  rintro _ ⟨N, hN, rfl⟩
  have le := least ⟨N, hN, rfl⟩
  simp only [tableMean_neg] at le
  exact neg_le_neg_iff.mp le

/-- **One change: a certificate for the least value.** Let all probabilities of the kernel be
multiples of `1 / D`. Take two histories of equal length and any question about their continuations
of `m` steps. The least mean of the question over all samplers for the kernel is its mean under a
family of short tables with this kernel. -/
theorem exists_least_certificate (hK : IsRowStochastic K) (pos : 0 < D)
    (multiples : ∀ h b, ∃ i : ℕ, K h b = i / D) (c : List V → List V → ℝ) (m : ℕ)
    {h h' : List V} (len : h.length = h'.length) :
    ∃ M : AnswerTables V, HasKernel K M ∧ HasShortTables M D ∧
      IsLeast (pairValues K c m h h') (tableMean M c m h h') := by
  rw [pairValues_eq_tableValues hK c m len]
  obtain ⟨M, hM, rest⟩ := exists_least_tableValues (fun h => (hK h).nonneg)
    (fun h => (hK h).sum_eq_one.ge) (fun _ => ⟨D, pos, le_rfl, fun h _ => multiples h⟩) c m h h'
  exact ⟨M, hM.hasKernel hK, rest⟩

/-- **One change: a certificate for the greatest value.** The setting is that of
`exists_least_certificate`. The greatest mean of the question over all samplers is its mean under a
family of short tables. -/
theorem exists_greatest_certificate (hK : IsRowStochastic K) (pos : 0 < D)
    (multiples : ∀ h b, ∃ i : ℕ, K h b = i / D) (c : List V → List V → ℝ) (m : ℕ)
    {h h' : List V} (len : h.length = h'.length) :
    ∃ M : AnswerTables V, HasKernel K M ∧ HasShortTables M D ∧
      IsGreatest (pairValues K c m h h') (tableMean M c m h h') := by
  rw [pairValues_eq_tableValues hK c m len]
  obtain ⟨M, hM, rest⟩ := exists_greatest_tableValues (fun h => (hK h).nonneg)
    (fun h => (hK h).sum_eq_one.ge) (fun _ => ⟨D, pos, le_rfl, fun h _ => multiples h⟩) c m h h'
  exact ⟨M, hM.hasKernel hK, rest⟩

/-! ### Two changes in one run -/

section TwoChanges

variable {T : ℕ} {s : Fin T → V} {t t' : Fin T} {a a' : V}

/-- All bounds of one step of a replay are multiples of `1 / j`, where `j / D` is the probability
that the token of the run had at this step. -/
private theorem exists_replayBounds_eq_div (hK : IsRowStochastic K)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (posD : 0 < D)
    (multiples : ∀ h b, ∃ i : ℕ, K h b = i / D) (r : ℕ) :
    ∃ j : ℕ, 0 < j ∧ j ≤ D ∧ ∀ (t : Fin T) (a : V) (h : List V), h.length = r →
      ∀ b, ∃ i : ℕ, replayBounds K s t a h b = i / j := by
  have hD : (0 : ℝ) < D := by exact_mod_cast posD
  by_cases hr : r < T
  · obtain ⟨j, hj⟩ := multiples (before [] s ⟨r, hr⟩) (s ⟨r, hr⟩)
    have posj : (0 : ℝ) < j := by
      have := pos ⟨r, hr⟩
      rwa [hj, div_pos_iff_of_pos_right hD] at this
    have le : (j : ℝ) ≤ D := by
      have := (hK (before [] s ⟨r, hr⟩)).le_one (s ⟨r, hr⟩)
      rwa [hj, div_le_one hD] at this
    refine ⟨j, by exact_mod_cast posj, by exact_mod_cast le, fun t a h len b => ?_⟩
    by_cases early : h.length ≤ t
    · obtain ⟨y, hy⟩ := replayBounds_until (K := K) (s := s) (a := a) early
      rw [hy b]
      split
      · exact ⟨j, (div_self posj.ne').symm⟩
      · exact ⟨0, by simp⟩
    · obtain ⟨i, hi⟩ := multiples h b
      refine ⟨min j i, ?_⟩
      rw [replayBounds_after (not_le.mp early) (len ▸ hr) b, taken, len, dite_eq_left hr, hj, hi,
        div_div_div_cancel_right₀ hD.ne', Nat.cast_min, ← min_div_div_right posj.le,
        div_self posj.ne']
  · refine ⟨D, posD, le_rfl, fun t a h len b => ?_⟩
    rw [replayBounds_complete (by omega)]
    exact multiples h b

/-- All bounds of one step for the two replays together have a common denominator that is at most
`D`. -/
private theorem exists_twoReplayBounds_eq_div (hK : IsRowStochastic K)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (posD : 0 < D)
    (multiples : ∀ h b, ∃ i : ℕ, K h b = i / D) (r : ℕ) :
    ∃ j : ℕ, 0 < j ∧ j ≤ D ∧ ∀ h : List V, h.length = r →
      ∀ b, ∃ i : ℕ, twoReplayBounds K s t a t' a' h b = i / j := by
  obtain ⟨j, posj, le, eq⟩ := exists_replayBounds_eq_div hK pos posD multiples r
  refine ⟨j, posj, le, fun h len b => ?_⟩
  unfold twoReplayBounds
  split
  · exact eq t a h len b
  · exact eq t' a' h len b

/-- **Two changes in one run: a certificate for the least value.** Let all probabilities of the
kernel be multiples of `1 / D`. Take a run of positive probability and two different changes, each
to a token that the run does not have at this step. The second change is at the same or at a later
step. The least mean of a question about the two replays, given the run, over all samplers for the
kernel is its mean under a family of short tables. These tables are below the bounds
`twoReplayBounds`, and all laws of tables below these bounds belong to some sampler
(`pairBlameValues_eq_tableValues`). -/
theorem exists_least_twoChanges_certificate (hK : IsRowStochastic K)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (ha : a ≠ s t) (ha' : a' ≠ s t')
    (ne : (t, a) ≠ (t', a')) (le : t ≤ t') {m : ℕ} (hm : t + 1 + m = T) (posD : 0 < D)
    (multiples : ∀ h b, ∃ i : ℕ, K h b = i / D) (c : List V → List V → ℝ) :
    ∃ M : AnswerTables V, IsBelow (twoReplayBounds K s t a t' a') M ∧ HasShortTables M D ∧
      IsLeast (pairBlameValues K c s t a t' a')
        (tableMean M c m (replayStart s t t a) (replayStart s t t' a')) := by
  rw [pairBlameValues_eq_tableValues hK pos ha ha' ne le hm c]
  exact exists_least_tableValues (twoReplayBounds_nonneg fun h => (hK h).nonneg)
    (one_le_sum_twoReplayBounds hK pos) (exists_twoReplayBounds_eq_div hK pos posD multiples)
    c m _ _

/-- **Two changes in one run: a certificate for the greatest value.** The setting is that of
`exists_least_twoChanges_certificate`. -/
theorem exists_greatest_twoChanges_certificate (hK : IsRowStochastic K)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (ha : a ≠ s t) (ha' : a' ≠ s t')
    (ne : (t, a) ≠ (t', a')) (le : t ≤ t') {m : ℕ} (hm : t + 1 + m = T) (posD : 0 < D)
    (multiples : ∀ h b, ∃ i : ℕ, K h b = i / D) (c : List V → List V → ℝ) :
    ∃ M : AnswerTables V, IsBelow (twoReplayBounds K s t a t' a') M ∧ HasShortTables M D ∧
      IsGreatest (pairBlameValues K c s t a t' a')
        (tableMean M c m (replayStart s t t a) (replayStart s t t' a')) := by
  rw [pairBlameValues_eq_tableValues hK pos ha ha' ne le hm c]
  exact exists_greatest_tableValues (twoReplayBounds_nonneg fun h => (hK h).nonneg)
    (one_le_sum_twoReplayBounds hK pos) (exists_twoReplayBounds_eq_div hK pos posD multiples)
    c m _ _

end TwoChanges

end WhichStep.Replay
