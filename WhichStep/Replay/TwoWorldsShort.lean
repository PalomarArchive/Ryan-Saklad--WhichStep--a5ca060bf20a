module

public import WhichStep.Basic.Compatibility2
public import WhichStep.Replay.TwoWorldsRange

/-! # Two worlds on one noise: any question about at most two steps

One noise per step answers all histories of this step at once. So what matters about a sampler is
the law of its table of answers at each step. The mean of a question about two continuations is
computed from the joint laws of two entries of these tables (`tableMean`).

* `exists_sampler_of_tableMean`, `exists_tables_of_sampler`: laws of tables with the kernel as
  marginals give a sampler with the same means, and every sampler gives such laws of tables.
* `exists_sampler_between`: the means of a question under all samplers with the kernel form an
  interval, for every number of steps.
* `exists_table_extension`: a joint law of the answers to some histories extends to all histories.
* `exists_tables_eq_pairLow`, `exists_tables_eq_pairHigh`: for at most two steps some tables attain
  the two ends of the recursion.
* `pairRangeAttained`: for at most two steps every value between the ends is the mean under some
  sampler with the kernel.

With two steps some best joint law of the first two tokens has a support that is a forest. The
pairs of histories that occur at the second step are then the edges of a forest, and joint laws on
the edges of a forest always have a common table.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Probability (IsCoupling IsProbVec IsRowStochastic eventMass_def isCoupling_mul pushMass
  pushMass_comp pushMass_nonneg pushMass_sum)
open Basic.Sampling (IsCalibrated MeasurableFibres measureReal_mem_eq_eventMass sharedNoiseTable)
open Basic.Sequence (JointPolicy TokenKernel before coupledTrace coupledTrace_prod)
open Basic.Compatibility (complete_star pairMass pair_coupled tablePolytope tablePolytope_nonempty)
open Basic.Compatibility.ShortHorizon (Law emission query_extrema)
open Basic.Coupling (mem_transport)

universe u v w

/-! ### Laws of tables with given marginals -/

section Tables

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] {p : I → V → ℝ}

/-- The laws on tables with given one-entry marginals form a convex set. -/
theorem convex_tablePolytope (p : I → V → ℝ) : Convex ℝ (tablePolytope p) := by
  rintro m ⟨nonneg, total, coord⟩ m' ⟨nonneg', total', coord'⟩ a b ha hb hab
  refine ⟨fun w => add_nonneg (mul_nonneg ha (nonneg w)) (mul_nonneg hb (nonneg' w)), ?_,
    fun i x => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, total, total', mul_one, hab]
  · have split (w : I → V) : (if w i = x then (a • m + b • m') w else 0) =
        a * (if w i = x then m w else 0) + b * (if w i = x then m' w else 0) := by
      by_cases hw : w i = x <;> simp [hw]
    have left := coord i x
    have right := coord' i x
    unfold pushMass at left right ⊢
    simp only [split, Finset.sum_add_distrib, ← Finset.mul_sum, left, right]
    rw [← add_mul, hab, one_mul]

/-- **Answers to some histories extend to all.** Let `e` list some indices without repetition. A
law on tables with one entry for each listed index, with the marginals of `p` at these indices, is
the law of the listed entries under a law on tables with all entries and with the marginals `p`. -/
theorem exists_table_extension {A : Type*} [Fintype A] [DecidableEq A] (hp : IsRowStochastic p)
    {e : A → I} (he : Function.Injective e) {m : (A → V) → ℝ}
    (hm : m ∈ tablePolytope fun a => p (e a)) :
    ∃ M ∈ tablePolytope p, pushMass (fun w a => w (e a)) M = m := by
  obtain ⟨m', hm'⟩ := tablePolytope_nonempty p hp
  have both := isCoupling_mul ⟨hm.1, hm.2.1⟩ ⟨hm'.1, hm'.2.1⟩
  let J : (A → V) × (I → V) → ℝ := Function.uncurry fun w w' => m w * m' w'
  let glue (z : (A → V) × (I → V)) : I → V := Function.extend e z.1 z.2
  have listed (a : A) (z : (A → V) × (I → V)) : glue z (e a) = z.1 a := he.extend_apply _ _ _
  have entries (i : I) (x : V) : pushMass (fun w => w i) (pushMass glue J) x = p i x := by
    rw [pushMass_comp]
    by_cases hi : ∃ a, e a = i
    · obtain ⟨a, rfl⟩ := hi
      have eq : (fun w : I → V => w (e a)) ∘ glue = (fun w => w a) ∘ Prod.fst :=
        funext fun z => listed a z
      rw [eq, ← pushMass_comp, both.pushMass_fst]
      exact hm.2.2 a x
    · have eq : (fun w : I → V => w i) ∘ glue = (fun w => w i) ∘ Prod.snd :=
        funext fun z => Function.extend_apply' _ _ _ hi
      rw [eq, ← pushMass_comp, both.pushMass_snd]
      exact hm'.2.2 i x
  refine ⟨pushMass glue J, ⟨pushMass_nonneg _ fun z => both.nonneg z.1 z.2, ?_, entries⟩, ?_⟩
  · rw [pushMass_sum, ← pushMass_sum Prod.fst J, both.pushMass_fst]
    exact hm.2.1
  · rw [pushMass_comp]
    have eq : (fun (w : I → V) a => w (e a)) ∘ glue = Prod.fst :=
      funext fun z => funext fun a => listed a z
    rw [eq, both.pushMass_fst]

end Tables

/-! ### Two runs that are answered from the same tables -/

variable {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}

/-- For every step a weight on each table of answers. A table of step `r` assigns a token to every
history of length `r`. The weights are laws when the family has a kernel (`HasKernel`). -/
abbrev AnswerTables (V : Type u) [Fintype V] : Type u :=
  (r : ℕ) → (List.Vector V r → V) → ℝ

/-- The weights of every step are a law on tables, and in this law the answer to every history `h`
has the law `K h`. -/
def HasKernel (K : TokenKernel V) (M : AnswerTables V) : Prop :=
  ∀ r, M r ∈ tablePolytope fun g : List.Vector V r => K g.1

/-- The joint law of the answers to two histories of equal length, read from the table of this
step. For histories of different lengths it is `0`. -/
noncomputable def tablePair (M : AnswerTables V) : JointPolicy V := fun g g' =>
  if e : g'.length = g.length then pairMass (M g.length) ⟨g, rfl⟩ ⟨g', e⟩ else 0

/-- The mean of the question `c` about two runs of `m` more steps from `h` and from `h'`, when one
table per step answers both runs and the tables of different steps are independent. -/
noncomputable def tableMean (M : AnswerTables V) (c : List V → List V → ℝ) (m : ℕ)
    (h h' : List V) : ℝ :=
  ∑ x, ∑ y, coupledTrace (tablePair M) h h' m x y * c (h ++ List.ofFn x) (h' ++ List.ofFn y)

/-- The joint law of two answers of one step is the law of two entries of its table. -/
theorem tablePair_apply (M : AnswerTables V) {r : ℕ} (g g' : List.Vector V r) :
    tablePair M g.1 g'.1 = pairMass (M r) g g' := by
  obtain ⟨g, rfl⟩ := g
  obtain ⟨g', e⟩ := g'
  exact dite_eq_left e

/-- For tables with the kernel `K` the joint law of two answers has the two rows of `K` as
marginals. -/
theorem HasKernel.isCoupling {M : AnswerTables V} (hM : HasKernel K M) {g g' : List V}
    (len : g.length = g'.length) : IsCoupling (K g) (K g') (tablePair M g g') := by
  have key := pair_coupled (hM g.length) ⟨g, rfl⟩ ⟨g', len.symm⟩
  rwa [← tablePair_apply M ⟨g, rfl⟩ ⟨g', len.symm⟩] at key

/-- Some tables have the kernel `K`. -/
theorem exists_hasKernel (hK : IsRowStochastic K) : ∃ M : AnswerTables V, HasKernel K M := by
  choose M hM using fun r => tablePolytope_nonempty (fun g : List.Vector V r => K g.1)
    fun g => hK g.1
  exact ⟨M, hM⟩

/-- With no step left the mean is the value of the question. -/
@[simp] theorem tableMean_zero (M : AnswerTables V) (c : List V → List V → ℝ) (h h' : List V) :
    tableMean M c 0 h h' = c h h' := by
  simp [tableMean]

/-- The mean is computed backward, one step at a time. -/
theorem tableMean_succ (M : AnswerTables V) (c : List V → List V → ℝ) (m : ℕ) (h h' : List V) :
    tableMean M c (m + 1) h h' =
      ∑ b, ∑ b', tablePair M h h' b b' * tableMean M c m (h ++ [b]) (h' ++ [b']) :=
  coupledTrace_mean_succ (tablePair M) c m h h'

/-- The mean after `m + n` steps is the mean after `m` steps of the mean of the last `n` steps. -/
theorem tableMean_add (M : AnswerTables V) (c : List V → List V → ℝ) (m n : ℕ) (h h' : List V) :
    tableMean M c (m + n) h h' = tableMean M (tableMean M c n) m h h' := by
  induction m generalizing h h' with
  | zero => rw [Nat.zero_add, tableMean_zero]
  | succ m ih => simp only [Nat.succ_add, tableMean_succ, ih]

/-- The mean depends only on the tables of the steps that are drawn. -/
theorem tableMean_congr {M N : AnswerTables V} (c : List V → List V → ℝ) {m : ℕ} {h h' : List V}
    (same : ∀ r, h.length ≤ r → r < h.length + m → M r = N r) :
    tableMean M c m h h' = tableMean N c m h h' := by
  induction m generalizing h h' with
  | zero => simp
  | succ m ih =>
    have here : tablePair M h h' = tablePair N h h' := by
      unfold tablePair
      rw [same h.length le_rfl (by omega)]
    rw [tableMean_succ, tableMean_succ, here]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [ih fun r hr hl => same r ?_ ?_]
    · simp only [List.length_append, List.length_singleton] at hr
      omega
    · simp only [List.length_append, List.length_singleton] at hl
      omega

/-- The mean of the negative of a question is the negative of its mean. -/
theorem tableMean_neg (M : AnswerTables V) (c : List V → List V → ℝ) (m : ℕ) (h h' : List V) :
    tableMean M (fun g g' => -c g g') m h h' = -tableMean M c m h h' := by
  simp only [tableMean, mul_neg, Finset.sum_neg_distrib]

/-- For two histories of equal length the mean under tables with the kernel `K` lies between the
two ends of the recursion. -/
theorem HasKernel.tableMean_mem_Icc {M : AnswerTables V} (hM : HasKernel K M)
    (hK : IsRowStochastic K) (c : List V → List V → ℝ) (m : ℕ) {h h' : List V}
    (len : h.length = h'.length) :
    tableMean M c m h h' ∈ Icc (pairLow (fun g => {K g}) (fun g => {K g}) c m h h')
      (pairHigh (fun g => {K g}) (fun g => {K g}) c m h h') := by
  refine coupledTrace_mean_mem_Icc (fun g _ _ p hp => ?_)
    (fun g g' _ _ _ hl => ⟨K g, rfl, K g', rfl, hM.isCoupling (by omega)⟩) c
  rw [mem_singleton_iff.mp hp]
  exact hK g

/-! ### Tables and samplers -/

section Samplers

variable {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
  {f : List V → U → V} {T : ℕ}

/-- If the answers of a sampler at every step `r < T` form a table with the law `M r`, then the
means under the sampler are the means under the tables. -/
private theorem pairMean_eq_tableMean (fibres : ∀ g, MeasurableFibres (f g)) {M : AnswerTables V}
    (law : ∀ r < T, ∀ (P : (List.Vector V r → V) → Prop) [DecidablePred P],
      μ.real {u | P fun g => f g.1 u} = ∑ w, if P w then M r w else 0)
    (c : List V → List V → ℝ) (m : ℕ) {h h' : List V} (len : h.length = h'.length)
    (hT : h.length + m ≤ T) : pairMean μ f c m h h' = tableMean M c m h h' := by
  have pair {g g' : List V} (hg : g.length < T) (hl : g'.length = g.length) (b b' : V) :
      sharedNoiseTable μ (f g) (f g') b b' = tablePair M g g' b b' := by
    rw [tablePair_apply M ⟨g, rfl⟩ ⟨g', hl⟩]
    refine Eq.trans ?_ (law g.length hg fun w => (w ⟨g, rfl⟩, w ⟨g', hl⟩) = (b, b'))
    simp only [sharedNoiseTable, Prod.mk.injEq]
  rw [pairMean_eq_coupledTrace_mean fibres, tableMean]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [coupledTrace_prod, coupledTrace_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => pair ?_ ?_ _ _
  · have := i.isLt
    simp only [before, List.length_append, List.length_take, List.length_ofFn]
    omega
  · simp [before, len]

/-- **Laws of tables give a sampler.** For tables with the kernel `K` there is a sampler of `T`
steps for `K` with the following property. For every question about two continuations of histories
of equal length that end within `T` steps, its mean under the sampler is its mean under the
tables. -/
theorem exists_sampler_of_tableMean (hK : IsRowStochastic K) {M : AnswerTables V}
    (hM : HasKernel K M) (T : ℕ) :
    ∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
      IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧
        ∀ (c : List V → List V → ℝ) (m : ℕ) {h h' : List V}, h.length = h'.length →
          h.length + m ≤ T → pairMean μ f c m h h' = tableMean M c m h h' := by
  obtain ⟨U, _, μ, f, prob, sampler, law⟩ :=
    exists_sampler_of_tables hK T (fun r => M r) fun r => hM r
  exact ⟨U, _, μ, f, prob, sampler, fun c m h h' =>
    pairMean_eq_tableMean sampler.fibres (fun r hr => law ⟨r, hr⟩) c m⟩

/-- **A sampler gives laws of tables.** For every sampler of `T` steps for `K` there are tables
with the kernel `K` with the following property. For every question about two continuations of
histories of equal length that end within `T` steps, its mean under the tables is its mean under
the sampler. -/
theorem exists_tables_of_sampler (hK : IsRowStochastic K) (hf : IsSampler K T μ f) :
    ∃ M : AnswerTables V, HasKernel K M ∧
      ∀ (c : List V → List V → ℝ) (m : ℕ) {h h' : List V}, h.length = h'.length →
        h.length + m ≤ T → tableMean M c m h h' = pairMean μ f c m h h' := by
  obtain ⟨N, hN⟩ := exists_hasKernel hK
  let table (r : ℕ) (u : U) : List.Vector V r → V := fun g => f g.1 u
  have fibres (r : ℕ) : MeasurableFibres (table r) := fun w => by
    have eq : {u | table r u = w} = ⋂ g, {u | f g.1 u = w g} := by
      ext u
      simp [table, funext_iff]
    rw [eq]
    exact MeasurableSet.iInter fun g => hf.fibres g.1 (w g)
  let M : AnswerTables V := fun r => if r < T then fun w => μ.real {u | table r u = w} else N r
  have law (r : ℕ) (hr : r < T) (P : (List.Vector V r → V) → Prop) [DecidablePred P] :
      μ.real {u | P fun g => f g.1 u} = ∑ w, if P w then M r w else 0 := by
    have key := measureReal_mem_eq_eventMass μ (fibres r) {w | P w}
    rw [eventMass_def] at key
    simp only [M, ite_eq_left hr]
    exact key
  refine ⟨M, fun r => ?_, fun c m h h' len hT =>
    (pairMean_eq_tableMean hf.fibres law c m len hT).symm⟩
  by_cases hr : r < T
  · have prob : IsProbVec (M r) := by
      simp only [M, ite_eq_left hr]
      exact IsCalibrated.isProbVec (fibres r) fun _ => rfl
    exact ⟨prob.nonneg, prob.sum_eq_one, fun g a => (law r hr fun w => w g = a).symm.trans
      (hf.law g.1 (by rw [g.2]; exact hr) a)⟩
  · simp only [M, ite_eq_right hr]
    exact hN r

end Samplers

/-! ### The values form an interval -/

/-- **Values between.** Let `Ψ` be a continuous function of the laws of the tables. Every number
between its values at two families of tables with the kernel `K` is its value at a family with the
kernel `K`. -/
theorem HasKernel.exists_eq_of_mem_Icc {M N : AnswerTables V} (hM : HasKernel K M)
    (hN : HasKernel K N) {Ψ : AnswerTables V → ℝ} (cont : Continuous Ψ) {r : ℝ}
    (hr : r ∈ Icc (Ψ M) (Ψ N)) : ∃ L : AnswerTables V, HasKernel K L ∧ Ψ L = r := by
  have convex : Convex ℝ {L : AnswerTables V | HasKernel K L} :=
    fun M hM N hN a b ha hb hab r => convex_tablePolytope _ (hM r) (hN r) ha hb hab
  exact (convex.isPreconnected.image Ψ cont.continuousOn).Icc_subset ⟨M, hM, rfl⟩ ⟨N, hN, rfl⟩ hr

/-- The joint law of two answers depends continuously on the laws of the tables. -/
theorem continuous_tablePair (g g' : List V) (b b' : V) :
    Continuous fun M : AnswerTables V => tablePair M g g' b b' := by
  by_cases e : g'.length = g.length
  · have eq (M : AnswerTables V) :
        tablePair M g g' = pairMass (M g.length) ⟨g, rfl⟩ ⟨g', e⟩ := dite_eq_left e
    simp only [eq, pairMass, pushMass]
    refine continuous_finsetSum _ fun w _ => ?_
    split
    · fun_prop
    · exact continuous_const
  · have eq (M : AnswerTables V) : tablePair M g g' = 0 := dite_eq_right e
    simp only [eq]
    exact continuous_const

/-- The mean of a question depends continuously on the laws of the tables. -/
theorem continuous_tableMean (c : List V → List V → ℝ) (m : ℕ) (h h' : List V) :
    Continuous fun M : AnswerTables V => tableMean M c m h h' := by
  simp only [tableMean, coupledTrace_prod]
  exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
    (continuous_finsetProd _ fun i _ => continuous_tablePair _ _ _ _).mul continuous_const

/-- **The means under tables form an interval.** Take two families of tables with the kernel `K`.
Every number between their means of a question is the mean under a family with the kernel `K`. -/
theorem exists_tables_of_mem_Icc {M N : AnswerTables V} (hM : HasKernel K M) (hN : HasKernel K N)
    (c : List V → List V → ℝ) (m : ℕ) (h h' : List V) {r : ℝ}
    (hr : r ∈ Icc (tableMean M c m h h') (tableMean N c m h h')) :
    ∃ L : AnswerTables V, HasKernel K L ∧ tableMean L c m h h' = r :=
  hM.exists_eq_of_mem_Icc hN (continuous_tableMean c m h h') hr

/-- **Every value between two families of tables is the mean under a sampler.** Take two families
of tables with the kernel `K` and two histories of equal length. Every number between their means
of a question is the mean of this question under some sampler for `K`. -/
theorem exists_sampler_of_mem_Icc (hK : IsRowStochastic K) {M N : AnswerTables V}
    (hM : HasKernel K M) (hN : HasKernel K N) (c : List V → List V → ℝ) {m : ℕ} {h h' : List V}
    (len : h.length = h'.length) {r : ℝ}
    (hr : r ∈ Icc (tableMean M c m h h') (tableMean N c m h h')) :
    ∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
      IsProbabilityMeasure μ ∧ IsSampler K (h.length + m) μ f ∧ pairMean μ f c m h h' = r := by
  obtain ⟨L, hL, eq⟩ := exists_tables_of_mem_Icc hM hN c m h h' hr
  obtain ⟨U, _, μ, f, prob, sampler, mean⟩ := exists_sampler_of_tableMean hK hL (h.length + m)
  exact ⟨U, _, μ, f, prob, sampler, (mean c m len le_rfl).trans eq⟩

/-- **The values that occur form an interval, for every number of steps.** Take two samplers for
`K` and two histories of equal length. Every number between the means of a question under these two
samplers is its mean under some sampler for `K`. -/
theorem exists_sampler_between (hK : IsRowStochastic K) {U₁ : Type v} {U₂ : Type w}
    [MeasurableSpace U₁] [MeasurableSpace U₂] {μ₁ : Measure U₁} {μ₂ : Measure U₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {f₁ : List V → U₁ → V}
    {f₂ : List V → U₂ → V} (c : List V → List V → ℝ) {m : ℕ} {h h' : List V}
    (len : h.length = h'.length) (hf₁ : IsSampler K (h.length + m) μ₁ f₁)
    (hf₂ : IsSampler K (h.length + m) μ₂ f₂) {r : ℝ}
    (hr : r ∈ Icc (pairMean μ₁ f₁ c m h h') (pairMean μ₂ f₂ c m h h')) :
    ∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
      IsProbabilityMeasure μ ∧ IsSampler K (h.length + m) μ f ∧ pairMean μ f c m h h' = r := by
  obtain ⟨M, hM, low⟩ := exists_tables_of_sampler hK hf₁
  obtain ⟨N, hN, high⟩ := exists_tables_of_sampler hK hf₂
  exact exists_sampler_of_mem_Icc hK hM hN c len
    (by rwa [low c m len le_rfl, high c m len le_rfl])

/-! ### Tables that attain the ends for at most two steps -/

omit [DecidableEq V] in
/-- The lower end for the rows of one kernel is attained at every step by a joint law of the two
rows of the kernel. -/
theorem exists_coupling_pairLow_kernel (hK : IsRowStochastic K) (c : List V → List V → ℝ) (n : ℕ)
    (h h' : List V) :
    ∃ J, IsCoupling (K h) (K h') J ∧
      pairLow (fun g => {K g}) (fun g => {K g}) c (n + 1) h h' = ∑ b, ∑ b', J b b' *
        pairLow (fun g => {K g}) (fun g => {K g}) c n (h ++ [b]) (h' ++ [b']) := by
  have prob (g : List V) : ∀ p ∈ ({K g} : Set (V → ℝ)), IsProbVec p := fun p hp => by
    rw [mem_singleton_iff.mp hp]
    exact hK g
  obtain ⟨p, hp, q, hq, J, hJ, eq⟩ := exists_coupling_pairLow (Q := fun g => {K g})
    (Q' := fun g => {K g}) isCompact_singleton isCompact_singleton (singleton_nonempty _)
    (singleton_nonempty _) (prob h) (prob h') c n
  rw [mem_singleton_iff.mp hp, mem_singleton_iff.mp hq] at hJ
  exact ⟨J, hJ, eq⟩

/-- Some table of one step gives the answers to two different histories a chosen joint law. -/
private theorem exists_table_of_coupling (hK : IsRowStochastic K) {h h' : List V}
    (len : h.length = h'.length) (ne : h ≠ h') {J : V → V → ℝ} (hJ : IsCoupling (K h) (K h') J) :
    ∃ m ∈ tablePolytope fun g : List.Vector V h.length => K g.1,
      pairMass m ⟨h, rfl⟩ ⟨h', len.symm⟩ = J := by
  obtain ⟨m, hm, pair⟩ := complete_star (fun g : List.Vector V h.length => K g.1)
    (fun g => hK g.1) ⟨h, rfl⟩ {⟨h', len.symm⟩}
    (fun mem => ne (congrArg Subtype.val (Finset.mem_singleton.mp mem))) (fun _ => J)
    (fun j hj => by rw [Finset.mem_singleton.mp hj]; exact hJ)
  exact ⟨m, hm, pair _ (Finset.mem_singleton_self _)⟩

/-- Tables keep the kernel `K` when the law of one step is replaced by another law on tables with
the rows of `K` as marginals. -/
theorem HasKernel.update {M : AnswerTables V} (hM : HasKernel K M) {r : ℕ}
    {m : (List.Vector V r → V) → ℝ} (hm : m ∈ tablePolytope fun g : List.Vector V r => K g.1) :
    HasKernel K (Function.update M r m) := by
  intro r'
  by_cases e : r' = r
  · subst e
    rwa [Function.update_self]
  · rw [Function.update_of_ne e]
    exact hM r'

/-- **Two steps.** For two different histories of equal length some tables with the kernel `K`
attain the lower end of the recursion. -/
private theorem exists_tables_eq_pairLow_two (hK : IsRowStochastic K) (c : List V → List V → ℝ)
    {h h' : List V} (len : h.length = h'.length) (ne : h ≠ h') :
    ∃ M : AnswerTables V, HasKernel K M ∧
      tableMean M c 2 h h' = pairLow (fun g => {K g}) (fun g => {K g}) c 2 h h' := by
  obtain ⟨N, hN⟩ := exists_hasKernel hK
  have base : V := (hK h).nonempty.some
  -- the rows of the second step, one for each first token of each world
  let k : V ⊕ V → V → ℝ := Sum.elim (fun b => K (h ++ [b])) fun b' => K (h' ++ [b'])
  have hk : IsRowStochastic k := by rintro (b | b') <;> exact hK _
  let F : Law V V V →ₗ[ℝ] ℝ :=
    { toFun := fun L => ∑ s : V × V, ∑ a, ∑ a', L s a a' *
        c (h ++ [s.1] ++ [a]) (h' ++ [s.2] ++ [a'])
      map_add' := fun L L' => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun t L => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply] }
  obtain ⟨l, ⟨J, hJ, m₂, hm₂, path⟩, _, _, extreme⟩ :=
    query_extrema (K h) (K h') k base (hK h) (hK h') hk F
  -- the first step draws the two first tokens from `J`
  obtain ⟨m₁, hm₁, pair₁⟩ := exists_table_of_coupling hK len ne
    ((mem_transport _ _ (hK h).sum_eq_one J).mp hJ)
  -- the second step answers every history after `h` and after `h'` from `m₂`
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
  obtain ⟨M₂, hM₂, listed⟩ := exists_table_extension
    (p := fun g : List.Vector V (h.length + 1) => K g.1) (fun g => hK g.1) he hm₂
  let M := Function.update (Function.update N h.length m₁) (h.length + 1) M₂
  have hM : HasKernel K M := (hN.update hm₁).update hM₂
  have step₁ (b b' : V) : tablePair M h h' b b' = J (b, b') := by
    have first : M h.length = m₁ := by
      simp only [M]
      rw [Function.update_of_ne (by omega), Function.update_self]
    rw [tablePair_apply M ⟨h, rfl⟩ ⟨h', len.symm⟩, first, pair₁]
  have step₂ (b b' a a' : V) :
      tablePair M (h ++ [b]) (h' ++ [b']) a a' = emission m₂ (b, b') a a' := by
    have second : M (h.length + 1) = M₂ := Function.update_self _ _ _
    refine (congrFun (congrFun (tablePair_apply M (e (.inl b)) (e (.inr b'))) a) a').trans ?_
    rw [second, ← listed, emission, pushMass_comp]
    rfl
  have value : tableMean M c 2 h h' = F l := by
    simp only [tableMean_succ, tableMean_zero, step₁, step₂, F, LinearMap.coe_mk, AddHom.coe_mk,
      Fintype.sum_prod_type, path, Finset.mul_sum, mul_assoc]
  -- the best joint laws of both steps give a competitor
  obtain ⟨J₀, hJ₀, low₀⟩ := exists_coupling_pairLow_kernel hK c 1 h h'
  choose L hL low₁ using fun b b' =>
    exists_coupling_pairLow_kernel hK c 0 (h ++ [b]) (h' ++ [b'])
  have low (b b' : V) : pairLow (fun g => {K g}) (fun g => {K g}) c 1 (h ++ [b]) (h' ++ [b']) =
      ∑ a, ∑ a', L b b' a a' * c (h ++ [b] ++ [a]) (h' ++ [b'] ++ [a']) := low₁ b b'
  have least := (extreme (fun s a a' => J₀ s.1 s.2 * L s.1 s.2 a a')
    ⟨fun s => J₀ s.1 s.2, (mem_transport _ _ (hK h).sum_eq_one _).mpr hJ₀,
      fun s => (hL s.1 s.2).smul (hJ₀.nonneg s.1 s.2)⟩).1
  refine ⟨M, hM, le_antisymm ?_ (hM.tableMean_mem_Icc hK c 2 len).1⟩
  rw [value]
  refine least.trans (le_of_eq ?_)
  rw [low₀]
  simp only [F, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type, low, Finset.mul_sum,
    mul_assoc]

/-- **At most two steps: tables attain the lower end.** Take two different histories of equal
length and any question about two continuations of at most two steps. Some family of tables with
the kernel `K` has the mean `pairLow`. -/
theorem exists_tables_eq_pairLow (hK : IsRowStochastic K) (c : List V → List V → ℝ) {m : ℕ}
    (hm : m ≤ 2) {h h' : List V} (len : h.length = h'.length) (ne : h ≠ h') :
    ∃ M : AnswerTables V, HasKernel K M ∧
      tableMean M c m h h' = pairLow (fun g => {K g}) (fun g => {K g}) c m h h' := by
  match m, hm with
  | 0, _ =>
    obtain ⟨N, hN⟩ := exists_hasKernel hK
    exact ⟨N, hN, tableMean_zero N c h h'⟩
  | 1, _ =>
    obtain ⟨N, hN⟩ := exists_hasKernel hK
    obtain ⟨J, hJ, low⟩ := exists_coupling_pairLow_kernel hK c 0 h h'
    obtain ⟨m₁, hm₁, pair⟩ := exists_table_of_coupling hK len ne hJ
    refine ⟨Function.update N h.length m₁, hN.update hm₁, ?_⟩
    rw [low, tableMean_succ, tablePair_apply _ ⟨h, rfl⟩ ⟨h', len.symm⟩, Function.update_self, pair]
    simp only [tableMean_zero, pairLow]
  | 2, _ => exact exists_tables_eq_pairLow_two hK c len ne

/-- **At most two steps: tables attain the upper end.** Take two different histories of equal
length and any question about two continuations of at most two steps. Some family of tables with
the kernel `K` has the mean `pairHigh`. -/
theorem exists_tables_eq_pairHigh (hK : IsRowStochastic K) (c : List V → List V → ℝ) {m : ℕ}
    (hm : m ≤ 2) {h h' : List V} (len : h.length = h'.length) (ne : h ≠ h') :
    ∃ M : AnswerTables V, HasKernel K M ∧
      tableMean M c m h h' = pairHigh (fun g => {K g}) (fun g => {K g}) c m h h' := by
  obtain ⟨M, hM, eq⟩ := exists_tables_eq_pairLow hK (fun g g' => -c g g') hm len ne
  refine ⟨M, hM, ?_⟩
  rw [pairHigh_eq_neg_pairLow, ← eq, tableMean_neg, neg_neg]

/-- **Any question, at most two steps.** Fix a row-stochastic kernel and two different histories of
equal length. For every question about two continuations of at most two steps on one noise, every
number between `pairLow` and `pairHigh` is the mean under some sampler with this kernel. -/
theorem pairRangeAttained : PairRangeAttained.{u} := by
  intro V _ _ K hK c m hm h h' len ne r hr
  obtain ⟨M, hM, low⟩ := exists_tables_eq_pairLow hK c hm len ne
  obtain ⟨N, hN, high⟩ := exists_tables_eq_pairHigh hK c hm len ne
  exact exists_sampler_of_mem_Icc hK hM hN c len (by rwa [low, high])

end WhichStep.Replay
