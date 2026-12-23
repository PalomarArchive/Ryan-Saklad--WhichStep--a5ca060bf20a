module

public import WhichStep.Replay.TokenClasses
public import WhichStep.Replay.TwoWorldsRanking
public import WhichStep.Replay.TwoWorldsShort

/-! # Unlikely tokens: the recursion on classes is right up to a small error

The tokens fall into a few classes, the class of the next token depends only on the classes of the
earlier ones, and a question about two runs asks only for the classes. When every single token is
unlikely, the values that the question has under samplers fill the interval between the two ends of
the recursion on classes, up to a small error at each end. This holds for every number of steps
(`unlikelyTokensRange`, `unlikelyTokensRangeAttained`).

*Why.* The recursion pairs the two runs by a joint law at every pair of histories. A sampler has one
answer for each history, so it can follow the recursion if every history of the second run is paired
with only one class history of the first run, its partner. For this the next token of the second run
has to determine the next class of the first run. In an extreme joint law only few tokens are split
among several classes, and an unlikely token that is split costs little.

* `HasPartners`: at one step every joint law can be replaced, at no higher cost, by one in which the
  second outcome determines the first, up to the probability `δ`.
* `hasPartners_of_le`: if no outcome of the second law has a probability above `η` and the first law
  has `s` possible outcomes, then `δ = (s - 1) * η / 2` is enough.
* `exists_sampler_near_pairLow`, `exists_sampler_near_pairHigh`: with partners at every step but the
  last, some samplers come close to the two ends of the recursion on classes.
* `exists_pairValues_eq_Icc`: the values that occur form a closed interval, for every kernel, every
  question and every number of steps.
* `exists_pairValues_near`: with partners at every step but the last this interval is that of the
  recursion on classes, up to an error at each end. For a question with values between `0` and `1`
  the error is at most `δ` for each of these steps.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Probability (IsCoupling IsProbVec IsRowStochastic isProbVec_pushMass pushMass
  pushMass_id)
open Basic.Sampling (IsCalibrated MeasurableFibres isCoupling_sharedNoiseTable sharedNoiseTable
  uniformRank)
open Basic.Sequence (TokenKernel)
open Basic.Coupling (lift_outcome_table mem_transport outcomeTable_integral supportGraph transport
  transport_convexHull_vertices transport_vertex_forest)
open Basic.Compatibility (tablePolytope tablePolytope_compact)

universe u v

/-! ### One step: an unlikely token has almost one partner -/

section Partners

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] {p : X → ℝ} {q : Y → ℝ}

/-- **The second outcome almost determines the first.** For every cost and every joint law `J` of
`p` and `q` there is a joint law `L` of them that costs at most as much and has the following
property. Up to an event of probability at most `δ`, the first outcome is a function `ρ` of the
second. -/
def HasPartners (p : X → ℝ) (q : Y → ℝ) (δ : ℝ) : Prop :=
  ∀ w J : X → Y → ℝ, IsCoupling p q J → ∃ L, IsCoupling p q L ∧
    ∑ x, ∑ y, L x y * w x y ≤ ∑ x, ∑ y, J x y * w x y ∧
      ∃ ρ : Y → X, ∑ x, ∑ y, (if x = ρ y then 0 else L x y) ≤ δ

/-- A larger loss is allowed as well. -/
theorem HasPartners.mono {δ δ' : ℝ} (partners : HasPartners p q δ) (le : δ ≤ δ') :
    HasPartners p q δ' := fun w J hJ => by
  obtain ⟨L, hL, cheap, ρ, loss⟩ := partners w J hJ
  exact ⟨L, hL, cheap, ρ, loss.trans le⟩

/-- **An extreme joint law has few cells.** It has fewer cells with a positive probability than its
two marginals have possible outcomes together, because these cells are the edges of a forest. -/
theorem card_pos_add_one_le_of_extreme [DecidableEq Y] (hp : IsProbVec p) {m : X × Y → ℝ}
    (vertex : m ∈ (transport p q).extremePoints ℝ) :
    (Finset.univ.filter fun r => 0 < m r).card + 1 ≤
      (Finset.univ.filter fun x => 0 < p x).card + (Finset.univ.filter fun y => 0 < q y).card := by
  have coupled := (mem_transport p q hp.sum_eq_one m).mp vertex.1
  have left {r : X × Y} (pos : 0 < m r) : 0 < p r.1 := pos.trans_le (coupled.le_left r.1 r.2)
  have right {r : X × Y} (pos : 0 < m r) : 0 < q r.2 := pos.trans_le (coupled.le_right r.1 r.2)
  let e : {x // 0 < p x} ⊕ {y // 0 < q y} ↪ X ⊕ Y :=
    ⟨Sum.map Subtype.val Subtype.val,
      Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩⟩
  have some : Nonempty ({x // 0 < p x} ⊕ {y // 0 < q y}) := by
    by_contra none
    have zero (x : X) : p x = 0 :=
      le_antisymm (not_lt.mp fun pos => none ⟨.inl ⟨x, pos⟩⟩) (hp.nonneg x)
    have := hp.sum_eq_one
    simp [zero] at this
  have count := ((transport_vertex_forest p q hp.sum_eq_one vertex).of_comap
    e).ncard_edgeSet_add_one_le_card
  let edge : {r // 0 < m r} → ((supportGraph m).comap e).edgeSet := fun r =>
    ⟨s(.inl ⟨r.1.1, left r.2⟩, .inr ⟨r.1.2, right r.2⟩), r.2⟩
  have injective : Function.Injective edge := by
    rintro ⟨⟨x, y⟩, pos⟩ ⟨⟨x', y'⟩, pos'⟩ eq
    simpa [edge] using congrArg Subtype.val eq
  have cells := Nat.card_le_card_of_injective edge injective
  rw [Nat.card_coe_set_eq] at cells
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_subtype] at cells count
  omega

omit [DecidableEq X] in
/-- Let a finite mass have `d` atoms. At most `(d - 1) / 2` times the mass lies outside the largest
atom. -/
private theorem two_mul_rest_le {x : X → ℝ} (nonneg : ∀ i, 0 ≤ x i) {i : X}
    (most : ∀ j, x j ≤ x i) : 2 * (∑ j, x j - x i) ≤
      ((Finset.univ.filter fun j => 0 < x j).card - 1) * ∑ j, x j := by
  have le : ∑ j, x j ≤ (Finset.univ.filter fun j => 0 < x j).card * x i := by
    rw [← Finset.sum_filter_of_ne (p := fun j => 0 < x j)
      fun j _ ne => lt_of_le_of_ne (nonneg j) ne.symm, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun j _ => most j
  have total : 0 ≤ ∑ j, x j := Finset.sum_nonneg fun j _ => nonneg j
  have here := nonneg i
  generalize (Finset.univ.filter fun j => 0 < x j).card = d at le ⊢
  rcases d with _ | _ | _ | d
  · push_cast at le ⊢
    linarith
  · push_cast at le ⊢
    linarith
  · push_cast at le ⊢
    linarith
  · push_cast at le ⊢
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) total]

/-- **An unlikely token has almost one partner.** If no outcome of `q` has a probability above `η`,
then every joint law of `p` and `q` can be replaced, at no higher cost, by one in which the first
outcome is a function of the second up to the probability `(s - 1) * η / 2`. Here `s` is the number
of possible outcomes of `p`, so nothing is lost when the first outcome is certain. An extreme joint
law splits at most `s - 1` outcomes of `q` among several outcomes of `p`, where an outcome that is
split in `d` parts counts `d - 1` times. -/
theorem hasPartners_of_le (hp : IsProbVec p) {η : ℝ} (small : ∀ y, q y ≤ η) :
    HasPartners p q (((Finset.univ.filter fun x => 0 < p x).card - 1) * η / 2) := by
  classical
  intro w J hJ
  have hX : Nonempty X := hp.nonempty
  have hq : IsProbVec q := ⟨fun y => hJ.transpose.left_nonneg y,
    hJ.sum_eq.symm.trans hp.sum_eq_one⟩
  have η_nonneg : 0 ≤ η := by
    obtain ⟨y⟩ := hq.nonempty
    exact (hq.nonneg y).trans (small y)
  -- some extreme joint law is at least as cheap
  have mem : (fun r : X × Y => J r.1 r.2) ∈ convexHull ℝ ((transport p q).extremePoints ℝ) := by
    rw [transport_convexHull_vertices]
    exact (mem_transport p q hp.sum_eq_one _).mpr hJ
  let cost : (X × Y → ℝ) →ₗ[ℝ] ℝ := ∑ r, w r.1 r.2 • LinearMap.proj r
  have cost_apply (m : X × Y → ℝ) : cost m = ∑ x, ∑ y, m (x, y) * w x y := by
    simp [cost, Fintype.sum_prod_type, mul_comm]
  obtain ⟨m, vertex, le⟩ := (cost.concaveOn convex_univ).exists_le_of_mem_convexHull
    (subset_univ _) mem
  rw [cost_apply, cost_apply] at le
  have coupled := (mem_transport p q hp.sum_eq_one m).mp vertex.1
  choose ρ most using fun y => Finite.exists_max fun x => m (x, y)
  refine ⟨fun x y => m (x, y), coupled, le, ρ, ?_⟩
  -- count the cells column by column
  let parts (y : Y) : ℕ := (Finset.univ.filter fun x => 0 < m (x, y)).card
  have cells : ((Finset.univ.filter fun r => 0 < m r).card : ℝ) = ∑ y, (parts y : ℝ) := by
    simp only [parts, Finset.card_filter, Fintype.sum_prod_type_right, Nat.cast_sum]
  have few : ((Finset.univ.filter fun r => 0 < m r).card : ℝ) + 1 ≤
      (Finset.univ.filter fun x => 0 < p x).card + (Finset.univ.filter fun y => 0 < q y).card := by
    exact_mod_cast card_pos_add_one_le_of_extreme hp vertex
  have possible : ((Finset.univ.filter fun y => 0 < q y).card : ℝ) =
      ∑ y, if 0 < q y then (1 : ℝ) else 0 := by
    rw [Finset.card_filter]
    push_cast
    rfl
  have column (y : Y) : 2 * ∑ x, (if x = ρ y then 0 else m (x, y)) ≤
      (parts y - if 0 < q y then (1 : ℝ) else 0) * η := by
    have rest : ∑ x, (if x = ρ y then 0 else m (x, y)) = ∑ x, m (x, y) - m (ρ y, y) := by
      rw [eq_sub_iff_add_eq, ← Finset.sum_erase_add _ _ (Finset.mem_univ (ρ y)),
        ← Finset.sum_erase_add _ (fun x => m (x, y)) (Finset.mem_univ (ρ y))]
      simp only [ite_true, add_zero]
      congr 1
      exact Finset.sum_congr rfl fun x hx => ite_eq_right (Finset.ne_of_mem_erase hx)
    have bound := two_mul_rest_le (fun x => coupled.nonneg x y) (most y)
    rw [coupled.col y] at bound
    rw [rest, coupled.col y]
    by_cases pos : 0 < q y
    · rw [ite_eq_left pos]
      refine bound.trans (mul_le_mul_of_nonneg_left (small y) ?_)
      have : 0 < parts y := by
        rw [← coupled.col y] at pos
        obtain ⟨x, -, hx⟩ := Finset.exists_lt_of_sum_lt
          (f := fun _ => (0 : ℝ)) (by simpa using pos)
        exact Finset.card_pos.mpr ⟨x, by simpa using hx⟩
      exact sub_nonneg.mpr (by exact_mod_cast this)
    · have zero : q y = 0 := le_antisymm (not_lt.mp pos) (hq.nonneg y)
      have none (x : X) : m (x, y) = 0 := coupled.eq_zero_of_right_eq_zero zero x
      simp [zero, none, parts]
  have sum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => column y
  rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib, ← cells, ← possible] at sum
  rw [Finset.sum_comm]
  have := mul_le_mul_of_nonneg_right (show ((Finset.univ.filter fun r => 0 < m r).card : ℝ) -
    (Finset.univ.filter fun y => 0 < q y).card ≤
      (Finset.univ.filter fun x => 0 < p x).card - 1 by linarith) η_nonneg
  linarith

end Partners

/-! ### Two answers with a given joint law -/

section Answers

variable {V : Type*} [Fintype V] {E : Type*} [Fintype E] {p : E → ℝ} {q : V → ℝ} {L : E → V → ℝ}

/-- **A second number realises any joint law.** The answer `z` reads the first of two independent
uniform numbers and has the law `p`. For every joint law `L` of `p` and `q` some answer to both
numbers has the law `q` and has the joint law `L` with `z`. -/
theorem exists_answer_of_coupling (hL : IsCoupling p q L) {z : ℝ → E}
    (fibres : MeasurableFibres z) (law : IsCalibrated uniformRank z p) :
    ∃ d : ℝ × ℝ → V, MeasurableFibres d ∧ IsCalibrated (uniformRank.prod uniformRank) d q ∧
      sharedNoiseTable (uniformRank.prod uniformRank) (fun x => z x.1) d = L := by
  have hq : IsProbVec q := ⟨fun b => hL.transpose.left_nonneg b,
    hL.sum_eq.symm.trans (law.isProbVec fibres).sum_eq_one⟩
  have hV : Nonempty V := hq.nonempty
  obtain ⟨R, hR, eq, -⟩ := hL.exists_isRowStochastic_jointMass
  choose e fe le _ using fun i => exists_ranked_answer (hR i) 0
  have cell (i : E) (b : V) : {x : ℝ × ℝ | z x.1 = i ∧ e (z x.1) x.2 = b} =
      {s | z s = i} ×ˢ {t | e i t = b} := by
    ext x
    simp only [mem_ofPred_eq, mem_prod]
    exact and_congr_right fun hx => by rw [hx]
  have fz : MeasurableFibres fun x : ℝ × ℝ => z x.1 := fun i => measurable_fst (fibres i)
  have fd : MeasurableFibres fun x : ℝ × ℝ => e (z x.1) x.2 := by
    intro b
    have split : {x : ℝ × ℝ | e (z x.1) x.2 = b} =
        ⋃ i, {x : ℝ × ℝ | z x.1 = i ∧ e (z x.1) x.2 = b} := by
      ext x
      simp
    rw [split]
    exact MeasurableSet.iUnion fun i => by
      rw [cell]
      exact (fibres i).prod (fe i b)
  have table : sharedNoiseTable (uniformRank.prod uniformRank) (fun x => z x.1)
      (fun x => e (z x.1) x.2) = L := by
    funext i b
    rw [sharedNoiseTable, cell, measureReal_prod_prod, law i, le i b, eq]
    rfl
  refine ⟨_, fd, fun b => ?_, table⟩
  have col := (isCoupling_sharedNoiseTable (μ := uniformRank.prod uniformRank) fz fd).col b
  rw [table, hL.col b] at col
  exact col.symm

end Answers

/-! ### Bounds for the recursion and for samplers -/

section Bounds

variable {V : Type u} [Fintype V] {K : TokenKernel V}

/-- If a question has values of at least `lo` on complete runs, then so has the lower end of the
recursion. -/
private theorem le_pairLow (hK : IsRowStochastic K) {c : List V → List V → ℝ} {lo : ℝ} {T : ℕ}
    (le : ∀ g g', g.length = T → g'.length = T → lo ≤ c g g') (n : ℕ) :
    ∀ g g' : List V, g.length + n = T → g'.length + n = T →
      lo ≤ pairLow (fun g => {K g}) (fun g => {K g}) c n g g' := by
  classical
  induction n with
  | zero => exact fun g g' hg hg' => le g g' hg hg'
  | succ n ih =>
    intro g g' hg hg'
    obtain ⟨J, hJ, eq⟩ := exists_coupling_pairLow_kernel hK c n g g'
    calc lo = ∑ a, ∑ b, J a b * lo := by
          simp only [← Finset.sum_mul, hJ.total, (hK g).sum_eq_one, one_mul]
      _ ≤ _ := by
          rw [eq]
          exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left (ih _ _ (by simp; omega) (by simp; omega)) (hJ.nonneg a b)

/-- If a question has values of at most `hi` on complete runs, then so has its mean under every
sampler. -/
private theorem pairMean_le {U : Type v} [MeasurableSpace U] {μ : Measure U}
    [IsProbabilityMeasure μ] {f : List V → U → V} (fibres : ∀ g, MeasurableFibres (f g))
    {c : List V → List V → ℝ} {hi : ℝ} {T : ℕ}
    (le : ∀ g g', g.length = T → g'.length = T → c g g' ≤ hi) (n : ℕ) :
    ∀ g g' : List V, g.length + n = T → g'.length + n = T → pairMean μ f c n g g' ≤ hi := by
  induction n with
  | zero => exact fun g g' hg hg' => by simpa [pairMean] using le g g' hg hg'
  | succ n ih =>
    intro g g' hg hg'
    have coupled := isCoupling_sharedNoiseTable (μ := μ) (fibres g) (fibres g')
    have law : IsCalibrated μ (f g) fun a => μ.real {u | f g u = a} := fun _ => rfl
    rw [pairMean_succ_eq_sum fibres]
    calc _ ≤ ∑ a, ∑ b, sharedNoiseTable μ (f g) (f g') a b * hi :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left (ih _ _ (by simp; omega) (by simp; omega))
              (coupled.nonneg a b)
      _ = hi := by
          simp only [← Finset.sum_mul, coupled.total, (law.isProbVec (fibres g)).sum_eq_one,
            one_mul]

/-- Exchanging the two runs and the two arguments of the question does not change the lower end. -/
theorem pairLow_swap (Q Q' : List V → Set (V → ℝ)) (c : List V → List V → ℝ) (n : ℕ)
    (g g' : List V) : pairLow Q Q' c n g g' = pairLow Q' Q (fun g g' => c g' g) n g' g := by
  induction n generalizing g g' with
  | zero => rfl
  | succ n ih =>
    rw [pairLow, pairLow]
    congr 1
    ext r
    constructor <;>
    · rintro ⟨p, hp, q, hq, J, hJ, rfl⟩
      refine ⟨q, hq, p, hp, fun b b' => J b' b, hJ.transpose, ?_⟩
      rw [Finset.sum_comm]
      simp only [ih]

end Bounds

/-! ### A sampler near the lower end -/

section Sampler

variable {V : Type u} {C : Type v} [Fintype V] [Fintype C] [DecidableEq C] {cls : V → C}
  {K : TokenKernel V} {k : TokenKernel C}

/-- **Partners at every step.** Two runs start from `h` and `h'`. At each of the next `n` steps
every joint law of the next class of the first run and the next token of the second run can be
replaced, at no higher cost, by one in which the token determines the class up to the probability
`δ` (`HasPartners`). -/
def StepsHavePartners (cls : V → C) (K : TokenKernel V) (δ : ℝ) (h h' : List V) (n : ℕ) : Prop :=
  ∀ g g', h <+: g → h' <+: g' → g.length = g'.length → g.length < h.length + n →
    HasPartners (pushMass cls (K g)) (K g') δ

/-- **Unlikely tokens have partners.** If at each of the next `n` steps no single token of the
second run has a probability above `η`, then the two runs have partners at these steps, up to the
probability `(q - 1) * η / 2`. Here `q` is the number of classes. -/
theorem HasUnlikelyTokens.stepsHavePartners (hK : IsRowStochastic K) {η : ℝ} {h h' : List V}
    {n : ℕ} (unlikely : HasUnlikelyTokens K η h' n) (len : h.length = h'.length) :
    StepsHavePartners cls K ((Fintype.card C - 1) * η / 2) h h' n := by
  intro g g' _ start same short
  have small := unlikely g' start (by omega)
  have η_nonneg : 0 ≤ η := by
    obtain ⟨a⟩ := (hK g').nonempty
    exact ((hK g').nonneg a).trans (small a)
  refine (hasPartners_of_le (isProbVec_pushMass cls (hK g)) small).mono ?_
  have all : ((Finset.univ.filter fun e => 0 < pushMass cls (K g) e).card : ℝ) ≤
      Fintype.card C := by
    exact_mod_cast Finset.card_le_univ _
  have := mul_le_mul_of_nonneg_right (sub_le_sub_right all 1) η_nonneg
  linarith

/-- **An answer and its class.** Let `z` give the class of the answer `a` almost surely. Then the
joint law of `z` and a second answer `b` comes from the joint law of `a` and `b`. -/
private theorem sum_sharedNoiseTable_class {W : Type*} [Fintype W] {U : Type*} [MeasurableSpace U]
    {μ : Measure U} [IsFiniteMeasure μ] {a : U → V} {b : U → W} {z : U → C}
    (fibres : MeasurableFibres a) (fibres' : MeasurableFibres b) (same : ∀ᵐ u ∂μ, cls (a u) = z u)
    (F : C → W → ℝ) : ∑ x, ∑ y, sharedNoiseTable μ a b x y * F (cls x) y =
      ∑ e, ∑ y, sharedNoiseTable μ z b e y * F e y := by
  classical
  have push (e : C) (y : W) : sharedNoiseTable μ z b e y =
      ∑ x, if cls x = e then sharedNoiseTable μ a b x y else 0 := by
    have swap : ({u | z u = e ∧ b u = y} : Set U) =ᵐ[μ] {u | cls (a u) = e ∧ b u = y} := by
      filter_upwards [same] with u hu
      rw [hu]
    have split : {u | cls (a u) = e ∧ b u = y} =
        ⋃ x ∈ Finset.univ.filter fun x => cls x = e, {u | a u = x ∧ b u = y} := by
      ext u
      simp
    have apart : ((Finset.univ.filter fun x => cls x = e : Finset V) : Set V).PairwiseDisjoint
        fun x => {u | a u = x ∧ b u = y} := fun x _ x' _ ne =>
      Set.disjoint_left.mpr fun u hu hu' => ne (hu.1.symm.trans hu'.1)
    rw [sharedNoiseTable, measureReal_congr swap, split,
      measureReal_biUnion_finset apart fun x _ => (fibres x).inter (fibres' y), Finset.sum_filter]
    rfl
  simp only [push, Finset.sum_mul, ite_mul, zero_mul]
  symm
  calc ∑ e, ∑ y, ∑ x, (if cls x = e then sharedNoiseTable μ a b x y * F e y else 0)
      = ∑ y, ∑ e, ∑ x, (if cls x = e then sharedNoiseTable μ a b x y * F e y else 0) :=
        Finset.sum_comm
    _ = ∑ y, ∑ x, ∑ e, (if cls x = e then sharedNoiseTable μ a b x y * F e y else 0) :=
        Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ y, ∑ x, sharedNoiseTable μ a b x y * F (cls x) y := by simp
    _ = _ := Finset.sum_comm

/-- **One step of the bound.** Let `z` give the class of the answer `a` almost surely, and let `v`
be the values after the next two tokens. If the class of the first token is the partner `ρ y` of the
second token `y`, then `v` exceeds `w` by at most `s * R`, and otherwise by at most `(s + 1) * R`.
If `z` differs from the partner of the answer `b` with a probability of at most `δ`, then the mean
of `v` exceeds that of `w` by at most `(s + δ) * R`. -/
private theorem sum_le_of_partner {U : Type*} [MeasurableSpace U] {μ : Measure U}
    [IsProbabilityMeasure μ] {a b : U → V} {z : U → C} (fibres : MeasurableFibres a)
    (fibres' : MeasurableFibres b) (fibres_z : MeasurableFibres z)
    (same : ∀ᵐ u ∂μ, cls (a u) = z u) {v : V → V → ℝ} {w : C → V → ℝ} {ρ : V → C} {s δ R : ℝ}
    (hR : 0 ≤ R) (each : ∀ x y, v x y ≤ w (cls x) y + (s + if cls x = ρ y then 0 else 1) * R)
    (loss : ∑ e, ∑ y, (if e = ρ y then 0 else sharedNoiseTable μ z b e y) ≤ δ) :
    ∑ x, ∑ y, sharedNoiseTable μ a b x y * v x y ≤
      ∑ e, ∑ y, sharedNoiseTable μ z b e y * w e y + (s + δ) * R := by
  have total : ∑ e, ∑ y, sharedNoiseTable μ z b e y = 1 :=
    (isCoupling_sharedNoiseTable fibres_z fibres').total.trans
      (IsCalibrated.isProbVec fibres_z fun _ => rfl).sum_eq_one
  have term (e : C) (y : V) : sharedNoiseTable μ z b e y *
      (w e y + (s + if e = ρ y then 0 else 1) * R) = sharedNoiseTable μ z b e y * w e y +
        sharedNoiseTable μ z b e y * (s * R) +
          (if e = ρ y then 0 else sharedNoiseTable μ z b e y) * R := by
    split_ifs <;> ring
  calc ∑ x, ∑ y, sharedNoiseTable μ a b x y * v x y
      ≤ ∑ x, ∑ y, sharedNoiseTable μ a b x y *
          (w (cls x) y + (s + if cls x = ρ y then 0 else 1) * R) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (each x y)
            ((isCoupling_sharedNoiseTable fibres fibres').nonneg x y)
    _ = ∑ e, ∑ y, sharedNoiseTable μ z b e y *
          (w e y + (s + if e = ρ y then 0 else 1) * R) :=
        sum_sharedNoiseTable_class fibres fibres' same
          fun e y => w e y + (s + if e = ρ y then 0 else 1) * R
    _ = ∑ e, ∑ y, sharedNoiseTable μ z b e y * w e y + s * R +
          (∑ e, ∑ y, if e = ρ y then 0 else sharedNoiseTable μ z b e y) * R := by
        simp only [term, Finset.sum_add_distrib, ← Finset.sum_mul, total, one_mul]
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right loss hR
        linarith

omit [Fintype V] [Fintype C] [DecidableEq C] in
/-- Every history of one run gets a partner in the other run. The partner of `h'` is `start`, and
one more token adds one more class to the partner. -/
private theorem exists_partner (next : List C → List V → V → C) (start : List C) (h' : List V) :
    ∃ partner : List V → List C, partner h' = start ∧
      ∀ g b, h' <+: g → partner (g ++ [b]) = partner g ++ [next (partner g) g b] := by
  classical
  let partner : List V → List C := fun g => List.reverseRecOn g start fun l b ih =>
    if l ++ [b] = h' then start else ih ++ [next ih l b]
  have concat (l : List V) (b : V) : partner (l ++ [b]) =
      if l ++ [b] = h' then start else partner l ++ [next (partner l) l b] :=
    List.reverseRecOn_concat _ _ _ _
  refine ⟨partner, ?_, fun g b long => ?_⟩
  · rcases List.eq_nil_or_concat' h' with rfl | ⟨l, b, rfl⟩
    · exact List.reverseRecOn_nil _ _
    · rw [concat, ite_eq_left rfl]
  · rw [concat, ite_eq_right]
    intro eq
    have := long.length_le
    rw [← eq, List.length_append, List.length_singleton] at this
    omega

/-- The lower end of the recursion on classes is attained by a joint law of the next class of one
run and the next token of the other run. -/
private theorem exists_coupling_class_token (hK : IsRowStochastic K)
    (classes : IsClassKernel cls K k) (c : List C → List C → ℝ) (n : ℕ) (g g' : List V) :
    ∃ L, IsCoupling (k (g.map cls)) (K g') L ∧
      ∑ e, ∑ b, L e b * pairLow (fun g => {k g}) (fun g => {k g}) c n (g.map cls ++ [e])
          (g'.map cls ++ [cls b]) =
        pairLow (fun g => {k g}) (fun g => {k g}) c (n + 1) (g.map cls) (g'.map cls) := by
  obtain ⟨p, hp, q, hq, J, hJ, eq⟩ := exists_coupling_pairLow (Q := fun g => {k g})
    (Q' := fun g => {k g}) (h := g.map cls) (h' := g'.map cls) isCompact_singleton
    isCompact_singleton (singleton_nonempty _) (singleton_nonempty _)
    (by rintro _ rfl; exact classes.isProbVec hK g)
    (by rintro _ rfl; exact classes.isProbVec hK g') c n
  obtain rfl := mem_singleton_iff.mp hp
  obtain rfl := mem_singleton_iff.mp hq
  obtain ⟨L, hL, rfl⟩ := lift_outcome_table id cls (classes.isProbVec hK g).nonneg (hK g').nonneg
    (T := J) (by rwa [pushMass_id, classes g'])
  refine ⟨L, hL, ?_⟩
  rw [eq, outcomeTable_integral id cls L fun e d => pairLow (fun g => {k g}) (fun g => {k g}) c n
    (g.map cls ++ [e]) (g'.map cls ++ [d])]
  rfl

/-- **An answer of a given class.** Let `z` read one uniform number and have the law of the next
class after `g`. Then some answer to two uniform numbers has the law of the next token after `g`,
and its class is almost surely the value of `z` at the first number. -/
private theorem exists_answer_of_class (hK : IsRowStochastic K) (classes : IsClassKernel cls K k)
    (g : List V) {z : ℝ → C} (fibres : MeasurableFibres z)
    (law : IsCalibrated uniformRank z (k (g.map cls))) :
    ∃ a : ℝ × ℝ → V, MeasurableFibres a ∧ IsCalibrated (uniformRank.prod uniformRank) a (K g) ∧
      ∀ᵐ x ∂uniformRank.prod uniformRank, cls (a x) = z x.1 := by
  have graph : IsCoupling (k (g.map cls)) (K g) fun e x => if cls x = e then K g x else 0 := by
    refine ⟨fun e x => ?_, fun e => ?_, fun x => by simp⟩
    · split_ifs
      · exact (hK g).nonneg x
      · exact le_rfl
    · rw [← classes g]
      rfl
  obtain ⟨a, fibres_a, law_a, table⟩ := exists_answer_of_coupling graph fibres law
  refine ⟨a, fibres_a, law_a, ?_⟩
  have cell (e : C) (y : V) : ∀ᵐ x ∂uniformRank.prod uniformRank,
      z x.1 = e → a x = y → cls y = e := by
    by_cases same : cls y = e
    · exact Filter.Eventually.of_forall fun _ _ _ => same
    · have none := congrFun (congrFun table e) y
      rw [ite_eq_right same, sharedNoiseTable, measureReal_eq_zero_iff] at none
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp none] with x hx hz ha
      exact (hx ⟨hz, ha⟩).elim
  filter_upwards [ae_all_iff.mpr fun e => ae_all_iff.mpr (cell e)] with x hx
  exact hx _ _ rfl rfl

/-- **An answer with a partner.** Let `z` read one uniform number and have the law of the next class
after `g`, and let `n` tokens be left after the next one. Then some answer `b` to two uniform
numbers has the law of the next token after `g'`, and together with `z` it is at least as good as
the lower end of the recursion on classes. If the two laws have partners up to `δ` and `n` is not
`0`, then `z` is a function `ρ` of `b`, up to the probability `δ`. -/
private theorem exists_answer_of_partner (hK : IsRowStochastic K) (classes : IsClassKernel cls K k)
    (c : List C → List C → ℝ) (n : ℕ) (g g' : List V) {δ : ℝ}
    (partners : n ≠ 0 → HasPartners (k (g.map cls)) (K g') δ) {z : ℝ → C}
    (fibres : MeasurableFibres z) (law : IsCalibrated uniformRank z (k (g.map cls))) :
    ∃ (b : ℝ × ℝ → V) (ρ : V → C), MeasurableFibres b ∧
      IsCalibrated (uniformRank.prod uniformRank) b (K g') ∧
      ∑ e, ∑ y, sharedNoiseTable (uniformRank.prod uniformRank) (fun x => z x.1) b e y *
          pairLow (fun g => {k g}) (fun g => {k g}) c n (g.map cls ++ [e])
            (g'.map cls ++ [cls y]) ≤
        pairLow (fun g => {k g}) (fun g => {k g}) c (n + 1) (g.map cls) (g'.map cls) ∧
      (n ≠ 0 → ∑ e, ∑ y, (if e = ρ y then 0 else
        sharedNoiseTable (uniformRank.prod uniformRank) (fun x => z x.1) b e y) ≤ δ) := by
  obtain ⟨J, hJ, eq⟩ := exists_coupling_class_token hK classes c n g g'
  by_cases last : n = 0
  · obtain ⟨b, fibres_b, law_b, table⟩ := exists_answer_of_coupling hJ fibres law
    obtain ⟨e⟩ := (classes.isProbVec hK g).nonempty
    exact ⟨b, fun _ => e, fibres_b, law_b, by rw [table, eq], fun more => (more last).elim⟩
  · obtain ⟨L, hL, le, ρ, loss⟩ := partners last (fun e y => pairLow (fun g => {k g})
      (fun g => {k g}) c n (g.map cls ++ [e]) (g'.map cls ++ [cls y])) J hJ
    obtain ⟨b, fibres_b, law_b, table⟩ := exists_answer_of_coupling hL fibres law
    exact ⟨b, ρ, fibres_b, law_b, by rw [table]; exact le.trans eq.le,
      fun _ => by rw [table]; exact loss⟩

/-- **A sampler near the lower end.** This is `exists_sampler_near_pairLow` when the tokens of the
second run have partners. The first of the two uniform numbers of a step gives the next class of
every class history of the first run. A history of the first run uses the second number to draw a
token of this class. A history of the second run uses it to draw a token that fits the class of its
partner. -/
private theorem exists_sampler_of_partners [DecidableEq V] (hK : IsRowStochastic K)
    (classes : IsClassKernel cls K k) {c : List C → List C → ℝ} {lo hi : ℝ} {m : ℕ}
    {h h' : List V} (range : ∀ g g' : List C, g.length = h.length + m → g'.length = h.length + m →
      c g g' ∈ Icc lo hi) (len : h.length = h'.length) (ne : h ≠ h') {δ : ℝ}
    (partners : StepsHavePartners cls K δ h h' (m - 1)) :
    ∃ f : List V → ℝ × ℝ → V, IsSampler K (h.length + m) (uniformRank.prod uniformRank) f ∧
      pairMean (uniformRank.prod uniformRank) f (fun g g' => c (g.map cls) (g'.map cls)) m h h' ≤
        pairLow (fun g => {k g}) (fun g => {k g}) c m (h.map cls) (h'.map cls) +
          (m - 1 : ℕ) * δ * (hi - lo) := by
  have hV : Nonempty V := (hK []).nonempty
  have hC : Nonempty C := hV.map cls
  have width : 0 ≤ hi - lo := by
    obtain ⟨e⟩ := hC
    have some := range (List.replicate (h.length + m) e) (List.replicate (h.length + m) e)
      (by simp) (by simp)
    exact sub_nonneg.mpr (some.1.trans some.2)
  have apart (g : List V) (start : h <+: g) : ¬ h' <+: g := fun start' =>
    ne ((List.prefix_of_prefix_length_le start start' len.le).eq_of_length len)
  -- the first number gives the next class of the first run
  have read (γ : List C) : ∃ z : ℝ → C, MeasurableFibres z ∧
      ∀ g : List V, g.map cls = γ → IsCalibrated uniformRank z (k γ) := by
    by_cases some : ∃ g : List V, g.map cls = γ
    · obtain ⟨g, rfl⟩ := some
      obtain ⟨z, fibres, law, -⟩ := exists_ranked_answer (classes.isProbVec hK g) 0
      exact ⟨z, fibres, fun _ _ => law⟩
    · exact ⟨fun _ => Classical.arbitrary C, fun _ => MeasurableSet.const _,
        fun g eq => (some ⟨g, eq⟩).elim⟩
  choose z fibres_z law_z using read
  -- the answers of the first run
  choose A fibres_A law_A class_A using fun g => exists_answer_of_class hK classes g
    (fibres_z (g.map cls)) (law_z _ g rfl)
  -- the answers of the second run, for every history and every possible partner
  have second (γ : List C) (g' : List V) : ∃ (B : ℝ × ℝ → V) (ρ : V → C), MeasurableFibres B ∧
      IsCalibrated (uniformRank.prod uniformRank) B (K g') ∧ ∀ (g : List V) (n : ℕ),
        g.map cls = γ → h <+: g → h' <+: g' → g.length = g'.length →
        g.length + (n + 1) = h.length + m →
        ∑ e, ∑ y, sharedNoiseTable (uniformRank.prod uniformRank) (fun x => z γ x.1) B e y *
            pairLow (fun g => {k g}) (fun g => {k g}) c n (γ ++ [e]) (g'.map cls ++ [cls y]) ≤
          pairLow (fun g => {k g}) (fun g => {k g}) c (n + 1) γ (g'.map cls) ∧
        (n ≠ 0 → ∑ e, ∑ y, (if e = ρ y then 0 else
          sharedNoiseTable (uniformRank.prod uniformRank) (fun x => z γ x.1) B e y) ≤ δ) := by
    by_cases some : ∃ g : List V, g.map cls = γ ∧ h <+: g ∧ h' <+: g' ∧ g.length = g'.length ∧
        g.length < h.length + m
    · obtain ⟨g, rfl, start, start', same, short⟩ := some
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt short
      obtain ⟨B, ρ, fibres, law, good⟩ := exists_answer_of_partner hK classes c n g g' (δ := δ)
        (fun more => by
          rw [← classes g]
          exact partners g g' start start' same (by omega))
        (fibres_z (g.map cls)) (law_z _ g rfl)
      refine ⟨B, ρ, fibres, law, fun g₁ n₁ _ _ _ same₁ short₁ => ?_⟩
      obtain rfl : n₁ = n := by omega
      exact good
    · exact ⟨A g', fun _ => Classical.arbitrary C, fibres_A g', law_A g',
        fun g n eq start start' same short => (some ⟨g, eq, start, start', same, by omega⟩).elim⟩
  choose B ρ fibres_B law_B good using second
  obtain ⟨partner, partner_start, partner_next⟩ := exists_partner ρ (h.map cls) h'
  let f : List V → ℝ × ℝ → V := fun g => if h' <+: g then B (partner g) g else A g
  have f_first (g : List V) (start : ¬ h' <+: g) : f g = A g := ite_eq_right start
  have f_second (g : List V) (start : h' <+: g) : f g = B (partner g) g := ite_eq_left start
  have sampler : IsSampler K (h.length + m) (uniformRank.prod uniformRank) f := by
    refine ⟨fun g => ?_, fun g _ => ?_⟩ <;> by_cases start : h' <+: g
    · rw [f_second g start]
      exact fibres_B _ _
    · rw [f_first g start]
      exact fibres_A g
    · rw [f_second g start]
      exact law_B _ _
    · rw [f_first g start]
      exact law_A g
  refine ⟨f, sampler, ?_⟩
  -- the bound for every history of the first run and every history of the second run it belongs to
  have bound (n : ℕ) : ∀ g g', h <+: g → h' <+: g' → g.length = g'.length →
      g.length + n = h.length + m → g.map cls = partner g' →
      pairMean (uniformRank.prod uniformRank) f (fun g g' => c (g.map cls) (g'.map cls)) n g g' ≤
        pairLow (fun g => {k g}) (fun g => {k g}) c n (g.map cls) (g'.map cls) +
          (n - 1 : ℕ) * δ * (hi - lo) := by
    induction n with
    | zero =>
      intro g g' _ _ _ _ _
      simp [pairMean, pairLow]
    | succ n ih =>
      intro g g' start start' same short eq
      obtain ⟨cheap, loss⟩ := good (g.map cls) g' g n rfl start start' same short
      have fibres : MeasurableFibres fun x : ℝ × ℝ => z (g.map cls) x.1 :=
        fun e => measurable_fst (fibres_z _ e)
      rw [pairMean_succ_eq_sum sampler.fibres, f_first g (apart g start), f_second g' start', ← eq]
      rcases n with _ | n
      · -- the last step costs nothing
        have exact_mean := sum_sharedNoiseTable_class (fibres_A g) (fibres_B (g.map cls) g')
          (class_A g) fun e y => pairLow (fun g => {k g}) (fun g => {k g}) c 0 (g.map cls ++ [e])
            (g'.map cls ++ [cls y])
        rw [← exact_mean] at cheap
        simpa [pairMean, pairLow] using cheap
      · have loss := loss n.succ_ne_zero
        have δ_nonneg : 0 ≤ δ := by
          refine le_trans (Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun y _ => ?_) loss
          split_ifs
          · exact le_rfl
          · exact (isCoupling_sharedNoiseTable fibres (fibres_B _ _)).nonneg e y
        refine (sum_le_of_partner (fibres_A g) (fibres_B (g.map cls) g') fibres (class_A g)
          (w := fun e y => pairLow (fun g => {k g}) (fun g => {k g}) c (n + 1) (g.map cls ++ [e])
            (g'.map cls ++ [cls y])) (s := n * δ) width (fun a b => ?_) loss).trans ?_
        · have classes_a : (g ++ [a]).map cls = g.map cls ++ [cls a] := by simp
          have classes_b : (g' ++ [b]).map cls = g'.map cls ++ [cls b] := by simp
          have left : (g ++ [a]).length + (n + 1) = h.length + m := by simp; omega
          have right : (g' ++ [b]).length + (n + 1) = h.length + m := by simp; omega
          by_cases pair : cls a = ρ (g.map cls) g' b
          · -- partners stay partners
            have step := ih (g ++ [a]) (g' ++ [b]) (start.trans (List.prefix_append _ _))
              (start'.trans (List.prefix_append _ _)) (by simp [same]) left
              (by rw [partner_next g' b start', classes_a, ← eq, pair])
            rw [classes_a, classes_b, Nat.add_sub_cancel] at step
            rw [ite_eq_left pair, add_zero]
            exact step
          · -- without a partner the mean is at most `hi` and the lower end at least `lo`
            have high := pairMean_le (μ := uniformRank.prod uniformRank) sampler.fibres
              (c := fun g g' => c (g.map cls) (g'.map cls)) (T := h.length + m)
              (fun _ _ hg hg' => (range _ _ (by simpa using hg) (by simpa using hg')).2) (n + 1)
              (g ++ [a]) (g' ++ [b]) left right
            have low := le_pairLow hK (c := fun g g' => c (g.map cls) (g'.map cls))
              (T := h.length + m)
              (fun _ _ hg hg' => (range _ _ (by simpa using hg) (by simpa using hg')).1) (n + 1)
              (g ++ [a]) (g' ++ [b]) left right
            rw [pairLow_classes hK classes, classes_a, classes_b] at low
            rw [ite_eq_right pair]
            have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) δ_nonneg) width
            linarith
        · rw [Nat.add_sub_cancel, Nat.cast_add_one, add_one_mul]
          linarith
  exact bound m h h' List.prefix_rfl List.prefix_rfl len rfl partner_start.symm

/-- **A sampler near the lower end.** Two runs start from different histories of equal length, and
`m` tokens follow. The question asks only for the classes of the tokens and has values between `lo`
and `hi` on complete runs. At every step but the last let the tokens of one of the two runs have
partners in the other, up to the probability `δ` (`StepsHavePartners`). Then the mean of the
question under some sampler is at most `(m - 1) * δ * (hi - lo)` above the lower end of the
recursion on classes. The sampler reads two uniform numbers per step. -/
theorem exists_sampler_near_pairLow [DecidableEq V] (hK : IsRowStochastic K)
    (classes : IsClassKernel cls K k) {c : List C → List C → ℝ} {lo hi : ℝ} {m : ℕ}
    {h h' : List V} (range : ∀ g g' : List C, g.length = h.length + m → g'.length = h.length + m →
      c g g' ∈ Icc lo hi) (len : h.length = h'.length) (ne : h ≠ h') {δ : ℝ}
    (partners : StepsHavePartners cls K δ h h' (m - 1) ∨ StepsHavePartners cls K δ h' h (m - 1)) :
    ∃ f : List V → ℝ × ℝ → V, IsSampler K (h.length + m) (uniformRank.prod uniformRank) f ∧
      pairMean (uniformRank.prod uniformRank) f (fun g g' => c (g.map cls) (g'.map cls)) m h h' ≤
        pairLow (fun g => {k g}) (fun g => {k g}) c m (h.map cls) (h'.map cls) +
          (m - 1 : ℕ) * δ * (hi - lo) := by
  rcases partners with second | first
  · exact exists_sampler_of_partners hK classes range len ne second
  · -- exchange the two runs
    obtain ⟨f, sampler, le⟩ := exists_sampler_of_partners hK classes (c := fun g g' => c g' g)
      (fun g g' hg hg' => range g' g (by rw [hg', len]) (by rw [hg, len])) len.symm ne.symm first
    rw [← pairLow_swap] at le
    exact ⟨f, by rwa [len], le⟩

/-- **A sampler near the upper end.** The same for the upper end of the recursion on classes. -/
theorem exists_sampler_near_pairHigh [DecidableEq V] (hK : IsRowStochastic K)
    (classes : IsClassKernel cls K k) {c : List C → List C → ℝ} {lo hi : ℝ} {m : ℕ}
    {h h' : List V} (range : ∀ g g' : List C, g.length = h.length + m → g'.length = h.length + m →
      c g g' ∈ Icc lo hi) (len : h.length = h'.length) (ne : h ≠ h') {δ : ℝ}
    (partners : StepsHavePartners cls K δ h h' (m - 1) ∨ StepsHavePartners cls K δ h' h (m - 1)) :
    ∃ f : List V → ℝ × ℝ → V, IsSampler K (h.length + m) (uniformRank.prod uniformRank) f ∧
      pairHigh (fun g => {k g}) (fun g => {k g}) c m (h.map cls) (h'.map cls) -
          (m - 1 : ℕ) * δ * (hi - lo) ≤
        pairMean (uniformRank.prod uniformRank) f (fun g g' => c (g.map cls) (g'.map cls))
          m h h' := by
  obtain ⟨f, sampler, le⟩ := exists_sampler_near_pairLow hK classes (c := fun g g' => -c g g')
    (lo := -hi) (hi := -lo) (fun g g' hg hg' =>
      ⟨neg_le_neg (range g g' hg hg').2, neg_le_neg (range g g' hg hg').1⟩) len ne partners
  refine ⟨f, sampler, ?_⟩
  have negative : pairMean (uniformRank.prod uniformRank) f
      (fun g g' => -c (g.map cls) (g'.map cls)) m h h' =
        -pairMean (uniformRank.prod uniformRank) f (fun g g' => c (g.map cls) (g'.map cls))
          m h h' := by
    simp only [pairMean, integral_neg]
  rw [negative] at le
  rw [pairHigh_eq_neg_pairLow]
  linarith

end Sampler

/-! ### The values that occur form a closed interval -/

section Values

variable {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}

/-- **The values that occur form a closed interval, for every number of steps.** Take two histories
of equal length and any question about their continuations. The values that the question has under
the samplers for one kernel form a nonempty closed interval. -/
theorem exists_pairValues_eq_Icc (hK : IsRowStochastic K) (c : List V → List V → ℝ) (m : ℕ)
    {h h' : List V} (len : h.length = h'.length) :
    ∃ low high, low ≤ high ∧ pairValues K c m h h' = Icc low high := by
  have hV : Nonempty V := (hK []).nonempty
  have image : pairValues K c m h h' =
      (fun M : AnswerTables V => tableMean M c m h h') '' {M | HasKernel K M} := by
    ext r
    constructor
    · rintro ⟨U, _, μ, f, _, sampler, rfl⟩
      obtain ⟨M, hM, eq⟩ := exists_tables_of_sampler hK sampler
      exact ⟨M, hM, eq c m len le_rfl⟩
    · rintro ⟨M, hM, rfl⟩
      obtain ⟨U, space, μ, f, prob, sampler, eq⟩ := exists_sampler_of_tableMean hK hM (h.length + m)
      exact ⟨U, space, μ, f, prob, sampler, eq c m len le_rfl⟩
  have tables : {M : AnswerTables V | HasKernel K M} =
      univ.pi fun r => tablePolytope fun g : List.Vector V r => K g.1 := by
    ext M
    simp [HasKernel]
  have compact : IsCompact (pairValues K c m h h') := by
    rw [image, tables]
    exact (isCompact_univ_pi fun r => tablePolytope_compact (fun _ => Classical.arbitrary V) _
      fun g => (hK g.1).sum_eq_one).image (continuous_tableMean c m h h')
  have connected : IsConnected (pairValues K c m h h') := by
    rw [image]
    refine IsConnected.image ?_ _ (continuous_tableMean c m h h').continuousOn
    rw [tables]
    exact (convex_pi fun r _ => convex_tablePolytope _).isConnected (by
      rw [← tables]
      exact exists_hasKernel hK)
  have eq := eq_Icc_of_connected_compact connected compact
  exact ⟨_, _, nonempty_Icc.mp (eq ▸ connected.nonempty), eq⟩

end Values

/-! ### The recursion on classes is right up to a small error -/

/-- **With partners the recursion on classes is right up to the loss.** Two runs start from
different histories of equal length, and `m` tokens follow. The question asks only for the classes
of the tokens and has values between `lo` and `hi` on complete runs. At every step but the last let
the tokens of one of the two runs have partners in the other, up to the probability `δ`
(`StepsHavePartners`). Then the values that the question has under the samplers form a closed
interval. This interval lies between the two ends of the recursion on classes, and each of its ends
is within `(m - 1) * δ * (hi - lo)` of the end of the recursion. -/
theorem exists_pairValues_near {V : Type u} {C : Type v} [Fintype V] [DecidableEq V] [Fintype C]
    [DecidableEq C] {cls : V → C} {K : TokenKernel V} {k : TokenKernel C} (hK : IsRowStochastic K)
    (classes : IsClassKernel cls K k) {c : List C → List C → ℝ} {lo hi : ℝ} {m : ℕ}
    {h h' : List V} (range : ∀ g g' : List C, g.length = h.length + m → g'.length = h.length + m →
      c g g' ∈ Icc lo hi) (len : h.length = h'.length) (ne : h ≠ h') {δ ε : ℝ}
    (partners : StepsHavePartners cls K δ h h' (m - 1) ∨ StepsHavePartners cls K δ h' h (m - 1))
    (error : (m - 1 : ℕ) * δ * (hi - lo) ≤ ε) :
    ∃ low high,
      pairValues K (fun g g' => c (g.map cls) (g'.map cls)) m h h' = Icc low high ∧
      low ∈ Icc (pairLow (fun g => {k g}) (fun g => {k g}) c m (h.map cls) (h'.map cls))
        (pairLow (fun g => {k g}) (fun g => {k g}) c m (h.map cls) (h'.map cls) + ε) ∧
      high ∈ Icc (pairHigh (fun g => {k g}) (fun g => {k g}) c m (h.map cls) (h'.map cls) - ε)
        (pairHigh (fun g => {k g}) (fun g => {k g}) c m (h.map cls) (h'.map cls)) := by
  obtain ⟨f, hf, near⟩ := exists_sampler_near_pairLow hK classes range len ne partners
  obtain ⟨f', hf', near'⟩ := exists_sampler_near_pairHigh hK classes range len ne partners
  obtain ⟨low, high, le, eq⟩ := exists_pairValues_eq_Icc hK
    (fun g g' => c (g.map cls) (g'.map cls)) m len
  have inside : ∀ r ∈ Icc low high, r ∈ Icc
      (pairLow (fun g => {k g}) (fun g => {k g}) c m (h.map cls) (h'.map cls))
      (pairHigh (fun g => {k g}) (fun g => {k g}) c m (h.map cls) (h'.map cls)) := by
    intro r hr
    rw [← eq] at hr
    obtain ⟨U, _, μ, f, _, sampler, rfl⟩ := hr
    exact pairMean_classes_mem_Icc hK classes c len sampler
  have occurs {f : List V → ℝ × ℝ → V}
      (sampler : IsSampler K (h.length + m) (uniformRank.prod uniformRank) f) :
      pairMean (uniformRank.prod uniformRank) f (fun g g' => c (g.map cls) (g'.map cls)) m h h' ∈
        Icc low high := by
    rw [← eq]
    exact exists_sampler_between hK _ len sampler sampler ⟨le_rfl, le_rfl⟩
  exact ⟨low, high, eq,
    ⟨(inside low ⟨le_rfl, le⟩).1, by linarith [(occurs hf).1]⟩,
    ⟨by linarith [(occurs hf').2], (inside high ⟨le, le_rfl⟩).2⟩⟩

/-- **Unlikely tokens: the recursion on the classes is right up to a small error.** Two runs start
from different histories of equal length, and `m` tokens follow. The question asks only for the
classes of the tokens and has values between `0` and `1`. In one of the two runs no single token has
a probability above `η`, except perhaps at the last step. Then the values that the question has
under the samplers for the kernel of the tokens form a closed interval. This interval lies between
the two ends of the recursion on the `q` classes, and each of its ends is within
`(m - 1) * (q - 1) * η / 2` of the end of the recursion. -/
theorem unlikelyTokensRange : UnlikelyTokensRange.{u, v} := by
  intro V C _ _ _ _ cls K k hK classes c range m h h' len ne η ε unlikely error
  exact exists_pairValues_near hK classes (fun g g' _ _ => range g g') len ne
    (unlikely.symm.imp (·.stepsHavePartners hK len) (·.stepsHavePartners hK len.symm))
    (le_of_eq_of_le (by ring) error)

/-- **Unlikely tokens: every value occurs, except close to the ends.** Two runs start from different
histories of equal length, and `m` tokens follow. The question asks only for the classes of the
tokens and has values between `0` and `1`. In one of the two runs no single token has a probability
above `η`, except perhaps at the last step. Then every number that is at least
`(m - 1) * (q - 1) * η / 2` away from the two ends of the recursion on the `q` classes is the mean
of the question under some sampler for the kernel of the tokens. -/
theorem unlikelyTokensRangeAttained : UnlikelyTokensRangeAttained.{u, v} := by
  intro V C _ _ _ _ cls K k hK classes c range m h h' len ne η ε unlikely error r hr
  obtain ⟨low, high, eq, near, near'⟩ := unlikelyTokensRange hK classes range len ne unlikely error
  have occurs : r ∈ Icc low high := ⟨near.2.trans hr.1, hr.2.trans near'.1⟩
  rwa [← eq] at occurs

end WhichStep.Replay
