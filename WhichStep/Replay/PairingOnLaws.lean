module

public import WhichStep.Basic.Stability
public import WhichStep.Replay.PairingOnLawsStatement

/-! # Which lists of laws force one pairing

A sampler answers the next-token laws of a finite list with one noise. It is exact and stable for
the laws of the list, and every token has positive probability. `pairIsForcedIff` says when all such
samplers pair their answers to two laws `p` and `q` in the same way.

* Let the ratio `q a / p a` be the same number `ρ` at all tokens but two, at least `ρ` at one of
  these and at most `ρ` at the other. Then there is a law in the middle between `p` and `q`. It is
  proportional to the larger of `ρ * p` and `q`. From `p` to the middle only one token gains odds,
  and from the middle to `q` only one token loses odds (`odds_of_middle`). So the answer to the
  middle law fixes one of the two answers, and the pair law is a formula in the three laws
  (`pair_law_of_middle`).
* If there is no law in the middle, or if it is not in the list, then Gumbel-max has a rival. The
  rival uses the same rule, and the law of its clocks is a little different near a point at which
  several tokens tie. Small regions near this point gain or lose mass with alternating signs. No
  single law of the list can see the change, but the pair can.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open scoped Topology
open Basic.Probability (IsFullSupport IsProbVec)
open Basic.Sampling (IsCalibratedOn MeasurableFibres clocks draw draw_law draw_measurableFibres
  draw_respects winner winner_iff_gumbel)
open Basic.Stability (clocks_open_pos winner_isOpen)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
  {F : Set (Fin (n + 3) → ℝ)} {S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)}
  {p q m : Fin (n + 3) → ℝ} {i j : Fin (n + 3)}

/-! ### A list with the middle law -/

/-- **Stability as one event.** Let `S` be stable on `F`, and let `p` and `q` be in `F`. Almost
surely, if the answers to `p` and `q` are different tokens, the odds of the second against the
first are higher under `q` than under `p`. -/
theorem IsStableOn.ae_odds_rise (stab : IsStableOn F μ S) (hp : p ∈ F) (hq : q ∈ F) :
    ∀ᵐ ω ∂μ, S p ω ≠ S q ω → q (S p ω) * p (S q ω) < q (S q ω) * p (S p ω) := by
  have each (a b : Fin (n + 3)) :
      ∀ᵐ ω ∂μ, S p ω = a → S q ω = b → a ≠ b → q a * p b < q b * p a := by
    by_cases h : a ≠ b ∧ q b * p a ≤ q a * p b
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (stab p hp q hq a b h.1 h.2)]
        with ω hω h₁ h₂
      exact absurd ⟨h₁, h₂⟩ hω
    · exact ae_of_all _ fun ω _ _ ne => not_le.mp fun le => h ⟨ne, le⟩
  filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr (each a)] with ω hω ne
  exact hω _ _ rfl rfl ne

/-- **Only one token gains.** Let `S` be stable on `F`, and let `p` and `m` be laws in `F` such
that from `p` to `m` no token but `i` gains odds against another token. Almost surely, if the
answer to `m` is not `i`, then the answer to `p` is the same token. -/
theorem IsStableOn.ae_eq_of_ne (stab : IsStableOn F μ S) (hp : p ∈ F) (hm : m ∈ F)
    (only : ∀ a, a ≠ i → ∀ b, m a * p b ≤ m b * p a) :
    ∀ᵐ ω ∂μ, S m ω ≠ i → S p ω = S m ω := by
  filter_upwards [stab.ae_odds_rise hp hm] with ω h hi
  by_contra ne
  exact (h ne).not_ge (only _ hi _)

/-- **The pair law with a law in the middle.** Let `S` be exact and stable on `F`, let `p`, `m` and
`q` be in `F`, and let `i ≠ j`. Suppose that from `p` to `m` no token but `i` gains odds, and from
`m` to `q` no token but `j` loses odds. Then the three laws determine the joint law of the answers
to `p` and `q`. Both answers are `x` with probability `m x`, or `p i` if `x = i`, or `q j` if
`x = j`. The token changes from `x` to `i` with probability `p x - m x` and from `j` to `y` with
probability `q y - m y`. For the change from `j` to `i` these two numbers are added. No other
change happens. -/
theorem pair_law_of_middle [IsProbabilityMeasure μ] (fib : ∀ r, MeasurableFibres (S r))
    (cal : IsCalibratedOn F μ S) (stab : IsStableOn F μ S) (hp : p ∈ F) (hm : m ∈ F) (hq : q ∈ F)
    (ne : i ≠ j) (gain : ∀ a, a ≠ i → ∀ b, m a * p b ≤ m b * p a)
    (lose : ∀ a, a ≠ j → ∀ b, m a * q b ≤ m b * q a) (x y : Fin (n + 3)) :
    μ.real {ω | S p ω = x ∧ S q ω = y} =
      (if x = y then m x else 0) + (if y = i then p x - m x else 0) +
        if x = j then q y - m y else 0 := by
  let e (r : Fin (n + 3) → ℝ) (a : Fin (n + 3)) : Ω → ℝ := {ω | S r ω = a}.indicator 1
  have int (r a) : Integrable (e r a) μ := (integrable_const (1 : ℝ)).indicator (fib r a)
  have mass {r} (hr : r ∈ F) (a) : ∫ ω, e r a ω ∂μ = r a := by
    rw [integral_indicator_one (fib r a), cal r hr a]
  have point : {ω | S p ω = x ∧ S q ω = y}.indicator (1 : Ω → ℝ) =ᵐ[μ] fun ω =>
      (if x = y then 1 else 0) * e m x ω + (if y = i then 1 else 0) * (e p x ω - e m x ω) +
        (if x = j then 1 else 0) * (e q y ω - e m y ω) := by
    filter_upwards [stab.ae_eq_of_ne hp hm gain, stab.ae_eq_of_ne hq hm lose] with ω h₁ h₂
    simp only [e, indicator_apply, mem_ofPred_eq, Pi.one_apply]
    by_cases hi : S m ω = i
    · have := h₂ (hi ▸ ne)
      grind
    · have := h₁ hi
      by_cases hj : S m ω = j
      · grind
      · have := h₂ hj
        grind
  rw [← integral_indicator_one (s := {ω | S p ω = x ∧ S q ω = y}) ((fib p x).inter (fib q y)),
    integral_congr_ae point,
    integral_add, integral_add, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sub (int _ _) (int _ _), integral_sub (int _ _) (int _ _), mass hp, mass hm, mass hm,
    mass hq]
  · split_ifs <;> ring
  · exact (int _ _).const_mul _
  · exact ((int _ _).sub (int _ _)).const_mul _
  · exact ((int _ _).const_mul _).add (((int _ _).sub (int _ _)).const_mul _)
  · exact ((int _ _).sub (int _ _)).const_mul _

/-- Let `q` be `ρ * p` at all tokens but `i` and `j`, at least `ρ * p` at `i` and at most `ρ * p` at
`j`. Then the larger of `ρ * p` and `q` is `ρ * p` at all tokens but `i`, and it is `q` at all
tokens but `j`. -/
theorem max_of_middle {ρ : ℝ} (rest : ∀ a, a ≠ i → a ≠ j → q a = ρ * p a) (gain : ρ * p i ≤ q i)
    (lose : q j ≤ ρ * p j) :
    (∀ a, a ≠ i → max (ρ * p a) (q a) = ρ * p a) ∧ ∀ a, a ≠ j → max (ρ * p a) (q a) = q a := by
  refine ⟨fun a ha => max_eq_left ?_, fun a ha => max_eq_right ?_⟩
  · by_cases h : a = j
    · exact h ▸ lose
    · exact (rest a ha h).le
  · by_cases h : a = i
    · exact h ▸ gain
    · exact (rest a h ha).ge

/-- **The law in the middle.** Let `p` and `q` be nonnegative, and let `q` be `ρ * p` at all tokens
but `i` and `j`, at least `ρ * p` at `i` and at most `ρ * p` at `j`. Let `m` be the law
proportional to the larger of `ρ * p` and `q`. From `p` to `m` no token but `i` gains odds, and
from `m` to `q` no token but `j` loses odds. -/
theorem odds_of_middle (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) {ρ : ℝ}
    (rest : ∀ a, a ≠ i → a ≠ j → q a = ρ * p a) (gain : ρ * p i ≤ q i) (lose : q j ≤ ρ * p j)
    (hm : m = fun a => max (ρ * p a) (q a) / ∑ b, max (ρ * p b) (q b)) :
    (∀ a, a ≠ i → ∀ b, m a * p b ≤ m b * p a) ∧ ∀ a, a ≠ j → ∀ b, m a * q b ≤ m b * q a := by
  have total : 0 ≤ ∑ b, max (ρ * p b) (q b) :=
    Finset.sum_nonneg fun b _ => le_max_of_le_right (hq b)
  obtain ⟨left, right⟩ := max_of_middle rest gain lose
  subst hm
  refine ⟨fun a ha b => ?_, fun a ha b => ?_⟩
  · simp only [left a ha, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ total
    linarith [mul_le_mul_of_nonneg_right (le_max_left (ρ * p b) (q b)) (hp a)]
  · simp only [right a ha, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ total
    linarith [mul_le_mul_of_nonneg_right (le_max_right (ρ * p b) (q b)) (hq a)]

/-! ### A change that no law of the list can see -/

/-- A pairing that is forced for the noise spaces of one universe is forced for those in `Type`. -/
private theorem PairIsForced.down (forced : PairIsForced.{u} F p q) : PairIsForced.{0} F p q := by
  intro Ω Ω' _ _ μ μ' _ _ S S' fib fib' cal cal' stab stab' a b
  let up (Ω : Type) [MeasurableSpace Ω] : Ω ≃ᵐ ULift.{u} Ω := MeasurableEquiv.ulift.symm
  have law {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (P : Ω → Prop) :
      μ.map (up Ω) {z | P z.down} = μ {ω | P ω} := (up Ω).map_apply _
  have h := forced (μ := μ.map (up Ω)) (μ' := μ'.map (up Ω')) (S := fun r z => S r z.down)
    (S' := fun r z => S' r z.down) (fun r a => measurable_down (fib r a))
    (fun r a => measurable_down (fib' r a))
    (fun r hr a => (congrArg ENNReal.toReal (law μ (S r · = a))).trans (cal r hr a))
    (fun r hr a => (congrArg ENNReal.toReal (law μ' (S' r · = a))).trans (cal' r hr a))
    (fun r hr r' hr' i j ne odds => (law μ _).trans (stab r hr r' hr' i j ne odds))
    (fun r hr r' hr' i j ne odds => (law μ' _).trans (stab' r hr r' hr' i j ne odds)) a b
  exact (law μ fun ω => S p ω = a ∧ S q ω = b).symm.trans
    (h.trans (law μ' fun ω => S' p ω = a ∧ S' q ω = b))

/-- The mass of an event under a density that is one plus a constant on each of finitely many
sets. -/
private theorem withDensity_real {α ι : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] (s : Finset ι) {O : ι → Set α} (hO : ∀ k, MeasurableSet (O k))
    (d : ι → ℝ) (nonneg : ∀ z, 0 ≤ 1 + ∑ k ∈ s, (O k).indicator (fun _ => d k) z) {E : Set α}
    (hE : MeasurableSet E) :
    (ν.withDensity fun z => ENNReal.ofReal (1 + ∑ k ∈ s, (O k).indicator (fun _ => d k) z)).real E =
      ν.real E + ∑ k ∈ s, ν.real (O k ∩ E) * d k := by
  have int (k : ι) : Integrable ((O k).indicator fun _ => d k) (ν.restrict E) :=
    (integrable_const (d k)).indicator (hO k)
  have sum := integrable_finsetSum s fun k _ => int k
  have key := ofReal_integral_eq_lintegral_ofReal
    (f := fun z => 1 + ∑ k ∈ s, (O k).indicator (fun _ => d k) z)
    ((integrable_const 1).add sum) (ae_of_all _ nonneg)
  rw [measureReal_def, withDensity_apply _ hE, ← key, ENNReal.toReal_ofReal
    (integral_nonneg nonneg), integral_add (integrable_const _) sum,
    integral_finsetSum _ fun k _ => int k]
  simp [integral_indicator_const _ (hO _), measureReal_restrict_apply (hO _)]

/-- **A change that no law of the list can see.** Let the pairing of `p` and `q` be forced on `F`.
Take finitely many vectors `x k` of clocks at which the race of every law in `F` has a strict
winner, and weights `c k` of either sign. Suppose that for each law in `F` and each token the
weights of those `x k` at which the law draws the token add up to zero. Then the weights of those
`x k` at which `p` draws `a` and `q` draws `b` add up to zero, too. Otherwise a small change of the
law of the clocks near the points `x k` gives a second pairing. -/
theorem sum_draw_eq_zero {ι : Type*} (fin : F.Finite) (laws : ∀ r ∈ F, IsProbVec r)
    (hp : p ∈ F) (hq : q ∈ F) (forced : PairIsForced.{u} F p q) (s : Finset ι)
    {x : ι → Fin (n + 3) → ℝ} (hx : ∀ k, IsFullSupport (x k))
    (win : ∀ k, ∀ r ∈ F, x k ∈ winner r (draw r (x k))) (c : ι → ℝ)
    (single : ∀ r ∈ F, ∀ a, ∑ k ∈ s with draw r (x k) = a, c k = 0) (a b : Fin (n + 3)) :
    ∑ k ∈ s with draw p (x k) = a ∧ draw q (x k) = b, c k = 0 := by
  let ν := clocks (Fin (n + 3))
  let O (k : ι) : Set (Fin (n + 3) → ℝ) :=
    {z | IsFullSupport z} ∩ ⋂ r ∈ F, winner r (draw r (x k))
  have openO (k) : IsOpen (O k) := by
    refine IsOpen.inter ?_ (fin.isOpen_biInter fun r _ => winner_isOpen r _)
    simp only [IsFullSupport, ofPred_forall]
    exact isOpen_iInter_of_finite fun a => isOpen_lt continuous_const (continuous_apply a)
  have posO (k) : 0 < ν.real (O k) := ENNReal.toReal_pos
    (clocks_open_pos (openO k) ⟨hx k, mem_iInter₂.mpr (win k)⟩ (hx k)).ne' (measure_ne_top _ _)
  have onO {k z} (hz : z ∈ O k) {r} (hr : r ∈ F) : draw r z = draw r (x k) :=
    draw_respects r z _
      ((winner_iff_gumbel r (laws r hr).1 _ z hz.1).mp (mem_iInter₂.mp hz.2 r hr))
  let B := ∑ k ∈ s, |c k / ν.real (O k)|
  have hB : 0 ≤ B := Finset.sum_nonneg fun k _ => abs_nonneg _
  let d (k : ι) : ℝ := c k / ν.real (O k) / (B + 1)
  have nonneg (z) : 0 ≤ 1 + ∑ k ∈ s, (O k).indicator (fun _ => d k) z := by
    have small : |∑ k ∈ s, (O k).indicator (fun _ => d k) z| ≤ B / (B + 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun k _ => ?_
      have le : |(O k).indicator (fun _ => d k) z| ≤ |d k| := by
        by_cases hz : z ∈ O k
        · rw [indicator_of_mem hz]
        · simp [indicator_of_notMem hz]
      exact le.trans_eq (by rw [abs_div, abs_of_pos (by linarith : 0 < B + 1)])
    have one : B / (B + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith [neg_abs_le (∑ k ∈ s, (O k).indicator (fun _ => d k) z)]
  let ν' := ν.withDensity fun z => ENNReal.ofReal (1 + ∑ k ∈ s, (O k).indicator (fun _ => d k) z)
  have mass {E : Set (Fin (n + 3) → ℝ)} (hE : MeasurableSet E) (P : ι → Prop) [DecidablePred P]
      (hP : ∀ k, ∀ z ∈ O k, z ∈ E ↔ P k) :
      ν'.real E = ν.real E + (∑ k ∈ s with P k, c k) / (B + 1) := by
    rw [withDensity_real ν s (fun k => (openO k).measurableSet) d nonneg hE, Finset.sum_filter,
      Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with h
    · rw [inter_eq_left.mpr fun z hz => (hP k z hz).mpr h]
      have := (posO k).ne'
      simp only [d]
      field_simp
    · rw [disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr fun z hz hE => h ((hP k z hz).mp hE))]
      simp
  have total : ∑ k ∈ s, c k = 0 := by
    rw [← Finset.sum_fiberwise s (fun k => draw p (x k)) c]
    exact Finset.sum_eq_zero fun a _ => single p hp a
  have prob : IsProbabilityMeasure ν' := by
    refine ⟨(ENNReal.toReal_eq_one_iff _).mp ?_⟩
    exact (mass MeasurableSet.univ (fun _ => True) (by simp)).trans (by simp [ν, total])
  have cal : IsCalibratedOn F ν' draw := fun r hr a => by
    rw [mass (draw_measurableFibres r a) (fun k => draw r (x k) = a)
      (fun k z hz => by simp [onO hz hr]), single r hr a, zero_div, add_zero]
    exact draw_law r (laws r hr) a
  have stab : IsStableOn F ν draw := fun r hr r' hr' i j ne odds => by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [Basic.Gumbel.stability r r' (laws r hr) (laws r' hr')] with z hz ⟨h₁, h₂⟩
    exact hz i j ne h₁ odds h₂
  have same := forced.down draw_measurableFibres draw_measurableFibres
    (fun r hr => draw_law r (laws r hr)) cal stab
    (fun r hr r' hr' i j ne odds =>
      withDensity_absolutelyContinuous _ _ (stab r hr r' hr' i j ne odds)) a b
  have change := mass (E := {z | draw p z = a ∧ draw q z = b})
    ((draw_measurableFibres p a).inter (draw_measurableFibres q b))
    (fun k => draw p (x k) = a ∧ draw q (x k) = b)
    (fun k z hz => by simp [onO hz hp, onO hz hq])
  have zero := change.symm.trans (congrArg ENNReal.toReal same).symm
  exact (div_eq_zero_iff.mp (add_eq_left.mp zero)).resolve_right (by linarith)

/-! ### Ties and ranks -/

/-- The tokens with the largest ratio `r a / m a`. At the clocks `m` they share the first place
in the race of the law `r`. -/
def top (m r : Fin (n + 3) → ℝ) : Set (Fin (n + 3)) := {a | ∀ b, r b * m a ≤ r a * m b}

/-- `a` is the token of `A` with the lowest rank. -/
def IsFirst (rank : Fin (n + 3) → ℝ) (A : Set (Fin (n + 3))) (a : Fin (n + 3)) : Prop :=
  a ∈ A ∧ ∀ b ∈ A, b ≠ a → rank a < rank b

theorem exists_isFirst {rank : Fin (n + 3) → ℝ} (inj : Function.Injective rank)
    {A : Set (Fin (n + 3))} (ne : A.Nonempty) : ∃ a, IsFirst rank A a := by
  obtain ⟨a, ha, least⟩ := A.exists_min_image rank A.toFinite ne
  exact ⟨a, ha, fun b hb hba => (least b hb).lt_of_ne (inj.ne hba.symm)⟩

theorem top_nonempty (hm : IsFullSupport m) (r : Fin (n + 3) → ℝ) :
    (top m r).Nonempty := by
  obtain ⟨a, ha⟩ := Finite.exists_max fun a => r a / m a
  exact ⟨a, fun b => (div_le_div_iff₀ (hm b) (hm a)).mp (ha b)⟩

/-- **Clocks near a tie.** Let `m` and all laws of a finite list be positive, and let the tokens
have ranks. Then there are positive clocks at which the winner in the race of each law `r` of the
list is the token of lowest rank among those with the largest ratio `r a / m a`. -/
private theorem exists_clocks (fin : F.Finite) (pos : ∀ r ∈ F, IsFullSupport r)
    (hm : IsFullSupport m) (rank : Fin (n + 3) → ℝ) :
    ∃ x, IsFullSupport x ∧ ∀ r ∈ F, ∀ a, IsFirst rank (top m r) a → x ∈ winner r a := by
  have near : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∀ a, 0 < m a * (1 + δ * rank a)) ∧ ∀ r ∈ F, ∀ a b,
      r b * m a < r a * m b →
        r b * (m a * (1 + δ * rank a)) < r a * (m b * (1 + δ * rank b)) := by
    refine .and (Filter.eventually_all.mpr fun a => ?_) (fin.eventually_all.mpr fun r _ =>
      Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b => ?_)
    · refine nhdsWithin_le_nhds (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_)
      simpa using hm a
    · by_cases h : r b * m a < r a * m b
      · refine nhdsWithin_le_nhds ((ContinuousAt.eventually_lt
          (f := fun δ : ℝ => r b * (m a * (1 + δ * rank a)))
          (g := fun δ => r a * (m b * (1 + δ * rank b)))
          (by fun_prop) (by fun_prop) (by simpa using h)).mono fun δ hδ _ => hδ)
      · exact .of_forall fun δ h' => absurd h' h
  obtain ⟨δ, ⟨hx, lt⟩, hδ⟩ := (near.and self_mem_nhdsWithin).exists
  refine ⟨fun a => m a * (1 + δ * rank a), hx, fun r hr a ⟨topa, first⟩ =>
    ⟨pos r hr a, hx a, fun b hb => ?_⟩⟩
  by_cases h : r b * m a < r a * m b
  · exact lt r hr a b h
  · have eq : r b * m a = r a * m b := le_antisymm (topa b) (not_lt.mp h)
    have topb : b ∈ top m r := fun c => by
      have := mul_le_mul_of_nonneg_right (topa c) (hm b).le
      refine le_of_mul_le_mul_right ?_ (hm a)
      calc r c * m b * m a = r c * m a * m b := by ring
        _ ≤ r a * m c * m b := this
        _ = r b * m c * m a := by linear_combination -m c * eq
    have less : δ * rank a < δ * rank b := mul_lt_mul_of_pos_left (first b topb hb) hδ
    calc r b * (m a * (1 + δ * rank a)) = r a * m b * (1 + δ * rank a) := by
          linear_combination (1 + δ * rank a) * eq
      _ < r a * m b * (1 + δ * rank b) :=
          mul_lt_mul_of_pos_left (by linarith) (mul_pos (pos r hr a) (hm b))
      _ = r a * (m b * (1 + δ * rank b)) := by ring

/-! ### Signs -/

/-- The ranks `h`, with a minus sign for the tokens of `B`. -/
def signed (h : Fin (n + 3) → ℝ) (B : Finset (Fin (n + 3))) (a : Fin (n + 3)) : ℝ :=
  if a ∈ B then -h a else h a

variable {h : Fin (n + 3) → ℝ}

theorem signed_injective (h0 : ∀ a, 0 ≤ h a) (inj : Function.Injective h)
    (B : Finset (Fin (n + 3))) : Function.Injective (signed h B) := by
  intro a b eq
  apply inj
  have ha := h0 a
  have hb := h0 b
  unfold signed at eq
  split_ifs at eq <;> linarith

/-- The sign of a token `c` does not matter for the first token of `A` if `c` is not in `A`, and
also if `c` has the lowest rank in `A` without the signs. -/
theorem isFirst_insert (h0 : ∀ a, 0 ≤ h a) (inj : Function.Injective h)
    {B : Finset (Fin (n + 3))} {c : Fin (n + 3)} (hc : c ∉ B) {A : Set (Fin (n + 3))}
    (low : c ∈ A → ∀ b ∈ A, h c ≤ h b) (a : Fin (n + 3)) :
    IsFirst (signed h (insert c B)) A a ↔ IsFirst (signed h B) A a := by
  refine and_congr_right fun ha => forall₃_congr fun b hb ne => ?_
  have pos := h0 c
  by_cases hac : a = c
  · subst hac
    have lt : h a < h b := (low ha b hb).lt_of_ne (inj.ne ne.symm)
    simp only [signed, Finset.mem_insert, true_or, ne, false_or, hc]
    split_ifs <;> constructor <;> intro <;> linarith
  · by_cases hbc : b = c
    · subst hbc
      have lt : h b < h a := (low hb a ha).lt_of_ne (inj.ne ne)
      simp only [signed, Finset.mem_insert, true_or, hac, false_or, hc]
      split_ifs <;> constructor <;> intro <;> linarith
    · simp only [signed, Finset.mem_insert, hac, hbc, false_or]

open scoped Classical in
/-- **Signs cancel.** Let the pairing of `p` and `q` be forced on the finite list `F`, and let the
tokens have the ranks `h`. A set `B` of tokens from `W` has the weight `(-1) ^ B.card`, and it
changes the sign of the ranks of its tokens. Near the clocks `m` each law of `F` draws the token of
lowest rank among those that share the first place. Suppose that for each law of `F` the sign of
some token of `W` does not matter. Then the sets `B` with which `p` draws `a` and `q` draws `b`
have total weight zero. -/
private theorem sum_signs_eq_zero (fin : F.Finite) (laws : ∀ r ∈ F, IsProbVec r ∧ ∀ a, 0 < r a)
    (hp : p ∈ F) (hq : q ∈ F) (forced : PairIsForced.{u} F p q) (hm : IsFullSupport m)
    (h0 : ∀ a, 0 ≤ h a) (inj : Function.Injective h) {W : Finset (Fin (n + 3))}
    (free : ∀ r ∈ F, ∃ c ∈ W, c ∈ top m r → ∀ b ∈ top m r, h c ≤ h b) (a b : Fin (n + 3)) :
    ∑ B ∈ W.powerset with
      IsFirst (signed h B) (top m p) a ∧ IsFirst (signed h B) (top m q) b, (-1 : ℝ) ^ B.card
        = 0 := by
  choose x hx win using fun B => exists_clocks fin (fun r hr => (laws r hr).2) hm (signed h B)
  have draws (B) {r} (hr : r ∈ F) (a) :
      draw r (x B) = a ↔ IsFirst (signed h B) (top m r) a := by
    have respects {a} (ha : IsFirst (signed h B) (top m r) a) : draw r (x B) = a :=
      draw_respects r _ _
        ((winner_iff_gumbel r (laws r hr).1.1 _ _ (hx B)).mp (win B r hr a ha))
    obtain ⟨c, hc⟩ := exists_isFirst (signed_injective h0 inj B) (top_nonempty hm r)
    exact ⟨fun e => (respects hc).symm.trans e ▸ hc, respects⟩
  have key := sum_draw_eq_zero fin (fun r hr => (laws r hr).1) hp hq forced W.powerset hx
    (fun B r hr => win B r hr _ ((draws B hr _).mp rfl)) (fun B => (-1) ^ B.card) ?_ a b
  · simpa only [draws _ hp, draws _ hq] using key
  · intro r hr a
    obtain ⟨c, hcW, low⟩ := free r hr
    simp only [draws _ hr]
    rw [Finset.sum_filter, ← Finset.insert_erase hcW,
      Finset.sum_powerset_insert (Finset.notMem_erase c W), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun B hB => ?_
    have hc : c ∉ B := fun h => Finset.notMem_erase c W (Finset.mem_powerset.mp hB h)
    simp only [isFirst_insert h0 inj hc low, Finset.card_insert_of_notMem hc, pow_succ]
    split_ifs <;> ring

/-- Numbers for the tokens: `0` for `a`, `1` for `b`, and at least `2` for every other token. -/
def number (a b c : Fin (n + 3)) : ℝ := if c = a then 0 else if c = b then 1 else c + 2

theorem two_le_number {a b c : Fin (n + 3)} (ha : c ≠ a) (hb : c ≠ b) :
    2 ≤ number a b c := by
  simp [number, ha, hb]

theorem one_le_number {a b c : Fin (n + 3)} (ha : c ≠ a) : 1 ≤ number a b c := by
  by_cases hb : c = b
  · simp [number, ← hb, ha]
  · linarith [two_le_number ha hb]

theorem number_nonneg (a b c : Fin (n + 3)) : 0 ≤ number a b c := by
  by_cases ha : c = a
  · simp [number, ha]
  · linarith [one_le_number (b := b) ha]

theorem number_injective (a b : Fin (n + 3)) : Function.Injective (number a b) := by
  intro c d eq
  have hc : (0 : ℝ) ≤ (c : ℕ) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ (d : ℕ) := Nat.cast_nonneg _
  unfold number at eq
  split_ifs at eq <;> first
    | (subst_vars; rfl)
    | (exfalso; linarith)
    | exact Fin.ext (by exact_mod_cast add_right_cancel eq)

theorem number_fst (a b : Fin (n + 3)) : number a b a = 0 := by simp [number]

theorem number_snd {a b : Fin (n + 3)} (ne : b ≠ a) : number a b b = 1 := by
  simp [number, ne]

/-! ### The point between two laws -/

/-- When `q b ≤ ρ * p b` for some token `b`, the tokens that share the first place under `p` at the
clocks `max (ρ * p) q` are those with `q a ≤ ρ * p a`. -/
private theorem mem_top_left (hp : IsFullSupport p) {ρ : ℝ} {b : Fin (n + 3)}
    (hb : q b ≤ ρ * p b) (a : Fin (n + 3)) :
    a ∈ top (fun a => max (ρ * p a) (q a)) p ↔ q a ≤ ρ * p a := by
  constructor
  · intro h
    have le := h b
    simp only [max_eq_left hb] at le
    refine le_of_mul_le_mul_left ?_ (hp b)
    calc p b * q a ≤ p b * max (ρ * p a) (q a) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (hp b).le
      _ ≤ p a * (ρ * p b) := le
      _ = p b * (ρ * p a) := by ring
  · intro h c
    simp only [max_eq_left h]
    calc p c * (ρ * p a) = p a * (ρ * p c) := by ring
      _ ≤ p a * max (ρ * p c) (q c) := mul_le_mul_of_nonneg_left (le_max_left _ _) (hp a).le

/-- When `ρ * p b ≤ q b` for some token `b`, the tokens that share the first place under `q` at the
clocks `max (ρ * p) q` are those with `ρ * p a ≤ q a`. -/
private theorem mem_top_right (hq : IsFullSupport q) {ρ : ℝ} {b : Fin (n + 3)}
    (hb : ρ * p b ≤ q b) (a : Fin (n + 3)) :
    a ∈ top (fun a => max (ρ * p a) (q a)) q ↔ ρ * p a ≤ q a := by
  constructor
  · intro h
    have le := h b
    simp only [max_eq_right hb] at le
    refine le_of_mul_le_mul_left ?_ (hq b)
    calc q b * (ρ * p a) ≤ q b * max (ρ * p a) (q a) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (hq b).le
      _ ≤ q a * q b := le
      _ = q b * q a := by ring
  · intro h c
    simp only [max_eq_right h]
    calc q c * q a = q a * q c := by ring
      _ ≤ q a * max (ρ * p c) (q c) := mul_le_mul_of_nonneg_left (le_max_right _ _) (hq a).le

/-- **Without the middle law there is a choice.** Let `q` be `ρ * p` at all tokens but `i` and `j`,
at least `ρ * p` at `i` and at most `ρ * p` at `j`. If the pairing of `p` and `q` is forced on the
finite list `F`, then `F` contains the law proportional to `max (ρ * p) q`. -/
private theorem middle_mem (fin : F.Finite) (laws : ∀ r ∈ F, IsProbVec r ∧ ∀ a, 0 < r a)
    (hp : p ∈ F) (hq : q ∈ F) (forced : PairIsForced.{u} F p q) (ne : i ≠ j) {ρ : ℝ}
    (rest : ∀ a, a ≠ i → a ≠ j → q a = ρ * p a) (gain : ρ * p i ≤ q i) (lose : q j ≤ ρ * p j) :
    (fun a => max (ρ * p a) (q a) / ∑ b, max (ρ * p b) (q b)) ∈ F := by
  by_contra out
  let m : Fin (n + 3) → ℝ := fun a => max (ρ * p a) (q a)
  have hm : IsFullSupport m := fun a => lt_max_of_lt_right ((laws q hq).2 a)
  have proper : ∀ r ∈ F, ∃ c, c ∉ top m r := by
    intro r hr
    by_contra! all
    have eq : (fun a => m a / ∑ b, m b) = r := by
      funext a
      rw [div_eq_iff (Finset.sum_pos (fun b _ => hm b) Finset.univ_nonempty).ne', Finset.mul_sum,
        ← Finset.sum_congr rfl fun b _ => le_antisymm (all a b) (all b a), ← Finset.sum_mul,
        (laws r hr).1.2, one_mul]
    exact out (eq ▸ hr)
  obtain ⟨left, right⟩ := max_of_middle rest gain lose
  have topp (a) : a ∈ top m p ↔ a ≠ i := by
    have up (a) (ha : a ≠ i) : a ∈ top m p :=
      (mem_top_left (laws p hp).2 lose a).mpr (max_eq_left_iff.mp (left a ha))
    refine ⟨fun ha eq => ?_, up a⟩
    obtain ⟨c, hc⟩ := proper p hp
    exact hc (if hci : c = i then hci ▸ eq ▸ ha else up c hci)
  have topq (a) : a ∈ top m q ↔ a ≠ j := by
    have up (a) (ha : a ≠ j) : a ∈ top m q :=
      (mem_top_right (laws q hq).2 gain a).mpr (max_eq_right_iff.mp (right a ha))
    refine ⟨fun ha eq => ?_, up a⟩
    obtain ⟨c, hc⟩ := proper q hq
    exact hc (if hcj : c = j then hcj ▸ eq ▸ ha else up c hcj)
  obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by lia)
  classical
  have zero := sum_signs_eq_zero fin laws hp hq forced hm (number_nonneg i k)
    (number_injective i k) (W := Finset.univ.erase i) (fun r hr => ?_) j i
  · have one : (Finset.univ.erase i).powerset.filter (fun B =>
        IsFirst (signed (number i k) B) (top m p) j ∧ IsFirst (signed (number i k) B) (top m q) i)
        = {{j}} := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton, IsFirst, topp, topq]
      constructor
      · rintro ⟨sub, ⟨-, first⟩, -, first'⟩
        have hi : i ∉ B := fun h => Finset.notMem_erase i _ (sub h)
        have only (b) (hb : b ≠ j) : b ∉ B := fun h => by
          have hbi : b ≠ i := fun e => hi (e ▸ h)
          have lt := first' b hb hbi
          simp only [signed, hi, h, ite_true, ite_false, number_fst] at lt
          linarith [number_nonneg i k b]
        have hj : j ∈ B := by
          by_contra h
          have lt := first k hki hkj
          simp only [signed, h, only k hkj, ite_false, number_snd hki] at lt
          linarith [two_le_number (b := k) ne.symm hkj.symm]
        ext b
        rw [Finset.mem_singleton]
        exact ⟨fun h => by_contra fun hb => only b hb h, fun h => h ▸ hj⟩
      · rintro rfl
        refine ⟨by simp [Finset.subset_iff, ne.symm], ⟨ne.symm, fun b hbi hbj => ?_⟩, ne,
          fun b hbj hbi => ?_⟩
        · simp only [signed, Finset.mem_singleton, hbj, ite_true, ite_false]
          linarith [two_le_number (b := k) ne.symm hkj.symm, number_nonneg i k b]
        · simp only [signed, Finset.mem_singleton, hbj, ne, ite_false, number_fst]
          linarith [one_le_number (b := k) hbi]
    rw [one] at zero
    simp at zero
  · obtain ⟨c, hc⟩ := proper r hr
    by_cases hci : c = i
    · refine ⟨k, by simp [hki], fun _ b hb => ?_⟩
      rw [number_snd hki]
      exact one_le_number fun e => hc (hci ▸ e ▸ hb)
    · exact ⟨c, by simp [hci], fun h => absurd h hc⟩

/-- **Four tokens with a gap leave a choice.** Let `j`, `k`, `l`, `i` be four tokens at which the
ratios `q a / p a` are in this order, with a gap between `k` and `l`. Then no finite list forces
the pairing of `p` and `q`. -/
private theorem not_forced_of_gap (fin : F.Finite) (laws : ∀ r ∈ F, IsProbVec r ∧ ∀ a, 0 < r a)
    (hp : p ∈ F) (hq : q ∈ F) {k l : Fin (n + 3)} (hjk : k ≠ j) (hil : l ≠ i)
    (low : q j / p j ≤ q k / p k) (gap : q k / p k < q l / p l) (high : q l / p l ≤ q i / p i) :
    ¬ PairIsForced.{u} F p q := by
  intro forced
  have pos {r} (hr : r ∈ F) (a) : 0 < r a := (laws r hr).2 a
  obtain ⟨ρ, ⟨above, below⟩, generic⟩ := (Ioo_infinite gap).exists_notMem_finite
    (fin.image fun r => r j * q i / (r i * p j))
  let m : Fin (n + 3) → ℝ := fun a => max (ρ * p a) (q a)
  have hm : IsFullSupport m := fun a => lt_max_of_lt_right (pos hq a)
  have less {a} (ha : q a / p a ≤ q k / p k) : q a < ρ * p a :=
    (div_lt_iff₀ (pos hp a)).mp (ha.trans_lt above)
  have more {a} (ha : q l / p l ≤ q a / p a) : ρ * p a < q a :=
    (lt_div_iff₀ (pos hp a)).mp (below.trans_le ha)
  have topp (a) : a ∈ top m p ↔ q a ≤ ρ * p a := mem_top_left (laws p hp).2 (less le_rfl).le a
  have topq (a) : a ∈ top m q ↔ ρ * p a ≤ q a := mem_top_right (laws q hq).2 (more le_rfl).le a
  have hkl : l ≠ k := fun e => gap.ne (by rw [e])
  have hjl : j ≠ l := fun e => (low.trans_lt gap).ne (by rw [e])
  have hik : i ≠ k := fun e => (gap.trans_le high).ne (by rw [e])
  have hij : i ≠ j := fun e => ((low.trans_lt gap).trans_le high).ne (by rw [e])
  classical
  have zero := sum_signs_eq_zero fin laws hp hq forced hm (number_nonneg k l)
    (number_injective k l) (W := {i, j}) (fun r hr => ?_) j i
  · have one : ({i, j} : Finset (Fin (n + 3))).powerset.filter (fun B =>
        IsFirst (signed (number k l) B) (top m p) j ∧ IsFirst (signed (number k l) B) (top m q) i)
        = {{i, j}} := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton, IsFirst, topp, topq]
      constructor
      · rintro ⟨sub, ⟨-, first⟩, -, first'⟩
        have out {b} (hbi : b ≠ i) (hbj : b ≠ j) : b ∉ B := fun h => by
          simpa [hbi, hbj] using sub h
        refine sub.antisymm ?_
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        constructor
        · by_contra h
          have lt := first' l (more le_rfl).le hil
          simp only [signed, h, out hil hjl.symm, ite_false, number_snd hkl] at lt
          linarith [two_le_number (b := l) hik hil.symm]
        · by_contra h
          have lt := first k (less le_rfl).le hjk
          simp only [signed, h, out hik.symm hjk, ite_false, number_fst] at lt
          linarith [number_nonneg k l j]
      · rintro rfl
        refine ⟨subset_rfl, ⟨(less low).le, fun b hb hbj => ?_⟩, (more high).le,
          fun b hb hbi => ?_⟩
        · have hbi : b ≠ i := fun e => (more high).not_ge (e ▸ hb)
          simp only [signed, Finset.mem_insert, Finset.mem_singleton, hbi, hbj, or_true, or_self,
            ite_true, ite_false]
          linarith [two_le_number (b := l) hjk.symm hjl, number_nonneg k l b]
        · have hbj : b ≠ j := fun e => (less low).not_ge (e ▸ hb)
          simp only [signed, Finset.mem_insert, Finset.mem_singleton, hbi, hbj, true_or, or_self,
            ite_true, ite_false]
          linarith [two_le_number (b := l) hik hil.symm, number_nonneg k l b]
    rw [one] at zero
    simp [Finset.card_pair hij] at zero
  · by_contra! both
    obtain ⟨hi, -⟩ := both i (by simp)
    obtain ⟨hj, -⟩ := both j (by simp)
    refine generic ⟨r, hr, ?_⟩
    have eq := le_antisymm (hi j) (hj i)
    simp only [m, max_eq_right (more high).le, max_eq_left (less low).le] at eq
    rw [div_eq_iff (mul_pos (pos hr i) (pos hp j)).ne']
    linear_combination eq

/-! ### The theorem -/

/-- **When a finite list forces a pairing.** Take a finite list of laws on at least three tokens in
which every token has positive probability, and two laws `p` and `q` of the list. Their pairing is
forced if and only if the ratio `q a / p a` is the same number `ρ` at all tokens but two, at least
`ρ` at one of these and at most `ρ` at the other, and the list contains the law proportional to the
larger of `ρ * p` and `q`. -/
theorem pairIsForcedIff : PairIsForcedIff.{u} := by
  intro n F fin laws p hp q hq
  have posp := (laws p hp).2
  have posq := (laws q hq).2
  constructor
  · intro forced
    obtain ⟨i, hi⟩ := Finite.exists_max fun a => q a / p a
    obtain ⟨j, hji, hj⟩ := {a | a ≠ i}.exists_min_image (fun a => q a / p a) (toFinite _)
      (exists_ne i)
    obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by lia)
    by_cases flat : ∀ a, a ≠ i → a ≠ j → q a / p a = q k / p k
    · have rest (a) (hai : a ≠ i) (haj : a ≠ j) : q a = q k / p k * p a :=
        (div_eq_iff (posp a).ne').mp (flat a hai haj)
      have gain := (le_div_iff₀ (posp i)).mp (hi k)
      have lose := (div_le_iff₀ (posp j)).mp (hj k hki)
      exact ⟨i, j, _, hji.symm, rest, gain, lose,
        middle_mem fin laws hp hq forced hji.symm rest gain lose⟩
    · push Not at flat
      obtain ⟨l, hli, hlj, ne⟩ := flat
      rcases ne.lt_or_gt with lt | lt
      · exact (not_forced_of_gap fin laws hp hq hlj hki (hj l hli) lt (hi k) forced).elim
      · exact (not_forced_of_gap fin laws hp hq hkj hli (hj k hki) lt (hi l) forced).elim
  · rintro ⟨i, j, ρ, ne, rest, gain, lose, mid⟩
    intro Ω Ω' _ _ μ μ' _ _ S S' fib fib' cal cal' stab stab' x y
    obtain ⟨up, down⟩ := odds_of_middle (fun a => (posp a).le) (fun a => (posq a).le) rest gain
      lose rfl
    exact (measureReal_eq_measureReal_iff).mp <|
      (pair_law_of_middle fib cal stab hp mid hq ne up down x y).trans
        (pair_law_of_middle fib' cal' stab' hp mid hq ne up down x y).symm

end WhichStep.Replay
