module

public import Mathlib.Data.Fin.Tuple.Sort
public import WhichStep.Basic.Estimation
public import WhichStep.Replay.RescuePlans

/-! # From samplers to plans, and the range from finitely many plans

Take a sampler and draw many independent noises for every later step. The answers under these noises
turn every history into a plan. The chance that the first run fails and the second succeeds is the
mean cost of the two plans that belong to the two histories. With enough noises the frequencies of
the answers are close to their probabilities, so with high probability a history can follow its own
plan. Hence some draw gives two plans that the two histories can follow and whose cost is close to
the value of the sampler.

The results are stated for laws of answer tables below given bounds. If the bounds are the rows of a
kernel, these laws belong to the samplers for this kernel.

* `one_sub_le_mean_overlap`: the mean share that `n` independent draws have in common with their
  law is at least `1 - √(s / n) / 2`, if there are `s` possible values.
* `missBound`: a bound on the probability that a history cannot follow its plan.
* `exists_plans_of_tables`: independent noises turn a sampler into a random plan for every history.
* `exists_followed_plans_near`: two plans near every value that occurs.
* `missBound_draws_le`: for the numbers of places `draws m M` the bound is at most `1 / M`.
* `tableValues`, `exists_ends_near_plans`: the least and the greatest value for given bounds, up to
  `4 * m / M`, from the costs of finitely many plans.
* `plansGiveTheRange`: the same for the samplers of one kernel.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Decision (isCompact_setOf_isProbVec)
open Basic.Probability (IsProbVec IsRowStochastic isProbVec_mul_prod isProbVec_pushMass
  isProbVec_tensor pushMass pushMass_comp tensor tensor_sum totalVariation totalVariation_eq)
open Basic.Sequence (TokenKernel)
open Basic.Compatibility.Inflation (empirical hit)
open scoped Finset

universe u

/-! ### Independent draws and their law -/

section Draws

variable {W X : Type*} [Fintype W] [Fintype X] [DecidableEq X] {p : W → ℝ}

omit [Fintype X] [DecidableEq X] in
/-- For independent draws with the same law, the mean of a product of functions of two different
draws is the product of the means. -/
theorem sum_tensor_mul_two {I : Type*} [Fintype I] [DecidableEq I] (hp : IsProbVec p) {i j : I}
    (ne : i ≠ j) (F G : W → ℝ) :
    ∑ w : I → W, tensor (fun _ => p) w * F (w i) * G (w j) =
      (∑ b, p b * F b) * ∑ b, p b * G b := by
  let p' (l : I) (b : W) : ℝ := p b * (if l = i then F b else 1) * (if l = j then G b else 1)
  have term (w : I → W) : tensor (fun _ => p) w * F (w i) * G (w j) = tensor p' w := by
    simp only [tensor, p', Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  simp only [term, tensor_sum]
  rw [Fintype.prod_eq_mul i j ne]
  · simp [p', ne, ne.symm]
  · rintro l ⟨hi, hj⟩
    simp [p', hi, hj, hp.sum_eq_one]

/-- **Independent draws and their law.** Draw `n` times from the law `p` and look at the values of
`f`, of which there are finitely many. For each value take the smaller one of its probability and of
its share among the draws. The mean of the sum of these numbers is at least `1 - √(s / n) / 2`,
where `s` is the number of possible values. -/
theorem one_sub_le_mean_overlap (hp : IsProbVec p) (f : W → X) {n : ℕ} (hn : 0 < n) :
    1 - √(Fintype.card X / n) / 2 ≤ ∑ u : Fin n → W, tensor (fun _ => p) u *
      ∑ x, min (pushMass f p x) ((#{j | f (u j) = x} : ℝ) / n) := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have law : IsProbVec (tensor fun _ : Fin (n + 1) => p) := isProbVec_tensor fun _ => hp
  have image : IsProbVec (pushMass f p) := isProbVec_pushMass f hp
  have one (i : Fin (n + 1)) (a : X) :
      ∑ w : Fin (n + 1) → W, tensor (fun _ => p) w * hit (f (w i)) a = pushMass f p a := by
    rw [sum_tensor_mul_eval (fun _ => hp) i fun b => hit (f b) a]
    simp [hit, pushMass]
  have two (i j : Fin (n + 1)) (ne : i ≠ j) (a : X) : ∑ w : Fin (n + 1) → W,
      tensor (fun _ => p) w * hit (f (w i)) a * hit (f (w j)) a = pushMass f p a ^ 2 := by
    rw [sum_tensor_mul_two hp ne (fun b => hit (f b) a) fun b => hit (f b) a, sq]
    simp [hit, pushMass]
  have tv := Basic.Estimation.expected_tv_bound (tensor fun _ : Fin (n + 1) => p) law
    (fun u j => f (u j)) (pushMass f p) image one two
  have share (u : Fin (n + 1) → W) (x : X) :
      empirical (fun j => f (u j)) x = (#{j | f (u j) = x} : ℝ) / (n + 1 : ℕ) := by
    simp [empirical, hit, Finset.sum_boole]
  have distance (u : Fin (n + 1) → W) :
      totalVariation (empirical fun j => f (u j)) (pushMass f p) =
        1 - ∑ x, min (pushMass f p x) ((#{j | f (u j) = x} : ℝ) / (n + 1 : ℕ)) := by
    have mass : ∑ x, empirical (fun j => f (u j)) x = 1 := by
      simp only [share, ← Finset.sum_div, ← Nat.cast_sum]
      rw [← Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)]
      simp only [Finset.card_univ, Fintype.card_fin]
      exact div_self (by positivity)
    rw [totalVariation_eq (mass.trans image.sum_eq_one.symm), mass]
    simp only [share, min_comm]
  simp only [distance, mul_sub, mul_one, Finset.sum_sub_distrib, law.sum_eq_one] at tv
  have root : √((#{a | 0 < pushMass f p a} - 1 : ℝ) / (n + 1)) ≤
      √(Fintype.card X / (n + 1 : ℕ)) := by
    refine Real.sqrt_le_sqrt ?_
    push_cast
    gcongr
    have : (#{a | 0 < pushMass f p a} : ℝ) ≤ Fintype.card X := by
      exact_mod_cast Finset.card_le_univ _
    linarith
  linarith

/-- **A good draw near the mean.** A cost lies between `0` and `1`, and a draw that is not good has
the number `miss ≥ 1`. If the mean of `miss` is at most `δ < 1`, then some good draw has a cost that
exceeds the mean cost by at most `δ`. -/
theorem exists_good_le {Ω : Type*} [Fintype Ω] {ν : Ω → ℝ} (law : IsProbVec ν) {cost miss : Ω → ℝ}
    (range : ∀ ω, cost ω ∈ Icc (0 : ℝ) 1) {good : Ω → Prop} (missed : ∀ ω, ¬good ω → 1 ≤ miss ω)
    (nonneg : ∀ ω, 0 ≤ miss ω) {δ : ℝ} (small : δ < 1) (rare : ∑ ω, ν ω * miss ω ≤ δ) :
    ∃ ω, good ω ∧ cost ω ≤ ∑ ω, ν ω * cost ω + δ := by
  by_contra! h
  have : Nonempty Ω := law.nonempty
  obtain ⟨ω₀, least⟩ := Finite.exists_min fun ω => cost ω + miss ω
  have low : cost ω₀ + miss ω₀ ≤ ∑ ω, ν ω * cost ω + δ := by
    calc _ ≤ ∑ ω, ν ω * (cost ω + miss ω) := law.le_average least
      _ = ∑ ω, ν ω * cost ω + ∑ ω, ν ω * miss ω := by simp only [mul_add, Finset.sum_add_distrib]
      _ ≤ _ := by gcongr
  by_cases good₀ : good ω₀
  · linarith [h ω₀ good₀, nonneg ω₀]
  · have every (ω : Ω) : 1 ≤ miss ω := missed ω fun hω => by
      linarith [h ω hω, (range ω).2, missed ω₀ good₀, (range ω₀).1]
    linarith [law.le_average every]

end Draws

/-! ### Every sampler gives a random plan for every history -/

section Plans

variable {V : Type u} [Fintype V] [DecidableEq V] {q : ℕ → ℕ}

/-- A bound on the probability that a history cannot follow its own plan of depth `l` up to `η`. -/
noncomputable def missBound (q : ℕ → ℕ) (η : ℝ) : ℕ → ℝ
  | 0 => 0
  | l + 1 => (√(planCount q l / q (l + 1)) / 2 + missBound q η l) / η

/-- The number of plans is what its name says. -/
theorem card_plan (q : ℕ → ℕ) (l : ℕ) : Fintype.card (Plan q l) = planCount q l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have := Fintype.card_fun (α := Fin (q (l + 1))) (β := Plan q l)
    rw [Fintype.card_fin, ih] at this
    exact this

omit [DecidableEq V] in
/-- One step from a sampler to plans, for one history and with the later steps fixed. The next token
`b` has the law `K b` and leads to the plan `x b`, and it is bad with `off b = 1` and good with
`off b = 0`. Then the smaller ones of the bounds on good tokens with a plan and of the shares `e` of
the plans have a sum that is smaller by at most the probability of a bad token. -/
theorem overlap_le_add_bad {X : Type*} [Fintype X] [DecidableEq X] {K : V → ℝ}
    (nonneg : ∀ b, 0 ≤ K b) (x : V → X) (good : V → Prop) [DecidablePred good] (e : X → ℝ) :
    ∑ y, min (pushMass x K y) (e y) ≤
      ∑ y, min (∑ b with (if good b then some (x b) else none) = some y, K b) (e y) +
        ∑ b, K b * (if good b then 0 else 1) := by
  let bad (y : X) : ℝ := ∑ b, if x b = y then K b * (if good b then 0 else 1) else 0
  have bad0 (y : X) : 0 ≤ bad y := Finset.sum_nonneg fun b _ => by
    split
    · split
      · simp
      · simpa using nonneg b
    · exact le_rfl
  have total : ∑ b, K b * (if good b then 0 else 1) = ∑ y, bad y := by
    simp only [bad]
    rw [Finset.sum_comm]
    simp
  have split (y : X) : pushMass x K y =
      ∑ b with (if good b then some (x b) else none) = some y, K b + bad y := by
    simp only [pushMass, bad, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : good b <;> by_cases hy : x b = y <;> simp [hb, hy]
  rw [total, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [split, ← min_add_add_right]
  exact min_le_min le_rfl (le_add_of_nonneg_right (bad0 y))

open Classical in
/-- **A sampler gives a random plan for every history.** Take laws of answer tables with the kernel
`K`, and draw `q (l + 1)` independent tables for the step at which `l + 1` tokens are missing. This
gives every history of length `r` a random plan of depth `l`. For any two of these histories the
mean cost of their plans is the probability that the first run fails and the second succeeds. And
each of them can follow its plan up to `η`, except with probability at most `missBound q η l`. -/
theorem exists_plans_of_tables {K : TokenKernel V} (hK : IsRowStochastic K) {M : AnswerTables V}
    (hM : HasKernel K M) (hq : ∀ l, 0 < q (l + 1)) {g : List V → ℝ}
    (hg : ∀ h, g h = 0 ∨ g h = 1) {η : ℝ} (hη : 0 < η) (l : ℕ) :
    ∀ r : ℕ, ∃ (Ω : Type u) (_ : Fintype Ω) (ν : Ω → ℝ) (π : Ω → List V → Plan q l),
      IsProbVec ν ∧
      (∀ h h', h.length = r → h'.length = r →
        ∑ ω, ν ω * planCost q l (π ω h) (π ω h') = tableMean M (rescues g) l h h') ∧
      ∀ h, h.length = r →
        ∑ ω, ν ω * (if Follows q K g η l h (π ω h) then 0 else 1) ≤ missBound q η l := by
  induction l with
  | zero =>
    intro r
    let plan (h : List V) : Plan q 0 := (decide (g h = 1) : Bool)
    have outcome (h : List V) : (plan h).outcome = decide (g h = 1) := rfl
    refine ⟨PUnit, inferInstance, fun _ => 1, fun _ => plan, ⟨fun _ => zero_le_one, by simp⟩,
      fun h h' _ _ => ?_, fun h _ => ?_⟩
    · rw [tableMean_zero]
      rcases hg h with e | e <;> rcases hg h' with e' | e' <;>
        simp [planCost, outcome, rescues, e, e']
    · have follows : Follows q K g η 0 h (plan h) := by
        simp only [Follows, outcome]
        rcases hg h with e | e <;> simp [e]
      simp [follows, missBound]
  | succ l ih =>
    intro r
    obtain ⟨Ω, _, ν, π, law, mean, miss⟩ := ih (r + 1)
    have lawM : IsProbVec (M r) := ⟨(hM r).1, (hM r).2.1⟩
    let μ : (Fin (q (l + 1)) → List.Vector V r → V) → ℝ := tensor fun _ => M r
    have lawμ : IsProbVec μ := isProbVec_tensor fun _ => lawM
    let plan (z : (Fin (q (l + 1)) → List.Vector V r → V) × Ω) (h : List V) : Plan q (l + 1) :=
      if len : h.length = r then fun j => π z.2 (h ++ [z.1 j ⟨h, len⟩])
      else Classical.choice (nonempty_plan q (l + 1))
    have place (z : (Fin (q (l + 1)) → List.Vector V r → V) × Ω) {h : List V} (len : h.length = r)
        (j : Fin (q (l + 1))) : (plan z h).place j = π z.2 (h ++ [z.1 j ⟨h, len⟩]) := by
      have eq : plan z h = fun j => π z.2 (h ++ [z.1 j ⟨h, len⟩]) := dite_eq_left len
      rw [eq]
      rfl
    have qpos : (0 : ℝ) < q (l + 1) := by exact_mod_cast hq l
    refine ⟨(Fin (q (l + 1)) → List.Vector V r → V) × Ω, inferInstance, fun z => μ z.1 * ν z.2,
      plan, isProbVec_mul_prod lawμ law, fun h h' len len' => ?_, fun h len => ?_⟩
    · have eq := tableMean_succ_eq_sum M (rescues g) l (⟨h, len⟩ : List.Vector V r) ⟨h', len'⟩
      simp only at eq
      rw [eq, Fintype.sum_prod_type]
      have inner (u : Fin (q (l + 1)) → List.Vector V r → V) :
          ∑ ω, μ u * ν ω * planCost q (l + 1) (plan (u, ω) h) (plan (u, ω) h') =
            (∑ j, μ u * tableMean M (rescues g) l (h ++ [u j ⟨h, len⟩])
              (h' ++ [u j ⟨h', len'⟩])) / q (l + 1) := by
        have later (j : Fin (q (l + 1))) := mean (h ++ [u j ⟨h, len⟩]) (h' ++ [u j ⟨h', len'⟩])
          (by simp [len]) (by simp [len'])
        simp only [planCost, place _ len, place _ len', ← later, mul_div_assoc', ← Finset.sum_div,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [mul_assoc]
      have each (j : Fin (q (l + 1))) := sum_tensor_mul_eval (p := fun _ => M r) (fun _ => lawM) j
        fun w => tableMean M (rescues g) l (h ++ [w ⟨h, len⟩]) (h' ++ [w ⟨h', len'⟩])
      simp only [inner]
      rw [← Finset.sum_div, Finset.sum_comm]
      simp only [μ, each, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_cancel_left₀ _ qpos.ne']
    · let next (ω : Ω) (b : V) : Plan q l := π ω (h ++ [b])
      let good (ω : Ω) (b : V) : Prop := Follows q K g η l (h ++ [b]) (next ω b)
      let bad (ω : Ω) : ℝ := ∑ b, K h b * (if good ω b then 0 else 1)
      let common (u : Fin (q (l + 1)) → List.Vector V r → V) (ω : Ω) : ℝ :=
        ∑ x, min (pushMass (next ω) (K h) x)
          ((#{j | next ω (u j ⟨h, len⟩) = x} : ℝ) / q (l + 1))
      have bad0 (ω : Ω) : 0 ≤ bad ω := Finset.sum_nonneg fun b _ =>
        mul_nonneg ((hK h).nonneg b) (by split <;> simp)
      have common1 (u) (ω : Ω) : common u ω ≤ 1 := by
        calc _ ≤ ∑ x, pushMass (next ω) (K h) x := Finset.sum_le_sum fun x _ => min_le_left _ _
          _ = 1 := (isProbVec_pushMass _ (hK h)).sum_eq_one
      have pointwise (u) (ω : Ω) : (if Follows q K g η (l + 1) h (plan (u, ω) h) then (0 : ℝ)
          else 1) ≤ (1 - common u ω + bad ω) / η := by
        split
        · exact div_nonneg (by linarith [common1 u ω, bad0 ω]) hη.le
        · next no =>
          rw [le_div_iff₀ hη, one_mul]
          by_contra! small
          refine no ⟨fun b => if good ω b then some (next ω b) else none, fun b x hx => ?_, ?_⟩
          · by_cases hb : good ω b
            · simp only [hb, ite_true, Option.some.injEq] at hx
              exact hx ▸ hb
            · simp [hb] at hx
          · have key := overlap_le_add_bad (hK h).nonneg (next ω) (good ω)
              fun x => (#{j | next ω (u j ⟨h, len⟩) = x} : ℝ) / q (l + 1)
            simp only [place (u, ω) len]
            change common u ω ≤ _ + bad ω at key
            linarith
      have drawn (ω : Ω) : 1 - ∑ u, μ u * common u ω ≤ √(planCount q l / q (l + 1)) / 2 := by
        have key := one_sub_le_mean_overlap lawM
          (fun w : List.Vector V r → V => next ω (w ⟨h, len⟩)) (hq l)
        have image : pushMass (fun w : List.Vector V r → V => next ω (w ⟨h, len⟩)) (M r) =
            pushMass (next ω) (K h) := by
          rw [show (fun w : List.Vector V r → V => next ω (w ⟨h, len⟩)) =
            next ω ∘ fun w => w ⟨h, len⟩ from rfl, ← pushMass_comp]
          exact congrArg _ (funext ((hM r).2.2 ⟨h, len⟩))
        rw [image, card_plan] at key
        change _ ≤ ∑ u, μ u * common u ω at key
        linarith
      have badMean : ∑ ω, ν ω * bad ω ≤ missBound q η l := by
        calc _ = ∑ b, K h b * ∑ ω, ν ω * (if good ω b then 0 else 1) := by
              simp only [bad, Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun ω _ =>
                mul_left_comm _ _ _
          _ ≤ ∑ b, K h b * missBound q η l := Finset.sum_le_sum fun b _ =>
              mul_le_mul_of_nonneg_left (miss (h ++ [b]) (by simp [len])) ((hK h).nonneg b)
          _ = _ := by rw [← Finset.sum_mul, (hK h).sum_eq_one, one_mul]
      calc _ ≤ ∑ z : (Fin (q (l + 1)) → List.Vector V r → V) × Ω,
            μ z.1 * ν z.2 * ((1 - common z.1 z.2 + bad z.2) / η) :=
            Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (pointwise z.1 z.2)
              (mul_nonneg (lawμ.nonneg _) (law.nonneg _))
        _ = (∑ ω, ν ω * (1 - ∑ u, μ u * common u ω) + ∑ ω, ν ω * bad ω) / η := by
            rw [Fintype.sum_prod_type_right, ← Finset.sum_add_distrib, Finset.sum_div]
            refine Finset.sum_congr rfl fun ω _ => ?_
            have one : ∑ u, μ u = 1 := lawμ.sum_eq_one
            calc _ = ν ω * (∑ u, μ u * (1 - common u ω + bad ω)) / η := by
                  rw [Finset.mul_sum, Finset.sum_div]
                  exact Finset.sum_congr rfl fun u _ => by ring
              _ = _ := by
                  simp only [mul_add, mul_sub, mul_one, Finset.sum_add_distrib,
                    Finset.sum_sub_distrib, ← Finset.sum_mul, one, one_mul]
        _ ≤ (√(planCount q l / q (l + 1)) / 2 + missBound q η l) / η := by
            refine div_le_div_of_nonneg_right (add_le_add ?_ badMean) hη.le
            calc _ ≤ ∑ ω, ν ω * (√(planCount q l / q (l + 1)) / 2) := Finset.sum_le_sum fun ω _ =>
                  mul_le_mul_of_nonneg_left (drawn ω) (law.nonneg ω)
              _ = _ := by rw [← Finset.sum_mul, law.sum_eq_one, one_mul]
        _ = missBound q η (l + 1) := rfl

open Classical in
/-- **Two plans near every value that occurs.** The next token may have every law below `k`. Two
runs start from histories of equal length, `m` tokens follow, and `r` is the probability that the
first run fails and the second succeeds under some laws of answer tables below `k`. If
`2 * missBound q η m < 1`, then two plans that the two histories can follow up to `η` have a cost of
at most `r + 2 * missBound q η m`, and two such plans have a cost of at least
`r - 2 * missBound q η m`. -/
theorem exists_followed_plans_near {k : TokenKernel V} {M : AnswerTables V} (hM : IsBelow k M)
    (hq : ∀ l, 0 < q (l + 1)) {g : List V → ℝ} (hg : ∀ h, g h = 0 ∨ g h = 1) {η : ℝ} (hη : 0 < η)
    {m : ℕ} (small : 2 * missBound q η m < 1) {h h' : List V} (len : h.length = h'.length) :
    (∃ a a', Follows q k g η m h a ∧ Follows q k g η m h' a' ∧
      planCost q m a a' ≤ tableMean M (rescues g) m h h' + 2 * missBound q η m) ∧
    ∃ a a', Follows q k g η m h a ∧ Follows q k g η m h' a' ∧
      tableMean M (rescues g) m h h' - 2 * missBound q η m ≤ planCost q m a a' := by
  obtain ⟨K, hK, kernel, below⟩ := hM.exists_kernel
  have larger {w : List V} {a : Plan q m} (ha : Follows q K g η m w a) : Follows q k g η m w a :=
    ha.mono fun v _ _ => below v
  obtain ⟨Ω, _, ν, π, law, mean, miss⟩ := exists_plans_of_tables hK kernel hq hg hη m h.length
  rw [← mean h h' rfl len.symm]
  let off (h : List V) (ω : Ω) : ℝ := if Follows q K g η m h (π ω h) then 0 else 1
  have off0 (h : List V) (ω : Ω) : 0 ≤ off h ω := by
    simp only [off]
    split <;> norm_num
  have rare : ∑ ω, ν ω * (off h ω + off h' ω) ≤ 2 * missBound q η m := by
    simp only [mul_add, Finset.sum_add_distrib]
    linarith [miss h rfl, miss h' len.symm]
  have missed (ω : Ω) (no : ¬(Follows q K g η m h (π ω h) ∧ Follows q K g η m h' (π ω h'))) :
      1 ≤ off h ω + off h' ω := by
    by_cases one : Follows q K g η m h (π ω h)
    · have two : ¬Follows q K g η m h' (π ω h') := fun two => no ⟨one, two⟩
      have : off h' ω = 1 := ite_eq_right two
      linarith [off0 h ω]
    · have : off h ω = 1 := ite_eq_right one
      linarith [off0 h' ω]
  have cost (ω : Ω) := planCost_mem_Icc m (π ω h) (π ω h')
  constructor
  · obtain ⟨ω, ⟨one, two⟩, near⟩ := exists_good_le law cost missed
      (fun ω => add_nonneg (off0 h ω) (off0 h' ω)) small rare
    exact ⟨_, _, larger one, larger two, near⟩
  · obtain ⟨ω, ⟨one, two⟩, near⟩ := exists_good_le law
      (cost := fun ω => 1 - planCost q m (π ω h) (π ω h'))
      (fun ω => ⟨sub_nonneg.mpr (cost ω).2, sub_le_self _ (cost ω).1⟩) missed
      (fun ω => add_nonneg (off0 h ω) (off0 h' ω)) small rare
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, law.sum_eq_one] at near
    exact ⟨_, _, larger one, larger two, by linarith⟩

end Plans

/-! ### Numbers of places that are large enough -/

section Numbers

/-- The second number in the table `drawsAndPlans` is the number of plans. -/
theorem planCount_draws (m M l : ℕ) : planCount (draws m M) l = (drawsAndPlans m M l).2 := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [planCount, ih]
    rfl

/-- The number of places in a plan of depth `l + 1`. -/
theorem draws_succ (m M l : ℕ) : draws m M (l + 1) =
    planCount (draws m M) l * M ^ 4 * (2 * M) ^ (2 * (m - (l + 1))) := by
  rw [planCount_draws]
  rfl

/-- There is at least one plan of every depth. -/
theorem planCount_pos (q : ℕ → ℕ) (l : ℕ) : 0 < planCount q l := by
  induction l with
  | zero => exact two_pos
  | succ l ih => exact Nat.pow_pos ih

/-- Every plan of positive depth has a place. -/
theorem draws_succ_pos (m : ℕ) {M : ℕ} (hM : 0 < M) (l : ℕ) : 0 < draws m M (l + 1) := by
  have := planCount_pos (draws m M) l
  rw [draws_succ]
  positivity

/-- **Enough places.** With `draws m M` places a history cannot follow its own plan of depth `l` up
to `1 / M` with a probability of at most `1 / M * (1 / (2 * M)) ^ (m - l)`. For `l = m` this is
`1 / M`. -/
theorem missBound_draws_le (m : ℕ) {M : ℕ} (hM : 0 < M) {l : ℕ} (hl : l ≤ m) :
    missBound (draws m M) (1 / M) l ≤ 1 / M * (1 / (2 * M)) ^ (m - l) := by
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  induction l with
  | zero =>
    simp only [missBound]
    positivity
  | succ l ih =>
    obtain ⟨k, hk⟩ : ∃ k, m - (l + 1) = k := ⟨_, rfl⟩
    have ih := ih (by omega)
    rw [show m - l = k + 1 by omega] at ih
    have P0 : (0 : ℝ) < planCount (draws m M) l := by exact_mod_cast planCount_pos _ l
    have root : √(planCount (draws m M) l / draws m M (l + 1)) = 1 / (M ^ 2 * (2 * M) ^ k) := by
      have square : (planCount (draws m M) l / draws m M (l + 1) : ℝ) =
          (1 / (M ^ 2 * (2 * M) ^ k)) ^ 2 := by
        rw [draws_succ, hk]
        push_cast
        field_simp
        ring
      rw [square]
      exact Real.sqrt_sq (by positivity)
    rw [missBound, root, hk, div_le_iff₀ (by positivity)]
    calc _ ≤ 1 / ((M : ℝ) ^ 2 * (2 * M) ^ k) / 2 + 1 / M * (1 / (2 * M)) ^ (k + 1) := by gcongr
      _ = 1 / M * (1 / (2 * M)) ^ k * (1 / (M : ℝ)) := by
        simp only [one_div_pow, pow_succ]
        field_simp
        norm_num

end Numbers

/-! ### The two ends -/

section Ends

variable {V : Type u} [Fintype V] [DecidableEq V] {k K : TokenKernel V}

/-- The means of the question `c` about two runs of `m` more steps from `h` and from `h'`, under all
laws of answer tables in which every answer `b` to a history `w` has at most the probability
`k w b`. -/
noncomputable def tableValues (k : TokenKernel V) (c : List V → List V → ℝ) (m : ℕ)
    (h h' : List V) : Set ℝ :=
  (fun M : AnswerTables V => tableMean M c m h h') '' {M | IsBelow k M}

/-- The means under all laws of answer tables below given bounds form a compact set. -/
theorem isCompact_tableValues (k : TokenKernel V) (c : List V → List V → ℝ) (m : ℕ)
    (h h' : List V) : IsCompact (tableValues k c m h h') := by
  refine IsCompact.image ?_ (continuous_tableMean c m h h')
  have tables : {M : AnswerTables V | IsBelow k M} = univ.pi fun r => {p | IsProbVec p} ∩
      ⋂ g : List.Vector V r, ⋂ b : V, {p | pushMass (fun w : List.Vector V r → V => w g) p b ≤
        k g.1 b} := by
    ext M
    simp [IsBelow]
  rw [tables]
  refine isCompact_univ_pi fun r => isCompact_setOf_isProbVec.inter_right ?_
  refine isClosed_iInter fun g => isClosed_iInter fun b => isClosed_le ?_ continuous_const
  simp only [pushMass]
  refine continuous_finsetSum _ fun w _ => ?_
  split
  · fun_prop
  · exact continuous_const

/-- For the rows of a kernel the means under laws of answer tables are the values that occur under
samplers for this kernel. -/
theorem pairValues_eq_tableValues (hK : IsRowStochastic K) (c : List V → List V → ℝ) (m : ℕ)
    {h h' : List V} (len : h.length = h'.length) :
    pairValues K c m h h' = tableValues K c m h h' := by
  ext r
  constructor
  · rintro ⟨U, _, μ, f, _, sampler, rfl⟩
    obtain ⟨M, hM, eq⟩ := exists_tables_of_sampler hK sampler
    exact ⟨M, fun r => ⟨⟨(hM r).1, (hM r).2.1⟩, fun g b => ((hM r).2.2 g b).le⟩, eq c m len le_rfl⟩
  · rintro ⟨M, hM, rfl⟩
    obtain ⟨U, space, μ, f, prob, sampler, eq⟩ :=
      exists_sampler_of_tableMean hK (hM.hasKernel hK) (h.length + m)
    exact ⟨U, space, μ, f, prob, sampler, eq c m len le_rfl⟩

/-- **Plans give both ends for all bounds.** The next token may have every law below the bounds `k`,
which are not negative and have row sums of at least `1`. Two runs start from different histories of
equal length, and `m` tokens follow. The sets `A` and `A'` contain all plans that the two histories
can follow up to `1 / M`, and only plans that they can follow up to `2 / M`. Then the least and the
greatest cost of a plan in `A` with a plan in `A'` differ by at most `4 * m / M` from the least and
the greatest probability that the first run fails and the second succeeds. -/
theorem exists_ends_near_plans (m : ℕ) {M : ℕ} (hM : 4 ≤ M) (nonneg : ∀ h b, 0 ≤ k h b)
    (mass : ∀ h, 1 ≤ ∑ b, k h b) {g : List V → ℝ} (hg : ∀ h, g h = 0 ∨ g h = 1) {h h' : List V}
    (len : h.length = h'.length) (ne : h ≠ h') {A A' : Set (Plan (draws m M) m)}
    (hA : {a | Follows (draws m M) k g (1 / M) m h a} ⊆ A)
    (hA2 : A ⊆ {a | Follows (draws m M) k g (2 / M) m h a})
    (hA' : {a | Follows (draws m M) k g (1 / M) m h' a} ⊆ A')
    (hA2' : A' ⊆ {a | Follows (draws m M) k g (2 / M) m h' a}) :
    ∃ low high least greatest : ℝ,
      IsLeast (tableValues k (rescues g) m h h') low ∧
      IsGreatest (tableValues k (rescues g) m h h') high ∧
      IsLeast (image2 (planCost (draws m M) m) A A') least ∧
      IsGreatest (image2 (planCost (draws m M) m) A A') greatest ∧
      |least - low| ≤ 4 * m / M ∧ |greatest - high| ≤ 4 * m / M := by
  have M4 : (4 : ℝ) ≤ M := by exact_mod_cast hM
  have M0 : (0 : ℝ) < M := by linarith
  have places := draws_succ_pos m (by omega : 0 < M)
  have quarter : (1 : ℝ) / M ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) M4
  have rare : 2 * missBound (draws m M) (1 / M) m < 1 := by
    have key := missBound_draws_le m (by omega : 0 < M) le_rfl
    rw [Nat.sub_self, pow_zero, mul_one] at key
    linarith
  have small : 2 * missBound (draws m M) (1 / M) m ≤ 4 * m / M := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [missBound]
    · have key := missBound_draws_le m (by omega : 0 < M) le_rfl
      rw [Nat.sub_self, pow_zero, mul_one] at key
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      calc _ ≤ 2 * (1 / (M : ℝ)) := by gcongr
        _ = 2 / M := by ring
        _ ≤ 4 * m / M := by gcongr; linarith
  have compact := isCompact_tableValues k (rescues g) m h h'
  have occurs : (tableValues k (rescues g) m h h').Nonempty :=
    (show {M : AnswerTables V | IsBelow k M}.Nonempty from exists_isBelow nonneg mass).image _
  obtain ⟨low, isLow⟩ := compact.exists_isLeast occurs
  obtain ⟨high, isHigh⟩ := compact.exists_isGreatest occurs
  have back {a a' : Plan (draws m M) m} (ha : a ∈ A) (ha' : a' ∈ A') :
      ∃ r ∈ tableValues k (rescues g) m h h', |r - planCost (draws m M) m a a'| ≤ 4 * m / M := by
    obtain ⟨N, hN, close⟩ := exists_tables_near_planCost places nonneg mass hg (η := 2 / M)
      (by positivity) len ne (hA2 ha) (hA2' ha')
    exact ⟨_, ⟨N, hN, rfl⟩, close.trans_eq (by ring)⟩
  have finite : (image2 (planCost (draws m M) m) A A').Finite := (toFinite A).image2 _ (toFinite A')
  obtain ⟨N, hN, eqN⟩ := isLow.1
  obtain ⟨N', hN', eqN'⟩ := isHigh.1
  obtain ⟨⟨a, a', ha, ha', below⟩, -⟩ :=
    exists_followed_plans_near hN places hg (η := 1 / M) (by positivity) rare len
  obtain ⟨-, b, b', hb, hb', above⟩ :=
    exists_followed_plans_near hN' places hg (η := 1 / M) (by positivity) rare len
  simp only at eqN eqN'
  rw [eqN] at below
  rw [eqN'] at above
  have nonempty : (image2 (planCost (draws m M) m) A A').Nonempty := ⟨_, a, hA ha, a', hA' ha', rfl⟩
  obtain ⟨least, inLeast, isLeast⟩ := exists_min_image _ id finite nonempty
  obtain ⟨greatest, inGreatest, isGreatest⟩ := exists_max_image _ id finite nonempty
  refine ⟨low, high, least, greatest, isLow, isHigh, ⟨inLeast, isLeast⟩, ⟨inGreatest, isGreatest⟩,
    abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · obtain ⟨c, hc, c', hc', rfl⟩ := inLeast
    obtain ⟨r, hr, close⟩ := back hc hc'
    linarith [(abs_le.mp close).2, isLow.2 hr]
  · have : least ≤ planCost (draws m M) m a a' := isLeast _ ⟨a, hA ha, a', hA' ha', rfl⟩
    linarith
  · have : planCost (draws m M) m b b' ≤ greatest := isGreatest _ ⟨b, hA hb, b', hA' hb', rfl⟩
    linarith
  · obtain ⟨c, hc, c', hc', rfl⟩ := inGreatest
    obtain ⟨r, hr, close⟩ := back hc hc'
    linarith [(abs_le.mp close).1, isHigh.2 hr]

end Ends

/-- The least and the greatest cost of two plans that the two histories can follow give the two ends
of the range up to `4 * m / M`. -/
theorem plansGiveTheRange : PlansGiveTheRange := by
  intro m M hM V _ _ K hK g hg h h' len ne A A' hA hA2 hA' hA2'
  rw [pairValues_eq_tableValues hK _ m len]
  exact exists_ends_near_plans m hM (fun h => (hK h).nonneg) (fun h => (hK h).sum_eq_one.ge) hg len
    ne hA hA2 hA' hA2'

end WhichStep.Replay
