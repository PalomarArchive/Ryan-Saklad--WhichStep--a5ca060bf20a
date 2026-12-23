module

public import WhichStep.Replay.FairSplit

/-! # No property of a fair split can be dropped

The runs have two steps. Let `D₀` and `D₁` be the changes of the expected outcome at the two
steps. For each of the five properties of a fair split there is a rule that has the other four
(`fairSplitNeedsEveryProperty`).

| property that fails | credit of the first step | credit of the last step |
|---|---|---|
| total | `0` | `0` |
| linear | `D₀ + D₀ D₁` | `D₁ - D₀ D₁` |
| null | `0` | `D₀ + D₁` |
| pairing-free | `g - m` | `m - E g` |
| copies | `D₀ + d` | `D₁ - d` |

Here `g` is the outcome, and `m` is its mean when the noise of the first step is drawn again and
the noise of the last step is kept. The number `d` is zero except for one kernel on two tokens.
The first token is fair. The last one is fair after `false`, and it is `true` with probability
`2/3` after `true`. For this kernel `d` is the outcome of `false, true` minus the outcome of
`false, false`.
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open MeasureTheory
open Basic.Decision (integral_comp_eq_sum_fibres)
open Basic.Probability (IsProbVec IsRowStochastic fairCoin isProbVec_fairCoin toMeasure
  toMeasure_real_setOf)
open Basic.Sequence (TokenKernel before rollout rollout_apply)

/-! ### Moving credit from the last step to the first -/

/-- The change of the expected outcome, with the amount `e` moved from the last step to the
first. The amount is given as a rule that has the same number for both steps. -/
private noncomputable def moved (e : CreditRule 2) : CreditRule 2 := fun K μ f g u t =>
  advantageCredit 2 K μ f g u t + (if t = 0 then 1 else -1) * e K μ f g u t

private theorem moved_total {e : CreditRule 2}
    (same : ∀ {V : Type} [Fintype V] [DecidableEq V] {U : Type} [MeasurableSpace U]
      (K : TokenKernel V) (μ : Measure U) (f : List V → U → V) (g : List V → ℝ) (u : Fin 2 → U),
      e K μ f g u 0 = e K μ f g u 1) : CreditRule.Total (moved e) := by
  intro V _ _ K U _ μ f u case g
  have total := (isFairSplit_advantageCredit 2).total case g
  rw [Fin.sum_univ_two] at total ⊢
  simp only [moved, same, ite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false]
  linarith

private theorem moved_linear {e : CreditRule 2} (h : e.Linear) :
    CreditRule.Linear (moved e) := by
  intro V _ _ K U _ μ f u case c g g' t
  have one := (isFairSplit_advantageCredit 2).linear case c g g' t
  have two := h case c g g' t
  simp only [moved] at one two ⊢
  rw [one, two]
  ring

private theorem moved_null {e : CreditRule 2} (h : e.Null) : CreditRule.Null (moved e) := by
  intro V _ _ K U _ μ f u case g t ignores
  have one := (isFairSplit_advantageCredit 2).null case g t ignores
  have two := h case g t ignores
  simp only [moved] at one two ⊢
  rw [one, two]
  ring

private theorem moved_pairingFree {e : CreditRule 2} (h : e.PairingFree) :
    CreditRule.PairingFree (moved e) := by
  intro V _ _ K U U' _ _ μ μ' f f' u u' case case' same g t
  have one := (isFairSplit_advantageCredit 2).pairingFree case case' same g t
  have two := h case case' same g t
  simp only [moved] at one two ⊢
  rw [one, two]

private theorem moved_copies {e : CreditRule 2} (h : e.Copies) :
    CreditRule.Copies (moved e) := by
  intro V W _ _ _ _ π K P U _ μ f f' u split lift case case' g t
  have one := (isFairSplit_advantageCredit 2).copies π split lift case case' g t
  have two := h π split lift case case' g t
  simp only [moved] at one two ⊢
  rw [one, two]

/-- If the amount is not zero in some case, then the rule is not a fair split. -/
private theorem not_isFairSplit_moved {e : CreditRule 2} {V : Type} [Fintype V] [DecidableEq V]
    {U : Type} [MeasurableSpace U] {K : TokenKernel V} {μ : Measure U} {f : List V → U → V}
    {u : Fin 2 → U} (case : IsCase K μ f u) {g : List V → ℝ} (ne : e K μ f g u 0 ≠ 0) :
    ¬ IsFairSplit (moved e) := by
  intro fair
  have same := (uniqueFairSplit 2).2 (moved e) fair case g 0
  simp only [moved, advantageCredit, ite_true, one_mul, add_eq_left] at same
  exact ne same

/-- The number `F x y` for both steps, where `x` and `y` are the changes of the expected outcome
at the two steps. -/
private noncomputable def ofChanges (F : ℝ → ℝ → ℝ) : CreditRule 2 := fun K μ f g u _ =>
  F (advantageCredit 2 K μ f g u 0) (advantageCredit 2 K μ f g u 1)

private theorem ofChanges_pairingFree (F : ℝ → ℝ → ℝ) :
    CreditRule.PairingFree (ofChanges F) := by
  intro V _ _ K U U' _ _ μ μ' f f' u u' case case' same g t
  have first := (isFairSplit_advantageCredit 2).pairingFree case case' same g 0
  have last := (isFairSplit_advantageCredit 2).pairingFree case case' same g 1
  simp only [ofChanges] at first last ⊢
  rw [first, last]

private theorem ofChanges_copies (F : ℝ → ℝ → ℝ) : CreditRule.Copies (ofChanges F) := by
  intro V W _ _ _ _ π K P U _ μ f f' u split lift case case' g t
  have first := (isFairSplit_advantageCredit 2).copies π split lift case case' g 0
  have last := (isFairSplit_advantageCredit 2).copies π split lift case case' g 1
  simp only [ofChanges] at first last ⊢
  rw [first, last]

/-! ### Two independent bits -/

/-- Two independent bits of law `p`, each equal to its noise, on the run `true, true`. -/
private theorem bitsCase {p : Bool → ℝ} (hp : IsProbVec p) (pos : ∀ b, 0 < p b)
    (rational : ∀ b, ∃ q : ℚ, p b = q) :
    IsCase (T := 2) (fun _ => p) (toMeasure p hp) (fun _ z => z) fun _ => true where
  prob := inferInstance
  rows := fun _ => hp
  rational := fun _ _ => rational
  sampler := ⟨fun _ _ => MeasurableSet.of_discrete, fun _ _ a => by
    rw [toMeasure_real_setOf]
    simp⟩
  possible := fun _ => pos _

/-- The law of a fair bit. -/
private noncomputable abbrev fairNoise : Measure Bool := toMeasure fairCoin isProbVec_fairCoin

private theorem fairCase :
    IsCase (T := 2) (fun _ => fairCoin) fairNoise (fun _ z => z) fun _ => true :=
  bitsCase isProbVec_fairCoin (fun _ => by norm_num) fun _ => ⟨1 / 2, by norm_num⟩

private theorem fairRun : rollout (fun _ (z : Bool) => z) [] 2 (fun _ => true) =
    fun _ => true := by
  funext r
  rw [rollout_apply]

/-- `1` if both tokens are `true`, and `0` otherwise. -/
private noncomputable def bothTrue (l : List Bool) : ℝ := if l = [true, true] then 1 else 0

/-- On the run `true, true` of two fair bits the chance of two `true` bits changes by `1/4` at
the first step and by `1/2` at the last step. -/
private theorem fairChanges :
    advantageCredit 2 (fun _ => fairCoin) fairNoise (fun _ z => z) bothTrue (fun _ => true) 0 =
      1 / 4 ∧
    advantageCredit 2 (fun _ => fairCoin) fairNoise (fun _ z => z) bothTrue (fun _ => true) 1 =
      1 / 2 := by
  simp only [advantageCredit, fairRun, credit_eq_value_sub]
  constructor <;> norm_num [before, value_one_step, value_at_end, bothTrue]

/-! ### Without total, linear or null -/

/-- No credit at all: every property but the first holds. -/
private theorem without_total : ∃ Φ : CreditRule 2,
    ¬ Φ.Total ∧ Φ.Linear ∧ Φ.Null ∧ Φ.PairingFree ∧ Φ.Copies := by
  refine ⟨fun _ _ _ _ _ _ => 0, fun total => ?_, ?_, ?_, ?_, ?_⟩
  · have sum := (isFairSplit_advantageCredit 2).total fairCase bothTrue
    have zero := total fairCase bothTrue
    rw [← sum, Fin.sum_univ_two, Fin.sum_univ_two, fairChanges.1, fairChanges.2] at zero
    norm_num at zero
  · intro V _ _ K U _ μ f u _ c g g' t
    simp
  · intro V _ _ K U _ μ f u _ g t _
    rfl
  · intro V _ _ K U U' _ _ μ μ' f f' u u' _ _ _ g t
    rfl
  · intro V W _ _ _ _ π K P U _ μ f f' u _ _ _ _ g t
    rfl

/-- The product of the two changes is moved: every property but linearity holds. -/
private theorem without_linear : ∃ Φ : CreditRule 2,
    Φ.Total ∧ ¬ Φ.Linear ∧ Φ.Null ∧ Φ.PairingFree ∧ Φ.Copies := by
  let e : CreditRule 2 := ofChanges fun x y => x * y
  have total : CreditRule.Total (moved e) := moved_total fun _ _ _ _ _ => rfl
  have null : CreditRule.Null (moved e) := by
    refine moved_null ?_
    intro V _ _ K U _ μ f u case g t ignores
    have zero : advantageCredit 2 K μ f g u t = 0 :=
      (isFairSplit_advantageCredit 2).null case g t ignores
    change advantageCredit 2 K μ f g u 0 * advantageCredit 2 K μ f g u 1 = 0
    obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
    · rw [zero, zero_mul]
    · rw [zero, mul_zero]
  have pairingFree : CreditRule.PairingFree (moved e) := moved_pairingFree (ofChanges_pairingFree _)
  have copies : CreditRule.Copies (moved e) := moved_copies (ofChanges_copies _)
  refine ⟨moved e, total, fun linear => ?_, null, pairingFree, copies⟩
  refine not_isFairSplit_moved (g := bothTrue) fairCase ?_
    ⟨total, linear, null, pairingFree, copies⟩
  simp only [e, ofChanges, fairChanges]
  norm_num

/-- The last step gets the whole surprise: every property but the null property holds. -/
private theorem without_null : ∃ Φ : CreditRule 2,
    Φ.Total ∧ Φ.Linear ∧ ¬ Φ.Null ∧ Φ.PairingFree ∧ Φ.Copies := by
  let e : CreditRule 2 := ofChanges fun x _ => -x
  have total : CreditRule.Total (moved e) := moved_total fun _ _ _ _ _ => rfl
  have linear : CreditRule.Linear (moved e) := by
    refine moved_linear ?_
    intro V _ _ K U _ μ f u case c g g' t
    have first := (isFairSplit_advantageCredit 2).linear case c g g' 0
    simp only [e, ofChanges] at first ⊢
    rw [first]
    ring
  have pairingFree : CreditRule.PairingFree (moved e) := moved_pairingFree (ofChanges_pairingFree _)
  have copies : CreditRule.Copies (moved e) := moved_copies (ofChanges_copies _)
  refine ⟨moved e, total, linear, fun null => ?_, pairingFree, copies⟩
  refine not_isFairSplit_moved (g := bothTrue) fairCase ?_
    ⟨total, linear, null, pairingFree, copies⟩
  simp only [e, ofChanges, fairChanges]
  norm_num

/-! ### Without pairing-free -/

section Steps

variable {V U : Type} {f : List V → U → V} {g : List V → ℝ}

private theorem run_two (u : Fin 2 → U) :
    List.ofFn (rollout f [] 2 u) = [f [] (u 0), f [f [] (u 0)] (u 1)] := rfl

/-- An outcome that does not depend on the noise of the first step. -/
private theorem ignores_first
    (ignores : ∀ (w : Fin 2 → U) (z : U),
      g (List.ofFn (rollout f [] 2 (Function.update w 0 z))) = g (List.ofFn (rollout f [] 2 w)))
    (z z' w : U) : g [f [] z, f [f [] z] w] = g [f [] z', f [f [] z'] w] := by
  have key := ignores ![z', w] z
  rw [run_two, run_two] at key
  simpa using key

/-- An outcome that does not depend on the noise of the last step. -/
private theorem ignores_last
    (ignores : ∀ (w : Fin 2 → U) (z : U),
      g (List.ofFn (rollout f [] 2 (Function.update w 1 z))) = g (List.ofFn (rollout f [] 2 w)))
    (z w w' : U) : g [f [] z, f [f [] z] w] = g [f [] z, f [f [] z] w'] := by
  have key := ignores ![z, w'] w
  rw [run_two, run_two] at key
  simpa using key

end Steps

private theorem value_two {V : Type} [Fintype V] (K : TokenKernel V) (g : List V → ℝ) :
    value K g 2 [] = ∑ a, K [] a * ∑ b, K [a] b * g [a, b] := by
  simp [value_one_step, value_at_end]

/-- The mean of a function that has the value `c` on all possible tokens is `c`. -/
private theorem mean_eq_of_possible {V : Type} [Fintype V] {p : V → ℝ} (hp : IsProbVec p)
    {F : V → ℝ} {c : ℝ} (same : ∀ a, 0 < p a → F a = c) : ∑ a, p a * F a = c := by
  calc ∑ a, p a * F a = ∑ a, p a * c := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rcases (hp.nonneg a).eq_or_lt with zero | pos
        · simp [← zero]
        · rw [same a pos]
    _ = c := by rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]

/-- The mean outcome when the noise of the first step is drawn again and the noise of the last
step is kept. -/
private noncomputable def redrawn {V U : Type} [Fintype V] (K : TokenKernel V)
    (f : List V → U → V) (g : List V → ℝ) (u : Fin 2 → U) : ℝ :=
  ∑ a, K [] a * g [a, f [a] (u 1)]

/-- The changes of the expected outcome when the noise of the last step is shown first. -/
private noncomputable def reversed : CreditRule 2 := fun K _ f g u t =>
  if t = 0 then g (List.ofFn (rollout f [] 2 u)) - redrawn K f g u
  else redrawn K f g u - value K g 2 []

/-- The noise of the last step is shown first: every property but pairing-free holds. -/
private theorem without_pairingFree : ∃ Φ : CreditRule 2,
    Φ.Total ∧ Φ.Linear ∧ Φ.Null ∧ ¬ Φ.PairingFree ∧ Φ.Copies := by
  have total : CreditRule.Total reversed := by
    intro V _ _ K U _ μ f u _ g
    rw [Fin.sum_univ_two]
    simp [reversed]
  have linear : CreditRule.Linear reversed := by
    intro V _ _ K U _ μ f u _ c g g' t
    have mean : redrawn K f (fun h => c * g h + g' h) u =
        c * redrawn K f g u + redrawn K f g' u := by
      simp only [redrawn, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
    simp only [reversed, mean, value_const_mul_add]
    split_ifs <;> ring
  have null : CreditRule.Null reversed := by
    intro V _ _ K U _ μ f u case g t ignores
    obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
    · have mean : redrawn K f g u = g (List.ofFn (rollout f [] 2 u)) := by
        refine mean_eq_of_possible (case.rows []) fun a ha => ?_
        obtain ⟨z, rfl⟩ := exists_draw case.sampler (by simp) ha
        exact ignores_first ignores z (u 0) (u 1)
      simp [reversed, mean]
    · have mean : redrawn K f g u = value K g 2 [] := by
        rw [value_two, redrawn]
        refine Finset.sum_congr rfl fun a _ => ?_
        rcases ((case.rows []).nonneg a).eq_or_lt with zero | ha
        · simp [← zero]
        · obtain ⟨z, rfl⟩ := exists_draw case.sampler (by simp) ha
          rw [mean_eq_of_possible (case.rows _) fun b hb => ?_]
          obtain ⟨w, rfl⟩ := exists_draw case.sampler (by simp) hb
          exact ignores_last ignores z w (u 1)
      simp [reversed, mean]
  have copies : CreditRule.Copies reversed := by
    intro V W _ _ _ _ π K P U _ μ f f' u split lift _ _ g t
    have mean : redrawn (fun h => P (h.map π)) f' (fun h => g (h.map π)) u = redrawn K f g u := by
      rw [redrawn, redrawn, ← sum_copies π (split [] (by simp))]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [lift [a] (by simp)]
    have run : List.map π (List.ofFn (rollout f' [] 2 u)) = List.ofFn (rollout f [] 2 u) := by
      rw [rollout_copies π lift u, List.map_ofFn]
      rfl
    simp only [reversed, mean, run, value_copies π split g 2 [] (by simp), List.map_nil]
  refine ⟨reversed, total, linear, null, fun pairingFree => ?_, copies⟩
  have same := (uniqueFairSplit 2).2 reversed ⟨total, linear, null, pairingFree, copies⟩
    fairCase bothTrue 0
  have first : reversed (fun _ => fairCoin) fairNoise (fun _ z => z) bothTrue (fun _ => true) 0 =
      1 / 2 := by
    norm_num [reversed, redrawn, fairRun, bothTrue]
  rw [first] at same
  have change := fairChanges.1
  rw [advantageCredit, ← same] at change
  norm_num at change

/-! ### Without copies -/

/-- Two bits. The first one is fair. The last one is fair after `false`, and it is `true` with
probability `2/3` after `true`. -/
private noncomputable def tilted (h : List Bool) (b : Bool) : ℝ :=
  if h = [true] then (if b then 2 / 3 else 1 / 3) else 1 / 2

private theorem isRowStochastic_tilted : IsRowStochastic tilted := by
  refine fun h => ⟨fun b => ?_, ?_⟩
  · rw [tilted]
    split_ifs <;> norm_num
  · by_cases hh : h = [true] <;> norm_num [tilted, hh]

/-- The kernel `K` is `tilted` when `b false` and `b true` stand for the two bits. -/
private def Names {V : Type} (K : TokenKernel V) (b : Bool ≃ V) : Prop :=
  ∀ h : List Bool, h.length < 2 → ∀ x, K (h.map b) (b x) = tilted h x

open Classical in
/-- If the kernel is `tilted` under some names of the two tokens, the outcome of `false, true`
minus the outcome of `false, false`. For all other kernels `0`. -/
private noncomputable def lastBit : CreditRule 2 := fun K _ _ g _ _ =>
  if named : ∃ b, Names K b then
    g [named.choose false, named.choose true] - g [named.choose false, named.choose false]
  else 0

/-- If the outcome does not depend on the noise of one step, then after `false` the last bit does
not change it. For the first step this uses that the laws of the last bit after `false` and after
`true` are different. -/
private theorem lastBit_null : CreditRule.Null lastBit := by
  intro V _ _ K U _ μ f u case g t ignores
  have _ := case.prob
  by_cases named : ∃ b, Names K b
  swap
  · simp [lastBit, named]
  have names := named.choose_spec
  simp only [lastBit, named, dite_true]
  generalize named.choose = b at names ⊢
  have start (x : Bool) : K [] (b x) = 1 / 2 := by simpa [tilted] using names [] (by simp) x
  have after_false (x : Bool) : K [b false] (b x) = 1 / 2 := by
    simpa [tilted] using names [false] (by simp) x
  have after_true (x : Bool) : K [b true] (b x) = if x then 2 / 3 else 1 / 3 := by
    simpa [tilted] using names [true] (by simp) x
  obtain ⟨z, hz⟩ := exists_draw case.sampler (h := []) (a := b false) (by simp)
    (by rw [start]; norm_num)
  rw [sub_eq_zero]
  obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
  · obtain ⟨z', hz'⟩ := exists_draw case.sampler (h := []) (a := b true) (by simp)
      (by rw [start]; norm_num)
    have same (w : U) : g [b false, f [b false] w] = g [b true, f [b true] w] := by
      simpa [hz, hz'] using ignores_first ignores z z' w
    have two (v : V) (hv : v ≠ b false) : v = b true := by
      obtain ⟨x, rfl⟩ := b.surjective v
      cases x <;> simp_all
    have law₀ : μ.real {w | f [b false] w = b true} = 1 / 2 := by
      rw [case.sampler.law _ (by simp), after_false]
    have law₁ : μ.real {w | f [b true] w = b true} = 2 / 3 := by
      rw [case.sampler.law _ (by simp), after_true]
      rfl
    have law₂ : μ.real {w | f [b true] w = b false} = 1 / 3 := by
      rw [case.sampler.law _ (by simp), after_true]
      rfl
    -- Some noise gives `true` after both tokens.
    obtain ⟨w, hw, hw'⟩ : ∃ w, f [b false] w = b true ∧ f [b true] w ≠ b false := by
      by_contra! none
      have := measureReal_mono (μ := μ) (s₁ := {w | f [b false] w = b true})
        (s₂ := {w | f [b true] w = b false}) fun w hw => none w hw
      rw [law₀, law₂] at this
      norm_num at this
    -- Some noise gives `false` after `false` and `true` after `true`.
    obtain ⟨v, hv, hv'⟩ : ∃ v, f [b true] v = b true ∧ f [b false] v ≠ b true := by
      by_contra! none
      have := measureReal_mono (μ := μ) (s₁ := {w | f [b true] w = b true})
        (s₂ := {w | f [b false] w = b true}) fun w hw => none w hw
      rw [law₁, law₀] at this
      norm_num at this
    have hv'' : f [b false] v = b false := by
      by_contra ne
      exact hv' (two _ ne)
    have both := same w
    have split := same v
    rw [hw, two _ hw'] at both
    rw [hv, hv''] at split
    rw [both, split]
  · obtain ⟨w, hw⟩ := exists_draw case.sampler (h := [b false]) (a := b true) (by simp)
      (by rw [after_false]; norm_num)
    obtain ⟨w', hw'⟩ := exists_draw case.sampler (h := [b false]) (a := b false) (by simp)
      (by rw [after_false]; norm_num)
    simpa [hz, hw, hw'] using ignores_last ignores z w w'

/-- The effect of the last bit is moved for one kernel: every property but copies holds. -/
private theorem without_copies : ∃ Φ : CreditRule 2,
    Φ.Total ∧ Φ.Linear ∧ Φ.Null ∧ Φ.PairingFree ∧ ¬ Φ.Copies := by
  have total : CreditRule.Total (moved lastBit) := moved_total fun _ _ _ _ _ => rfl
  have linear : CreditRule.Linear (moved lastBit) := by
    refine moved_linear ?_
    intro V _ _ K U _ μ f u case c g g' t
    by_cases named : ∃ b, Names K b
    · simp only [lastBit, named, dite_true]
      ring
    · simp [lastBit, named]
  have null : CreditRule.Null (moved lastBit) := moved_null lastBit_null
  have pairingFree : CreditRule.PairingFree (moved lastBit) := by
    refine moved_pairingFree ?_
    intro V _ _ K U U' _ _ μ μ' f f' u u' _ _ _ g t
    rfl
  refine ⟨moved lastBit, total, linear, null, pairingFree, fun copies => ?_⟩
  have rational (h : List Bool) (a : Bool) : ∃ q : ℚ, tilted h a = q := by
    rw [tilted]
    split_ifs
    · exact ⟨2 / 3, by norm_num⟩
    · exact ⟨1 / 3, by norm_num⟩
    · exact ⟨1 / 2, by norm_num⟩
  obtain ⟨U, _, μ, f, u, case, -⟩ := exists_isCase (T := 2) isRowStochastic_tilted
    (fun h _ => rational h) (s := fun _ => true) fun r => by
      rw [tilted]
      split_ifs <;> norm_num
  -- The outcome is `1` when the two bits differ, and `0` otherwise.
  refine not_isFairSplit_moved (g := fun l => if l[0]? = l[1]? then 0 else 1) case ?_
    ⟨total, linear, null, pairingFree, copies⟩
  have named : ∃ b, Names tilted b := ⟨Equiv.refl _, fun h _ x => by simp⟩
  simp [lastBit, named]

/-- **No property can be dropped.** For runs of two steps, each of the five properties of a fair
split fails for some credit rule that has the other four. -/
theorem fairSplitNeedsEveryProperty : FairSplitNeedsEveryProperty :=
  ⟨without_total, without_linear, without_null, without_pairingFree, without_copies⟩

/-! ### The weaker properties -/

private theorem moved_constants {e : CreditRule 2} (h : e.Constants) :
    CreditRule.Constants (moved e) := by
  intro V _ _ K U _ μ f u case c t
  have one := (isFairSplit_iff.mp (isFairSplit_advantageCredit 2)).2.1 case c t
  have two := h case c t
  simp only [moved] at one two ⊢
  rw [one, two]
  ring

private theorem moved_additions {e : CreditRule 2} (h : e.Additions) :
    CreditRule.Additions (moved e) := by
  intro V _ _ K U U' _ _ μ μ' f f' u case prob sampler g d t ignores
  have one := (isFairSplit_iff.mp (isFairSplit_advantageCredit 2)).2.2.1 case prob sampler g d t
    ignores
  have two := h case prob sampler g d t ignores
  simp only [moved] at one two ⊢
  rw [one, two]

/-- The amount `1` is moved: every weaker property but the one on constants holds. -/
private theorem without_constants : ∃ Φ : CreditRule 2,
    Φ.Total ∧ ¬ Φ.Constants ∧ Φ.Additions ∧ Φ.UnreadNoise ∧ Φ.Copies := by
  let e : CreditRule 2 := fun _ _ _ _ _ _ => 1
  have total : CreditRule.Total (moved e) := moved_total fun _ _ _ _ _ => rfl
  have additions : CreditRule.Additions (moved e) := by
    refine moved_additions ?_
    intro V _ _ K U U' _ _ μ μ' f f' u _ _ _ g d t _
    rfl
  have pairingFree : CreditRule.PairingFree (moved e) := by
    refine moved_pairingFree ?_
    intro V _ _ K U U' _ _ μ μ' f f' u u' _ _ _ g t
    rfl
  have copies : CreditRule.Copies (moved e) := by
    refine moved_copies ?_
    intro V W _ _ _ _ π K P U _ μ f f' u _ _ _ _ g t
    rfl
  have unread : CreditRule.UnreadNoise (moved e) := CreditRule.PairingFree.unreadNoise pairingFree
  refine ⟨moved e, total, fun constants => ?_, additions, unread, copies⟩
  exact not_isFairSplit_moved (g := bothTrue) fairCase one_ne_zero
    (isFairSplit_iff.mpr ⟨total, constants, additions, unread, copies⟩)

/-- The noise has two values, `x false` with probability `1/3` and `x true` with probability
`2/3`. -/
private def TwoValues {U : Type} [MeasurableSpace U] (μ : Measure U) (x : Bool ≃ U) : Prop :=
  ∀ b, MeasurableSet {x b} ∧ μ.real {x b} = if b then 2 / 3 else 1 / 3

/-- How much the effect of the last noise on the outcome changes with the first noise. Both noises
have the values `x true` and `x false`. -/
private noncomputable def interaction {V U : Type} (f : List V → U → V) (g : List V → ℝ)
    (x : Bool ≃ U) : ℝ :=
  (g (List.ofFn (rollout f [] 2 ![x true, x true])) -
      g (List.ofFn (rollout f [] 2 ![x true, x false]))) -
    (g (List.ofFn (rollout f [] 2 ![x false, x true])) -
      g (List.ofFn (rollout f [] 2 ![x false, x false])))

/-- Let two random numbers have the same law. One is `a` with probability `1/3` and `b` with
probability `2/3`, and the other one is `c` with probability `1/3` and `d` with probability
`2/3`. Then `b - a = d - c`. -/
private theorem difference_eq_of_law {a b c d : ℝ}
    (law : ∀ φ : ℝ → ℝ, 1 / 3 * φ a + 2 / 3 * φ b = 1 / 3 * φ c + 2 / 3 * φ d) :
    b - a = d - c := by
  have mean := law fun y => y
  have third := law fun y => (y - (a + 2 * b) / 3) ^ 3
  have hc : c = a + 2 * b - 2 * d := by linarith
  have cube : (b - a) ^ 3 = (d - c) ^ 3 := by
    subst hc
    ring_nf at third ⊢
    linarith
  exact (Odd.strictMono_pow (by decide : Odd 3)).injective cube

/-- If the outcome does not depend on the noise of one step under some sampler, then it has no
interaction under any sampler for the same kernel whose noise has two values. -/
private theorem interaction_eq_zero {V U U' : Type} [Fintype V] [MeasurableSpace U]
    [MeasurableSpace U'] {K : TokenKernel V} {μ : Measure U} {μ' : Measure U'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] {f : List V → U → V} {f' : List V → U' → V}
    (sampler : IsSampler K 2 μ f) (sampler' : IsSampler K 2 μ' f') {x : Bool ≃ U}
    (two : TwoValues μ x) {d : List V → ℝ} {t : Fin 2}
    (ignores : ∀ (w : Fin 2 → U') (z : U'),
      d (List.ofFn (rollout f' [] 2 (Function.update w t z))) =
        d (List.ofFn (rollout f' [] 2 w))) : interaction f d x = 0 := by
  have drawn (h : List V) (hh : h.length < 2) (b : Bool) : ∃ z, f' h z = f h (x b) := by
    refine exists_draw sampler' hh ?_
    rw [← sampler.law h hh]
    refine lt_of_lt_of_le ?_ (measureReal_mono (s₁ := {x b}) fun z hz => congrArg (f h) hz)
    rw [(two b).2]
    split_ifs <;> norm_num
  simp only [interaction, run_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  obtain ⟨z, hz⟩ := drawn [] (by simp) true
  obtain ⟨z', hz'⟩ := drawn [] (by simp) false
  obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
  · -- The outcome has the same law after both first tokens.
    have mean (H : U → ℝ) : ∫ w, H w ∂μ = 1 / 3 * H (x false) + 2 / 3 * H (x true) := by
      let _ : Fintype U := Fintype.ofEquiv Bool x
      have _ : MeasurableSingletonClass U := ⟨fun w => by
        obtain ⟨b, rfl⟩ := x.surjective w
        exact (two b).1⟩
      rw [integral_fintype Integrable.of_finite, ← x.sum_comp, Fintype.sum_bool, (two _).2,
        (two _).2, add_comm]
      simp
    have draw (a : V) (F : V → ℝ) : ∫ w, F (f [a] w) ∂μ = ∫ w, F (f' [a] w) ∂μ' := by
      rw [integral_comp_eq_sum_fibres (sampler.fibres _) F,
        integral_comp_eq_sum_fibres (sampler'.fibres _) F]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [sampler.law _ (by simp), sampler'.law _ (by simp)]
    have same (w : U') : d [f [] (x true), f' [f [] (x true)] w] =
        d [f [] (x false), f' [f [] (x false)] w] := by
      simpa [hz, hz'] using ignores_first ignores z z' w
    rw [sub_eq_zero]
    refine difference_eq_of_law fun φ => ?_
    rw [← mean fun w => φ (d [f [] (x true), f [f [] (x true)] w]),
      ← mean fun w => φ (d [f [] (x false), f [f [] (x false)] w]),
      draw _ fun b => φ (d [f [] (x true), b]), draw _ fun b => φ (d [f [] (x false), b])]
    simp only [same]
  · have same (b : Bool) : d [f [] (x b), f [f [] (x b)] (x true)] =
        d [f [] (x b), f [f [] (x b)] (x false)] := by
      obtain ⟨v, hv⟩ := drawn [] (by simp) b
      obtain ⟨w, hw⟩ := drawn [f [] (x b)] (by simp) true
      obtain ⟨w', hw'⟩ := drawn [f [] (x b)] (by simp) false
      simpa [hv, hw, hw'] using ignores_last ignores v w w'
    rw [same, same]
    ring

open Classical in
/-- The interaction if the noise has two values with the probabilities `1/3` and `2/3`. For all
other noise `0`. -/
private noncomputable def twoValued : CreditRule 2 := fun _ μ f g _ _ =>
  if two : ∃ x, TwoValues μ x then interaction f g two.choose else 0

/-- The interaction is moved for one law of the noise: every weaker property but unread noise
holds. -/
private theorem without_unreadNoise : ∃ Φ : CreditRule 2,
    Φ.Total ∧ Φ.Constants ∧ Φ.Additions ∧ ¬ Φ.UnreadNoise ∧ Φ.Copies := by
  have total : CreditRule.Total (moved twoValued) := moved_total fun _ _ _ _ _ => rfl
  have constants : CreditRule.Constants (moved twoValued) := by
    refine moved_constants ?_
    intro V _ _ K U _ μ f u _ c t
    simp [twoValued, interaction]
  have additions : CreditRule.Additions (moved twoValued) := by
    refine moved_additions ?_
    intro V _ _ K U U' _ _ μ μ' f f' u case prob sampler g d t ignores
    have _ := case.prob
    by_cases two : ∃ x, TwoValues μ x
    · have zero := interaction_eq_zero case.sampler sampler two.choose_spec ignores
      have sum : interaction f (fun h => g h + d h) two.choose =
          interaction f g two.choose + interaction f d two.choose := by
        simp only [interaction]
        ring
      simp only [twoValued, two, dite_true]
      rw [sum, zero, add_zero]
    · simp [twoValued, two]
  have copies : CreditRule.Copies (moved twoValued) := by
    refine moved_copies ?_
    intro V W _ _ _ _ π K P U _ μ f f' u _ lift _ _ g t
    have run (w : Fin 2 → U) :
        List.map π (List.ofFn (rollout f' [] 2 w)) = List.ofFn (rollout f [] 2 w) := by
      rw [rollout_copies π lift w, List.map_ofFn]
      rfl
    simp only [twoValued, interaction, run]
  refine ⟨moved twoValued, total, constants, additions, fun unread => ?_, copies⟩
  have row : IsProbVec fun b : Bool => if b then (2 / 3 : ℝ) else 1 / 3 :=
    ⟨fun b => by dsimp only; split_ifs <;> norm_num, by norm_num⟩
  have case := bitsCase row (fun b => by split_ifs <;> norm_num) fun b => by
    split_ifs
    · exact ⟨2 / 3, by norm_num⟩
    · exact ⟨1 / 3, by norm_num⟩
  -- The outcome is `1` when the two bits agree, and `0` otherwise.
  refine not_isFairSplit_moved (g := fun l => if l[0]? = l[1]? then 1 else 0) case ?_
    (isFairSplit_iff.mpr ⟨total, constants, additions, unread, copies⟩)
  have two : ∃ x, TwoValues (toMeasure _ row) x :=
    ⟨Equiv.refl _, fun b => ⟨MeasurableSet.of_discrete, by simp⟩⟩
  simp only [twoValued, two, dite_true, interaction, run_two]
  norm_num

/-- **No weaker property can be dropped.** For runs of two steps, each of the five weaker
properties in `isFairSplit_iff` fails for some credit rule that has the other four. -/
theorem weaker_properties_independent :
    (∃ Φ : CreditRule 2,
      ¬ Φ.Total ∧ Φ.Constants ∧ Φ.Additions ∧ Φ.UnreadNoise ∧ Φ.Copies) ∧
    (∃ Φ : CreditRule 2,
      Φ.Total ∧ ¬ Φ.Constants ∧ Φ.Additions ∧ Φ.UnreadNoise ∧ Φ.Copies) ∧
    (∃ Φ : CreditRule 2,
      Φ.Total ∧ Φ.Constants ∧ ¬ Φ.Additions ∧ Φ.UnreadNoise ∧ Φ.Copies) ∧
    (∃ Φ : CreditRule 2,
      Φ.Total ∧ Φ.Constants ∧ Φ.Additions ∧ ¬ Φ.UnreadNoise ∧ Φ.Copies) ∧
    ∃ Φ : CreditRule 2,
      Φ.Total ∧ Φ.Constants ∧ Φ.Additions ∧ Φ.UnreadNoise ∧ ¬ Φ.Copies := by
  refine ⟨?_, without_constants, ?_, without_unreadNoise, ?_⟩
  · obtain ⟨Φ, total, linear, null, pairingFree, copies⟩ := without_total
    exact ⟨Φ, total, null.constants, linear.additions null pairingFree, pairingFree.unreadNoise,
      copies⟩
  · obtain ⟨Φ, total, linear, null, pairingFree, copies⟩ := without_linear
    refine ⟨Φ, total, null.constants, fun additions => linear ?_, pairingFree.unreadNoise, copies⟩
    exact (isFairSplit_iff.mpr
      ⟨total, null.constants, additions, pairingFree.unreadNoise, copies⟩).linear
  · obtain ⟨Φ, total, linear, null, pairingFree, copies⟩ := without_copies
    exact ⟨Φ, total, null.constants, linear.additions null pairingFree, pairingFree.unreadNoise,
      copies⟩

end WhichStep.Replay.Examples
