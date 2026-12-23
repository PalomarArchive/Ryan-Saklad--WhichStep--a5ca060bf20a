module

public import WhichStep.Replay.LooksCollecting
public import WhichStep.Replay.LooksCopies

/-! # A method that is right for all samplers

The method buys the looks of a fixed list, the plan. Then it draws at a later step at which fewer
than `N` noises have fitted so far, until there is no such step. It names the mean outcome of one
replay on each of the `N` copies. `LooksEnough` has its price.

* `integral_fitCount_read`, `integral_sq_sub_fitCount_le`: the mean number of fitting noises of one
  look, and how much it varies.
* `collectCopies`: the method, and `collectCopies_cases`: its three phases.
* `one_sub_le_collectCopies`: how often the method is right.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory ProbabilityTheory Set
open Basic.Sampling (MeasurableFibres)
open Basic.Sequence (TokenKernel before)
open Basic.Testing
open scoped ENNReal

universe u v w

/-! ### The number of fitting noises of one look -/

/-- The largest number of trials that a look can make. -/
def Look.size {T : ℕ} : Look T → ℕ
  | .done => 0
  | .trial _ next => 1 + max (next true).size (next false).size

section OneLook

variable {V : Type u} {U : Type v} {T : ℕ} [DecidableEq V] {f : List V → U → V} {s : Fin T → V}

theorem length_read_le (w : Look T) (ω : Fin T → ℕ → U) : (w.read f s ω).1.length ≤ w.size := by
  induction w generalizing ω with
  | done => simp [Look.read, Look.size]
  | trial r next ih =>
    have h := ih (decide (f (before [] s r) (ω r 0) = s r)) (useUp r ω)
    have h' : (next (decide (f (before [] s r) (ω r 0) = s r))).size ≤
        max (next true).size (next false).size := by
      cases decide (f (before [] s r) (ω r 0) = s r)
      · exact le_max_right _ _
      · exact le_max_left _ _
    simp only [Look.read, List.length_cons, Look.size]
    omega

theorem fitCount_read_le (w : Look T) (r : Fin T) (ω : Fin T → ℕ → U) :
    fitCount s r (w.read f s ω).1 ≤ w.size :=
  List.countP_le_length.trans (length_read_le w ω)

variable [Fintype V]

/-- A look can show only finitely many lists of tables. So every number that depends on this list is
bounded. -/
theorem exists_bound_read (w : Look T) (φ : List (Table V T) → ℝ) :
    ∃ C, ∀ ω : Fin T → ℕ → U, |φ (w.read f s ω).1| ≤ C := by
  induction w generalizing φ with
  | done => exact ⟨|φ []|, fun ω => le_rfl⟩
  | trial r next ih =>
    choose C hC using fun τ : Table V T => ih (fits s τ) fun l => φ (τ :: l)
    refine ⟨∑ τ, |C τ|, fun ω => ?_⟩
    calc _ ≤ C (tableOf f r (ω r 0)) := hC (tableOf f r (ω r 0)) (useUp r ω)
      _ ≤ |C (tableOf f r (ω r 0))| := le_abs_self _
      _ ≤ _ := Finset.single_le_sum (f := fun τ => |C τ|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ _)

variable [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]

theorem integrable_read (fib : ∀ h, MeasurableFibres (f h)) (w : Look T)
    (φ : List (Table V T) → ℝ) : Integrable (fun ω => φ (w.read f s ω).1) (supply μ T) := by
  let _ : MeasurableSpace (Table V T) := ⊤
  let _ : MeasurableSpace (List (Table V T)) := ⊤
  obtain ⟨C, hC⟩ := exists_bound_read (f := f) (s := s) w φ
  exact Integrable.of_bound ((Measurable.of_discrete (f := φ)).comp
    (measurable_read fib w).fst).aestronglyMeasurable C (Filter.Eventually.of_forall hC)

omit [DecidableEq V] in
/-- The plain supply is as good as new after every trial, and nothing is known about it. -/
theorem isRenewing_plain (fib : ∀ h, MeasurableFibres (f h)) :
    letI : MeasurableSpace (Table V T) := ⊤
    IsRenewing (fun _ : Unit => supply μ T) (tryNext f) fun _ _ _ => () := by
  let _ : MeasurableSpace (Table V T) := ⊤
  have renew := isRenewing_tryNext (T := T) fib (mix := fun (_ : Unit) (z : U) => z)
    (fun _ => measurable_id) μ
  refine ⟨renew.measurable, fun _ r F hF => ?_⟩
  have h := renew.law (fun _ _ => ()) r F hF
  simp only [mixedSupply_unit] at h
  exact h

variable {K : TokenKernel V}

/-- The mean number of fitting noises of step `r` in a look. -/
theorem integral_fitCount_read (sampler : IsSampler K T μ f) (w : Look T) (r : Fin T) :
    ∫ ω, (fitCount s r (w.read f s ω).1 : ℝ) ∂supply μ T =
      taken K s r * w.brings (fun r => taken K s r) r := by
  have hα := taken_mem_Icc (s := s) sampler
  have h := lintegral_fitCount_read (S := Unit) (P := fun _ => supply μ T) (step := fun _ _ => ())
    (isRenewing_plain sampler.fibres) sampler.fibres hα (fun _ r => supply_fits sampler r) w r ()
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => Nat.cast_nonneg _)
    (integrable_read sampler.fibres w fun l => (fitCount s r l : ℝ)).aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast]
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hα r).1,
    ENNReal.toReal_ofReal (w.brings_nonneg hα r)]

/-- The number of fitting noises in one look varies by at most the size of the look. -/
theorem integral_sq_sub_fitCount_le (sampler : IsSampler K T μ f) (w : Look T) (r : Fin T)
    (y : ℝ) :
    ∫ ω, (y - fitCount s r (w.read f s ω).1) ^ 2 ∂supply μ T ≤
      (y - taken K s r * w.brings (fun r => taken K s r) r) ^ 2 + (w.size : ℝ) ^ 2 := by
  have mean := integral_fitCount_read (s := s) sampler w r
  set m := taken K s r * w.brings (fun r => taken K s r) r with hm
  have int (φ : List (Table V T) → ℝ) := integrable_read (s := s) (μ := μ) sampler.fibres w φ
  have low (ω : Fin T → ℕ → U) : (0 : ℝ) ≤ fitCount s r (w.read f s ω).1 := Nat.cast_nonneg _
  have high (ω : Fin T → ℕ → U) : (fitCount s r (w.read f s ω).1 : ℝ) ≤ w.size :=
    Nat.cast_le.mpr (fitCount_read_le w r ω)
  have m0 : 0 ≤ m := by
    rw [← mean]
    exact integral_nonneg low
  have m1 : m ≤ w.size := by
    rw [← mean]
    calc _ ≤ ∫ _, (w.size : ℝ) ∂supply μ T :=
          integral_mono (int fun l => (fitCount s r l : ℝ)) (integrable_const _) high
      _ = _ := by simp
  calc _ ≤ ∫ ω, (((y - m) ^ 2 + 2 * (y - m) * m + (w.size : ℝ) ^ 2) +
          -(2 * (y - m)) * (fitCount s r (w.read f s ω).1 : ℝ)) ∂supply μ T := by
        refine integral_mono (int fun l => (y - fitCount s r l) ^ 2)
          (int fun l => ((y - m) ^ 2 + 2 * (y - m) * m + (w.size : ℝ) ^ 2) +
            -(2 * (y - m)) * (fitCount s r l : ℝ)) fun ω => ?_
        have near : (m - fitCount s r (w.read f s ω).1) ^ 2 ≤ (w.size : ℝ) ^ 2 :=
          sq_le_sq' (by linarith [high ω]) (by linarith [low ω])
        simp only []
        linarith
    _ = (y - m) ^ 2 + 2 * (y - m) * m + (w.size : ℝ) ^ 2 + -(2 * (y - m)) * m := by
        rw [integral_add (integrable_const _) ((int fun l => (fitCount s r l : ℝ)).const_mul _),
          integral_const, integral_const_mul, mean]
        simp
    _ = _ := by ring

end OneLook

/-! ### The method -/

section Method

variable {V : Type u} {T : ℕ} {ι : Type w}

/-- All tables that a method has seen, in the order in which the noises were shown. -/
def shown (past : List ((ι ⊕ Fin T) × List (Table V T))) : List (Table V T) :=
  past.reverse.flatMap Prod.snd

theorem shown_cons (p : (ι ⊕ Fin T) × List (Table V T))
    (past : List ((ι ⊕ Fin T) × List (Table V T))) : shown (p :: past) = shown past ++ p.2 := by
  simp [shown]

/-- The steps after step `t`. -/
abbrev Later (t : Fin T) : Type := {r : Fin T // t < r}

variable [DecidableEq V] {t : Fin T}

theorem fitCount_append (s : Fin T → V) (r : Fin T) (L L' : List (Table V T)) :
    fitCount s r (L ++ L') = fitCount s r L + fitCount s r L' := List.countP_append

/-- A step after `t` at which fewer than `N` noises have fitted, if there is one. -/
noncomputable def stillMissing (s : Fin T → V) (t : Fin T) (N : ℕ) (L : List (Table V T)) :
    Option (Later t) :=
  (Finset.univ : Finset (Later t)).toList.find? fun r => fitCount s r L < N

/-- The method buys the looks of the list `plan`. Then it buys a look of kind `pick r` for a later
step `r` at which fewer than `N` noises have fitted, until there is no such step. It names the mean
outcome of one replay on each of the `N` copies. -/
noncomputable def collectCopies (plan : List ι) (pick : Later t → ι) (g : List V → ℝ)
    (s : Fin T → V) (a : V) (N : ℕ) : LookMethod V T ι := fun past =>
  match plan[past.length]? with
  | some w => .inl (.inl w)
  | none =>
    match stillMissing s t N (shown past) with
    | some r => .inl (.inl (pick r))
    | none => .inr (copyMean g s t a N (shown past) fun _ _ => a)

variable (plan : List ι) (pick : Later t → ι) (g : List V → ℝ) (s : Fin T → V) (a : V) (N : ℕ)

/-- The three phases of the method. -/
theorem collectCopies_cases (past : List ((ι ⊕ Fin T) × List (Table V T))) :
    (∃ w, plan[past.length]? = some w ∧ collectCopies plan pick g s a N past = .inl (.inl w)) ∨
    (plan.length ≤ past.length ∧ ∃ r : Later t, fitCount s r (shown past) < N ∧
      collectCopies plan pick g s a N past = .inl (.inl (pick r))) ∨
    (plan.length ≤ past.length ∧ (∀ r : Later t, N ≤ fitCount s r (shown past)) ∧
      collectCopies plan pick g s a N past =
        .inr (copyMean g s t a N (shown past) fun _ _ => a)) := by
  rcases h : plan[past.length]? with _ | w
  · have long := List.getElem?_eq_none_iff.mp h
    rcases h' : stillMissing s t N (shown past) with _ | r
    · refine .inr (.inr ⟨long, fun r => ?_, by simp [collectCopies, h, h']⟩)
      simpa using List.find?_eq_none.mp h' r (Finset.mem_toList.mpr (Finset.mem_univ r))
    · exact .inr (.inl ⟨long, r, by simpa using List.find?_some h', by simp [collectCopies, h, h']⟩)
  · exact .inl ⟨w, rfl, by simp [collectCopies, h]⟩

end Method

/-! ### The method is right for every sampler -/

section Right

variable {V : Type u} {U : Type v} {T : ℕ} {ι : Type w} [Fintype ι] [Fintype V] [DecidableEq V]
  [MeasurableSpace U] {K : TokenKernel V} {μ : Measure U} [IsProbabilityMeasure μ]
  {f : List V → U → V} {s : Fin T → V} {g : List V → ℝ} {t : Fin T} {a : V} {N : ℕ} {b ε : ℝ}
  {menu : ι → Look T}

omit [Fintype ι] in
/-- One more look does not change the chance of a wrong answer on average. -/
theorem lintegral_missChance_read (sampler : IsSampler K T μ f)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (w : Look T) (L : List (Table V T)) :
    ∫⁻ ω, missChance μ f g s t a N b ε (L ++ (w.read f s ω).1) ∂supply μ T =
      missChance μ f g s t a N b ε L := by
  let _ : MeasurableSpace (Table V T) := ⊤
  let _ : MeasurableSpace (List (Table V T)) := ⊤
  induction w generalizing L with
  | done => simp [Look.read]
  | trial r next ih =>
    have first := lintegral_read_trial (S := Unit) (P := fun _ => supply μ T)
      (step := fun _ _ => ()) (s := s) (isRenewing_plain sampler.fibres) sampler.fibres
      (G := fun p => missChance μ f g s t a N b ε (L ++ p.1))
      ((Measurable.of_discrete (f := fun l => missChance μ f g s t a N b ε (L ++ l))).comp
        measurable_fst) r next ()
    refine first.trans (Eq.trans ?_ (lintegral_missChance_trial sampler pos L r))
    refine lintegral_congr fun ω => ?_
    have h := ih (fits s (tableOf f r (ω r 0))) (L ++ [tableOf f r (ω r 0)])
    simpa only [List.append_assoc, List.singleton_append] using h

/-- **How often the method is right.** -/
theorem one_sub_le_collectCopies (sampler : IsSampler K T μ f)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (hg : ∀ h, g h ∈ Icc (0 : ℝ) 1) (hN : 0 < N)
    (hε : 0 ≤ ε) {plan : List ι} {pick : Later t → ι}
    (stop : ∀ᵐ ω ∂supply μ T, ∃ n x, collectCopies plan pick g s a N
      (seen (carryOut menu f s) (collectCopies plan pick g s a N) [] ω n) = .inr x) :
    1 - ENNReal.ofReal (2 * Real.exp (-2 * N * ε ^ 2)) ≤ supply μ T {ω |
      NamesNear (carryOut menu f s) (collectCopies plan pick g s a N) (blame μ f g s t a) ε ω} := by
  let _ : MeasurableSpace (Table V T) := ⊤
  let _ : MeasurableSpace (List (Table V T)) := ⊤
  have fib := sampler.fibres
  have prob (p : Fin N × Fin T) := isProbabilityMeasure_noiseGiven sampler pos p.2
  refine (tsub_le_tsub_left (missChance_nil_le (g := g) (t := t) (a := a) sampler pos hg hN hε)
    1).trans ?_
  refine one_sub_le_namesNear (P := fun _ : Unit => supply μ T)
    (isRenewing_carryOut (s := s) (isRenewing_plain fib) fib menu)
    (Ψ := fun past => missChance μ f g s t a N (blame μ f g s t a) ε (shown past)) ?_ ?_ (σ := ())
    stop
  · rintro _ past (w | r) _
    · simp only [shown_cons]
      exact (lintegral_missChance_read sampler pos (menu w) (shown past)).le
    · simp [shown_cons, carryOut]
  · intro past x named far
    rcases collectCopies_cases plan pick g s a N past with ⟨w, _, h⟩ | ⟨_, r, _, h⟩ | ⟨_, full, h⟩
    · exact absurd (h.symm.trans named) Sum.inl_ne_inr
    · exact absurd (h.symm.trans named) Sum.inl_ne_inr
    · obtain rfl := Sum.inr_injective (h.symm.trans named)
      have all : {z : Fin N × Fin T → U | ε < |copyMean g s t a N (shown past)
          (fun i => answersOf f a fun r => z (i, r)) - blame μ f g s t a|} = univ := by
        refine eq_univ_of_forall fun z => ?_
        rw [Set.mem_ofPred_eq, copyMean_of_full (fun r hr => full ⟨r, hr⟩) _ fun _ _ => a]
        exact far
      rw [missChance, all, measure_univ]

end Right

end WhichStep.Replay
