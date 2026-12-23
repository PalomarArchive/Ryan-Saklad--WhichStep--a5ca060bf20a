module

public import WhichStep.Replay.RescueIncompatibleKernel

/-! # Two more steps check a pair of claims

A run and its replay make claims, one token at a time, on the same noise. Some pairs of claims are
incompatible. Two more steps turn a meeting of incompatible claims into a run that fails while its
replay succeeds (`checkKernel`).

* `meets_div_le_rescue`: for every sampler the probability of this is at least the probability that
  incompatible claims meet, divided by the square of the number of incompatible pairs.
* `pairMean_checkAnswers`: every sampler for the claims has a continuation for which this is an
  equality. It draws the same number in the run and in the replay, and it compares one uniform
  number with both chances.
* `rescueChecksPairs`: the two facts together, for every number of later steps.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open scoped Finset
open Basic.Probability (bernoulliVec isProbVec_uniformVec pushMass pushMass_comp pushMass_id
  toMeasure uniformVec)
open Basic.Sampling (IsCalibrated MeasurableFibres measurableSet_mem_of_fibres sharedNoiseTable)
open Basic.Sequence (TokenKernel)

universe u v

/-! ### Every sampler -/

section Lower

variable {V : Type u} [Fintype V] [DecidableEq V] [Inhabited V] {N : ℕ} {K : TokenKernel V}
  {start : List V} {L T : ℕ} {pairs : Fin N → List V × List V} {w w' : List V}
  {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
  {f : List (CheckToken V N) → U → CheckToken V N}

omit [Fintype V] [DecidableEq V] [MeasurableSpace U] in
/-- The answers of a sampler for the checked agent, read as answers of a sampler for the
claims. -/
def claimAnswers (f : List (CheckToken V N) → U → CheckToken V N) (w : List V) (z : U) : V :=
  (f (w.map .claim) z).content

/-- A sampler for the checked agent contains a sampler for the claims. -/
theorem isSampler_claimAnswers (hf : IsSampler (checkKernel K start L pairs) T μ f) (le : L ≤ T) :
    IsSampler K L μ (claimAnswers f) where
  fibres w v := measurableSet_mem_of_fibres (hf.fibres (w.map CheckToken.claim))
    {a : CheckToken V N | a.content = v}
  law w hw := by
    have law := hf.law (w.map .claim) (by simpa using hw.trans_le le)
    rw [checkKernel_claim hw] at law
    have key := isCalibrated_comp (hf.fibres _) law CheckToken.content
    rwa [pushMass_comp, show CheckToken.content ∘ CheckToken.claim (V := V) (N := N) = id from rfl,
      pushMass_id] at key

omit [Fintype V] [Inhabited V] in
/-- The numbers with the mark `0` in the run and the mark `1` in the replay are the numbers of the
pair of the two claims. -/
private theorem card_marks (inj : Function.Injective pairs) (run : start <+: w)
    (replay : ¬ start <+: w') : (#{r | pairMark start pairs w r = false ∧
      pairMark start pairs w' r = true} : ℝ) = meetsPair pairs w w' := by
  have both (r : Fin N) : (pairMark start pairs w r = false ∧ pairMark start pairs w' r = true) ↔
      pairs r = (w, w') := by
    simp [pairMark, run, replay, Prod.ext_iff]
  simp only [both]
  by_cases h : ∃ r, pairs r = (w, w')
  · rw [meetsPair, ite_eq_left h]
    obtain ⟨r, hr⟩ := h
    have one : ({s | pairs s = (w, w')} : Finset (Fin N)) = {r} := by
      ext s
      simp [← hr, inj.eq_iff]
    rw [one, Finset.card_singleton, Nat.cast_one]
  · rw [meetsPair, ite_eq_right h]
    push Not at h
    rw [Finset.filter_eq_empty_iff.mpr fun r _ => h r, Finset.card_empty, Nat.cast_zero]

/-- The two steps of the check, for every sampler. -/
private theorem meets_div_le_lastTwo (hf : IsSampler (checkKernel K start L pairs) T μ f)
    (hT : L + 2 ≤ T) (inj : Function.Injective pairs) (len : w.length = L) (len' : w'.length = L)
    (run : start <+: w) (replay : ¬ start <+: w') :
    meetsPair pairs w w' / N ^ 2 ≤
      pairMean μ f (rescues (verdictAt (L + 1))) 2 (w.map .claim) (w'.map .claim) := by
  rcases Nat.eq_zero_or_pos N with rfl | pos
  · simpa using pairMean_nonneg (rescues_verdictAt_nonneg (L + 1)) 2 _ _
  have short {k : List V} (hk : k.length = L) : (k.map (CheckToken.claim (N := N))).length < T := by
    rw [List.length_map]
    omega
  have short' {k : List V} (hk : k.length = L) (b : CheckToken V N) :
      (k.map CheckToken.claim ++ [b]).length < T := by
    rw [List.length_append, List.length_map, List.length_singleton]
    omega
  have chance {k : List V} (hk : k.length = L) (r : Fin N) :
      value (checkKernel K start L pairs) (verdictAt (L + 1)) 1 (k.map .claim ++ [.number r]) =
        (((Equiv.refl (Fin N)) r : ℕ) + (pairMark start pairs k r).toNat) / N := by
    rw [value_verdictAt _ (by simp [hk]), checkKernel_verdict hk]
    simp [pushMass, bernoulliVec]
  rw [pairMean_eq_coupledTrace_mean hf.fibres, ← card_marks inj run replay]
  exact card_div_sq_le_lastTwo (K := checkKernel K start L pairs) (verdictAt_mem_Icc _)
    (Equiv.refl (Fin N)) (pick := .number) (J := fun g g' => sharedNoiseTable μ (f g) (f g'))
    (checkKernel_number len pos) (checkKernel_number len' pos) (chance len) (chance len')
    ((hf.law _ (short len)).isCoupling (hf.law _ (short len')) (hf.fibres _) (hf.fibres _))
    fun b b' => (hf.law _ (short' len b)).isCoupling (hf.law _ (short' len' b')) (hf.fibres _)
      (hf.fibres _)

omit [Fintype V] [DecidableEq V] [Inhabited V] in
/-- No history begins with two different histories of equal length. -/
private theorem not_prefix {h h' : List V} (len : h.length = h'.length) (ne : h ≠ h')
    (hw' : h' <+: w') : ¬ h <+: w' := fun hw =>
  ne ((List.prefix_of_prefix_length_le hw hw' len.le).eq_of_length len)

/-- **Every sampler.** The run begins with `h` and the replay with `h'`, and `j` tokens of their
claims are missing. The probability that the run fails and the replay succeeds is at least the
probability that the two claims are an incompatible pair, divided by `N ^ 2`. -/
theorem meets_div_le_rescue {h h' : List V} (same : h.length = h'.length) (ne : h ≠ h')
    (hf : IsSampler (checkKernel K h L pairs) T μ f) (hT : L + 2 ≤ T)
    (inj : Function.Injective pairs) (j : ℕ) {w w' : List V} (len : w.length + j = L)
    (len' : w'.length + j = L) (run : h <+: w) (replay : h' <+: w') :
    pairMean μ (claimAnswers f) (meetsPair pairs) j w w' / N ^ 2 ≤
      pairMean μ f (rescues (verdictAt (L + 1))) (j + 2) (w.map .claim) (w'.map .claim) := by
  have fibres := (isSampler_claimAnswers hf (by omega)).fibres
  induction j generalizing w w' with
  | zero =>
    rw [pairMean_zero]
    exact meets_div_le_lastTwo hf hT inj len len' run (not_prefix same ne replay)
  | succ j ih =>
    rw [pairMean_succ fibres, Nat.add_right_comm, pairMean_succ hf.fibres, ← integral_div]
    refine integral_mono_ae ((integrable_pairMean fibres _ j w w').div_const _)
      (integrable_pairMean hf.fibres _ (j + 2) _ _) ?_
    have law {k : List V} (hk : k.length < L) : ∀ᵐ z ∂μ, ∃ x, f (k.map .claim) z = .claim x := by
      have law := hf.law (k.map .claim) (by simp; omega)
      rw [checkKernel_claim hk] at law
      exact ae_exists_draw law
    filter_upwards [law (k := w) (by omega), law (k := w') (by omega)] with z ⟨x, hx⟩ ⟨x', hx'⟩
    have next := ih (w := w ++ [x]) (w' := w' ++ [x']) (by simp; omega) (by simp; omega)
      (run.trans (List.prefix_append _ _)) (replay.trans (List.prefix_append _ _))
    simpa [claimAnswers, hx, hx', CheckToken.content] using next

end Lower

/-! ### A sampler that attains the bound -/

section Attained

variable {V : Type u} [DecidableEq V] [Inhabited V] {N N' : ℕ} {K : TokenKernel V}
  {start : List V} {L : ℕ} {pairs : Fin N → List V × List V} {w w' : List V} {U : Type v}
  {f : List V → U → V}

/-- A sampler for the checked agent, for every sampler `f` for the claims. The noise of a step has
a second part, a uniform number. The first step of the check returns this number. The second step
gives the verdict `true` if the number in its noise is less than `r + φ`. The number is below `N`,
except for `N = 0`, where it is not used. -/
def checkAnswers (f : List V → U → V) (start : List V) (L : ℕ) (pairs : Fin N → List V × List V)
    (h : List (CheckToken V N)) (z : U × Fin N') : CheckToken V N :=
  if h.length < L then .claim (f (h.map CheckToken.content) z.1)
  else if h.length = L then if small : (z.2 : ℕ) < N then .number ⟨z.2, small⟩ else .verdict false
  else match h.getLast? with
    | some (.number r) => .verdict (decide
        ((z.2 : ℕ) < r + (pairMark start pairs (h.dropLast.map CheckToken.content) r).toNat))
    | _ => .verdict false

private theorem checkAnswers_claim (len : w.length < L) (z : U × Fin N') :
    checkAnswers f start L pairs (w.map .claim) z = .claim (f w z.1) := by
  have eq := map_content_claim (N := N) w
  simp only [checkAnswers, List.length_map, len, ite_true, eq]

private theorem checkAnswers_verdict (len : w.length = L) (r : Fin N) (z : U × Fin N') :
    checkAnswers f start L pairs (w.map .claim ++ [.number r]) z = .verdict
      (decide ((z.2 : ℕ) < r + (pairMark start pairs w r).toNat)) := by
  have eq := map_content_claim (N := N) w
  have long : (w.map CheckToken.claim ++ [CheckToken.number r]).length = L + 1 := by simp [len]
  simp only [checkAnswers, long, Nat.not_succ_lt_self, Nat.succ_ne_self, ite_false,
    List.getLast?_concat, List.dropLast_concat, eq]

variable [Fintype V] [NeZero N'] [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]

/-- The law of a uniform number below `N'`. -/
noncomputable abbrev numberNoise (N' : ℕ) [NeZero N'] : Measure (Fin N') :=
  toMeasure (uniformVec (Fin N')) isProbVec_uniformVec

/-- After every history the answer has measurable fibres and the law of the kernel. -/
private theorem checkAnswers_law (size : N = 0 ∨ N' = N) (hf : IsSampler K L μ f)
    (h : List (CheckToken V N)) :
    MeasurableFibres (checkAnswers (N' := N') f start L pairs h) ∧
      IsCalibrated (μ.prod (numberNoise N')) (checkAnswers f start L pairs h)
        (checkKernel K start L pairs h) := by
  -- an answer that reads the number in the noise only
  have reads {σ : Fin N' → CheckToken V N} {p : CheckToken V N → ℝ}
      (law : IsCalibrated (numberNoise N') σ p) :
      MeasurableFibres (fun z : U × Fin N' => σ z.2) ∧
        IsCalibrated (μ.prod (numberNoise N')) (fun z => σ z.2) p := by
    have fib : MeasurableFibres σ := fun _ => (Set.toFinite _).measurableSet
    exact ⟨fun a => measurable_snd (fib a), law.comp_measurePreserving measurePreserving_snd fib⟩
  have certain := reads (isCalibrated_const (numberNoise N') (CheckToken.verdict (V := V) false))
  by_cases short : h.length < L
  · have fib := hf.fibres (h.map CheckToken.content)
    have fib' : MeasurableFibres fun u => CheckToken.claim (N := N)
        (f (h.map CheckToken.content) u) :=
      fun a => measurableSet_mem_of_fibres fib {v | CheckToken.claim v = a}
    have law := isCalibrated_comp fib (hf.law _ (by simpa using short)) (CheckToken.claim (N := N))
    have eq : checkAnswers (N' := N') f start L pairs h =
        (fun u => CheckToken.claim (f (h.map CheckToken.content) u)) ∘ Prod.fst := by
      funext z
      simp only [checkAnswers, short, ite_true, Function.comp_apply]
    rw [eq]
    simp only [checkKernel, short, ite_true]
    exact ⟨fun a => measurable_fst (fib' a),
      law.comp_measurePreserving measurePreserving_fst fib'⟩
  by_cases here : h.length = L
  · rcases size with rfl | rfl
    · have none (r : Fin 0) : h.getLast? ≠ some (.number r) := r.elim0
      have eq : checkAnswers (U := U) (N' := N') f start L pairs h = fun _ => .verdict false := by
        funext z
        simp [checkAnswers, here]
      have eq' : checkKernel K start L pairs h = Pi.single (.verdict false) 1 := by
        simp only [checkKernel, here, lt_irrefl, and_false, ite_false]
      rw [eq, eq']
      exact certain
    · have eq : checkAnswers (U := U) f start L pairs h = fun z => .number z.2 := by
        funext z
        simp only [checkAnswers, here, lt_irrefl, ite_true, ite_false, Fin.is_lt, dite_true,
          Fin.eta]
      have pos : 0 < N' := NeZero.pos N'
      have eq' : checkKernel K start L pairs h = pushMass .number (uniformVec (Fin N')) := by
        simp only [checkKernel, here, lt_irrefl, pos, and_self, ite_true, ite_false]
      rw [eq, eq']
      exact reads (σ := fun r => .number r) (isCalibrated_part (pushMass_id _) _)
  by_cases last : ∃ r, h.getLast? = some (.number r)
  · obtain ⟨r, last⟩ := last
    obtain rfl : N' = N := size.resolve_left (by have := r.pos; omega)
    have eq : checkAnswers (U := U) (N' := N') f start L pairs h = fun z => .verdict (decide
        ((z.2 : ℕ) < r + (pairMark start pairs (h.dropLast.map CheckToken.content) r).toNat)) := by
      funext z
      simp only [checkAnswers, short, here, ite_false, last]
    have law := pushMass_rank_lt (Equiv.refl (Fin N')) r.pos
      (add_mark_le r (pairMark start pairs (h.dropLast.map CheckToken.content) r))
    rw [Nat.cast_add] at law
    rw [eq]
    simp only [checkKernel, short, here, false_and, ite_false, last]
    exact reads (σ := fun s => .verdict (decide ((s : ℕ) < r + (pairMark start pairs
      (h.dropLast.map CheckToken.content) r).toNat))) (isCalibrated_part law _)
  · have none (r : Fin N) : h.getLast? ≠ some (.number r) := fun eq => last ⟨r, eq⟩
    have eq : checkAnswers (U := U) (N' := N') f start L pairs h = fun _ => .verdict false := by
      funext z
      simp only [checkAnswers, short, here, ite_false]
    have eq' : checkKernel K start L pairs h = Pi.single (.verdict false) 1 := by
      simp only [checkKernel, short, here, false_and, ite_false]
    rw [eq, eq']
    exact certain

/-- **The sampler for the checked agent.** It has the right laws at every history, so it is a
sampler for every number of steps. -/
theorem isSampler_checkAnswers (size : N = 0 ∨ N' = N) (hf : IsSampler K L μ f) (T : ℕ) :
    IsSampler (checkKernel K start L pairs) T (μ.prod (numberNoise N'))
      (checkAnswers f start L pairs) :=
  ⟨fun h => (checkAnswers_law size hf h).1, fun h _ => (checkAnswers_law size hf h).2⟩

/-- The two steps of the check, for this sampler. -/
private theorem lastTwo_checkAnswers (size : N = 0 ∨ N' = N) (hf : IsSampler K L μ f)
    (inj : Function.Injective pairs) (len : w.length = L) (len' : w'.length = L)
    (run : start <+: w) (replay : ¬ start <+: w') :
    pairMean (μ.prod (numberNoise N')) (checkAnswers f start L pairs)
        (rescues (verdictAt (L + 1))) 2 (w.map .claim) (w'.map .claim) =
      meetsPair pairs w w' / N ^ 2 := by
  have fibres := (isSampler_checkAnswers (start := start) (pairs := pairs) size hf 0).fibres
  rcases size with rfl | rfl
  · -- without a number both verdicts are `false`
    have zero : ((0 : ℕ) : ℝ) ^ 2 = 0 := by simp
    rw [zero, div_zero]
    refine pairMean_eq_zero_of_forall fibres fun z => pairMean_eq_zero_of_forall fibres fun z' => ?_
    have fails : checkAnswers f start L pairs (w'.map .claim ++
        [checkAnswers f start L pairs (w'.map .claim) z]) z' = .verdict false := by
      have none (h : List (CheckToken V 0)) (r : Fin 0) : h.getLast? ≠ some (.number r) :=
        r.elim0
      simp [checkAnswers, len']
    have second : verdictAt (L + 1) (w'.map .claim ++
        [checkAnswers f start L pairs (w'.map .claim) z] ++ [CheckToken.verdict false]) = 0 := by
      rw [verdictAt_append (by simp [len'])]
      simp
    rw [pairMean_zero, rescues, fails, second, mul_zero]
  · have draw {k : List V} (hk : k.length = L) (z : U × Fin N') :
        checkAnswers f start L pairs (k.map .claim) z = .number z.2 := by
      simp only [checkAnswers, List.length_map, hk, lt_irrefl, ite_false, ite_true, Fin.is_lt,
        dite_true, Fin.eta]
    have law : IsCalibrated (μ.prod (numberNoise N')) Prod.snd (uniformVec (Fin N')) := by
      have one := isCalibrated_part (pushMass_id (uniformVec (Fin N'))) id
      rw [pushMass_id] at one
      have fib : MeasurableFibres fun r : Fin N' => id (id r) :=
        fun _ => (Set.toFinite _).measurableSet
      have both := one.comp_measurePreserving (measurePreserving_snd (μ := μ)) fib
      exact both
    have verdict {k : List V} (hk : k.length = L) (r : Fin N') (z : U × Fin N') :
        verdictAt (L + 1) (k.map .claim ++ [CheckToken.number r] ++
          [checkAnswers f start L pairs (k.map .claim ++ [CheckToken.number r]) z]) =
            if ((Equiv.refl (Fin N')) z.2 : ℕ) <
              ((Equiv.refl (Fin N')) r : ℕ) + (pairMark start pairs k r).toNat
            then 1 else 0 := by
      rw [verdictAt_append (by simp [hk]), checkAnswers_verdict hk]
      by_cases lt : (z.2 : ℕ) < r + (pairMark start pairs k r).toNat <;> simp [lt]
    rw [← card_marks inj run replay]
    exact lastTwo_eq_card_div_sq (g := verdictAt (L + 1)) fibres (Equiv.refl (Fin N'))
      (pick := .number) (π := Prod.snd)
      (fun a => measurable_snd (Set.toFinite {a}).measurableSet) law (draw len) (draw len')
      (verdict len) (verdict len')

/-- **The bound is attained.** With this sampler the run fails and the replay succeeds with
probability exactly the probability that the two claims are an incompatible pair, divided by
`N ^ 2`. -/
theorem pairMean_checkAnswers {h h' : List V} (same : h.length = h'.length) (ne : h ≠ h')
    (size : N = 0 ∨ N' = N) (hf : IsSampler K L μ f) (inj : Function.Injective pairs) (j : ℕ)
    {w w' : List V} (len : w.length + j = L) (len' : w'.length + j = L) (run : h <+: w)
    (replay : h' <+: w') :
    pairMean (μ.prod (numberNoise N')) (checkAnswers f h L pairs) (rescues (verdictAt (L + 1)))
        (j + 2) (w.map .claim) (w'.map .claim) =
      pairMean μ f (meetsPair pairs) j w w' / N ^ 2 := by
  have fibres := (isSampler_checkAnswers (start := h) (pairs := pairs) size hf 0).fibres
  induction j generalizing w w' with
  | zero =>
    rw [pairMean_zero]
    exact lastTwo_checkAnswers size hf inj len len' run (not_prefix same ne replay)
  | succ j ih =>
    have short : w.length < L := by omega
    have short' : w'.length < L := by omega
    have next (z : U × Fin N') := ih (w := w ++ [f w z.1]) (w' := w' ++ [f w' z.1])
      (by simp; omega) (by simp; omega) (run.trans (List.prefix_append _ _))
      (replay.trans (List.prefix_append _ _))
    simp only [List.map_append, List.map_cons, List.map_nil] at next
    rw [Nat.add_right_comm, pairMean_succ fibres, pairMean_succ hf.fibres, ← integral_div]
    simp only [checkAnswers_claim short, checkAnswers_claim short', next]
    rw [integral_fun_fst (fun u => pairMean μ f (meetsPair pairs) j (w ++ [f w u])
      (w' ++ [f w' u]) / (N : ℝ) ^ 2), probReal_univ, one_smul]

end Attained

/-! ### The theorem -/

/-- **Two more steps check a pair of claims.** The least probability that the run fails and the
replay succeeds is the least probability that the two claims are an incompatible pair, divided by
the square of the number of these pairs. In particular one is zero for some sampler if and only if
the other is. -/
theorem rescueChecksPairs : RescueChecksPairs.{u} := by
  intro V _ _ _ K hK N pairs inj h h' same ne k m hm
  obtain ⟨j, rfl⟩ : ∃ j, m = k + 2 + j := ⟨m - (k + 2), by omega⟩
  have reads (w x : List (CheckToken V N))
      (hw : w.length = (h.map (CheckToken.claim (N := N))).length + (k + 2)) :
      verdictAt (h.length + k + 1) (w ++ x) = verdictAt (h.length + k + 1) w :=
    verdictAt_append_of_lt (by rw [List.length_map] at hw; omega) x
  rw [pairValues_add_of_readsFirst (isRowStochastic_checkKernel hK) (by simp [same])
    (readsFirst_rescues reads fun w x hw => reads w x (by simpa [same] using hw))]
  have low : ∀ r ∈ pairValues (checkKernel K h (h.length + k) pairs)
      (rescues (verdictAt (h.length + k + 1))) (k + 2) (h.map .claim) (h'.map .claim),
        ∃ s ∈ pairValues K (meetsPair pairs) k h h', s / N ^ 2 ≤ r := by
    rintro _ ⟨U, _, μ, f, _, hf, rfl⟩
    rw [List.length_map] at hf
    exact ⟨_, ⟨U, _, μ, claimAnswers f, inferInstance, isSampler_claimAnswers hf (by omega), rfl⟩,
      meets_div_le_rescue same ne hf (by omega) inj k rfl (by rw [same]) (List.prefix_refl h)
        (List.prefix_refl h')⟩
  have high : ∀ s ∈ pairValues K (meetsPair pairs) k h h',
      s / N ^ 2 ∈ pairValues (checkKernel K h (h.length + k) pairs)
        (rescues (verdictAt (h.length + k + 1))) (k + 2) (h.map .claim) (h'.map .claim) := by
    rintro _ ⟨U, _, μ, f, _, hf, rfl⟩
    obtain ⟨N', _, size⟩ : ∃ N', ∃ _ : NeZero N', N = 0 ∨ N' = N := by
      rcases Nat.eq_zero_or_pos N with zero | pos
      · exact ⟨1, inferInstance, .inl zero⟩
      · exact ⟨N, ⟨pos.ne'⟩, .inr rfl⟩
    exact ⟨U × Fin N', inferInstance, μ.prod (numberNoise N'),
      checkAnswers f h (h.length + k) pairs, inferInstance, isSampler_checkAnswers size hf _,
      pairMean_checkAnswers same ne size hf inj k rfl (by rw [same]) (List.prefix_refl h)
        (List.prefix_refl h')⟩
  refine ⟨low, high, fun zero => ?_, fun zero => by simpa using high 0 zero⟩
  obtain ⟨s, hs, le⟩ := low 0 zero
  have nonneg : 0 ≤ s := by
    obtain ⟨U, _, μ, f, _, hf, rfl⟩ := hs
    exact pairMean_nonneg (meetsPair_nonneg pairs) _ _ _
  suffices s = 0 by rwa [this] at hs
  rcases Nat.eq_zero_or_pos N with rfl | pos
  · -- an empty list has no pair to meet
    obtain ⟨U, _, μ, f, _, hf, rfl⟩ := hs
    have none : meetsPair pairs = fun _ _ => 0 := by
      funext w w'
      exact meetsPair_eq_zero_iff.mpr fun r => r.elim0
    simp [pairMean, none]
  · exact le_antisymm ((div_le_iff₀ (by positivity)).mp le |>.trans_eq (zero_mul _)) nonneg

end WhichStep.Replay
