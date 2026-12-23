module

public import WhichStep.Joint.EarlyProfilesSplit
public import WhichStep.Joint.PassGrid
public import WhichStep.Joint.PassPropagate

/-! # A single optimal continuation for all choices of early answers

Each incoming set masks the same family of profiles at the cut. For all such sets
and all choices of row at the cut, the same later rows attain the integral of the
largest active profile.
-/

@[expose] public section

namespace WhichStep.Joint.EarlyProfiles

open MeasureTheory Basic.Sequence Basic.Probability
open EarlyDefaults Quantile PassGrid
open scoped Classical

variable {V : Type} [Fintype V] [Nonempty V] {T : ℕ} {K : TokenKernel V}
  {s : Fin T → V} {g : List V → Bool} {D : Finset (Fin T)} {r u : Fin T}
  {A : (i : Fin T) → Finset (Fin i → V)} {d : (i : Fin T) → StepRow V i} {I : Finset (Fin T)}

theorem profile_valid (hK : IsRowStochastic K) (hs : Observed K s)
    (h : Fin r → V) (b : V) : IsProfile (profile K s g D r u h b) := by
  unfold profile
  by_cases ne : (propagate K s D u.val (nextStarts s D r (fun _ => b) {h})).Nonempty
  · simpa only [dite_eq_left ne] using rowQuantile_max_profile hK hs g D u ne
  · simp only [dite_eq_right ne]
    exact ⟨fun _ _ _ _ _ => le_rfl, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩

/-- Masking by an incoming set amounts to taking the union of all its descendants. -/
theorem value_union (hK : IsRowStochastic K) (hs : Observed K s)
    (B : Finset (Fin r → V)) (w : StepRow V r)
    (ne : (propagate K s D u.val (nextStarts s D r w B)).Nonempty) :
    value (EarlyGrid.mask B (profile K s g D r u)) w =
      ∫ t in (0 : ℝ)..1, (propagate K s D u.val (nextStarts s D r w B)).sup' ne
        fun y => rowQuantile K s u (answerScore K s g D u) y t := by
  rw [value, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  let Q := fun y => rowQuantile K s u (answerScore K s g D u) y t
  let F := EarlyGrid.mask B (profile K s g D r u)
  let C := propagate K s D u.val (nextStarts s D r w B)
  let H := fun h => propagate K s D u.val (nextStarts s D r (fun _ => w h) {h})
  have eq : C = Finset.univ.biUnion fun h => if h ∈ B then H h else ∅ :=
    propagate_nextStarts K s D r u w B
  change (Finset.univ.sup' Finset.univ_nonempty fun h => F h (w h) t) = C.sup' ne Q
  have nn : 0 ≤ C.sup' ne Q := ((rowQuantile_max_profile hK hs g D u ne).2 ht).1
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun h hh => ?_
    by_cases hb : h ∈ B
    · by_cases hy : (propagate K s D u.val (nextStarts s D r (fun _ => w h) {h})).Nonempty
      · simp only [F, EarlyGrid.mask, ite_eq_left hb, profile, dite_eq_left hy]
        refine Finset.sup'_le _ _ fun y mem => Finset.le_sup' Q ?_
        rw [eq]
        exact Finset.mem_biUnion.mpr ⟨h, hh, by simpa only [ite_eq_left hb] using mem⟩
      · simpa only [F, EarlyGrid.mask, ite_eq_left hb, profile, dite_eq_right hy] using nn
    · simpa only [F, EarlyGrid.mask, ite_eq_right hb] using nn
  · refine Finset.sup'_le _ _ fun y mem => ?_
    rw [eq] at mem
    obtain ⟨h, hh, hy⟩ := Finset.mem_biUnion.mp mem
    by_cases hb : h ∈ B
    · rw [ite_eq_left hb] at hy
      refine le_trans ?_ (Finset.le_sup' (fun h => F h (w h) t) hh)
      have present : (propagate K s D u.val (nextStarts s D r (fun _ => w h) {h})).Nonempty :=
        ⟨y, hy⟩
      simp only [F, EarlyGrid.mask, ite_eq_left hb, profile, dite_eq_left present]
      exact Finset.le_sup' Q hy
    · simp [hb] at hy

/-- For every choice of earlier and pivot laws, a common suffix achieves the masked
profile value. Any suffix costs at least that much. -/
theorem profile_costs (hK : IsRowStochastic K) (hs : Observed K s)
    (lt : r < u) (out : u ∉ D)
    (between : ∀ i : Fin T, r < i → i < u → ¬ Varies K s D i)
    (after : ∀ i j, u < i → u < j → Varies K s D i → Varies K s D j → i = j) :
    ∃ low : (i : Fin T) → StepRow V i → ℝ, (∀ i, PosteriorRow K s i (low i)) ∧
      ∀ (B : Finset (Fin r → V)), B.Nonempty →
      ∀ q : (i : Fin T) → StepRow V i → ℝ, (∀ i, PosteriorRow K s i (q i)) →
        successVector s g D (Function.update low r (q r)) r B =
          (∑ w, q r w * value (EarlyGrid.mask B (profile K s g D r u)) w) ∧
        (∑ w, q r w * value (EarlyGrid.mask B (profile K s g D r u)) w) ≤
          successVector s g D q r B := by
  obtain ⟨low, hlow, optimal⟩ := passSuffix (g := g) hK hs out after
  refine ⟨low, hlow, fun B reach q hq => ?_⟩
  let C := fun w => propagate K s D u.val (nextStarts s D r w B)
  have ne (w) : (C w).Nonempty :=
    propagate_nonempty (n := r.val + 1) (u := u.val) lt u.isLt.le (nextStarts_nonempty w reach)
  have next {p : (i : Fin T) → StepRow V i → ℝ} (hp : ∀ i, PosteriorRow K s i (p i)) (w) :
      successVector s g D p (r + 1) (nextStarts s D r w B) = successVector s g D p u (C w) :=
    successVector_propagate (n := r.val + 1) (u := u.val) hs hp lt u.isLt.le
      (fun i hi hi' => between i hi hi') _
  constructor
  · rw [successVector_update r (hlow r).law.sum_eq_one, stepBack]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [next hlow w, (optimal _ (ne w)).2, value_union hK hs B w (ne w)]
  · rw [successVector_step r (hq r).law, stepBack]
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ ((hq r).law.nonneg w)
    rw [next hq w, value_union hK hs B w (ne w)]
    exact (optimal _ (ne w)).1.2 ⟨q, hq, rfl⟩

omit [Nonempty V] in
theorem posterior_update {q : (i : Fin T) → StepRow V i → ℝ}
    (hq : ∀ i, PosteriorRow K s i (q i)) {p} (hp : PosteriorRow K s r p) (i) :
    PosteriorRow K s i (Function.update q r p i) := by
  by_cases e : i = r
  · subst i
    rwa [Function.update_self]
  · rw [Function.update_of_ne e]
    exact hq i

omit [Nonempty V] in
theorem posterior_splice {q p : (i : Fin T) → StepRow V i → ℝ}
    (hq : ∀ i, PosteriorRow K s i (q i)) (hp : ∀ i, PosteriorRow K s i (p i)) (i) :
    PosteriorRow K s i (splice r q p i) := by
  unfold splice
  split <;> [exact hq i; exact hp i]

theorem exactProfiles : ExactProfiles := by
  intro V _ _ T K hK s hs g D r u lt out between after
  obtain ⟨low, hlow, mean⟩ := profile_costs (g := g) hK hs lt out between after
  refine ⟨low, hlow, fun A d I before q hq => ?_⟩
  have h' := posterior_update hlow (hq r)
  refine ⟨posterior_splice hq h', ?_, ?_⟩
  · rw [wins_mean before (fun i => (hq i).law) (fun i => (h' i).law), cost]
    exact Finset.sum_congr rfl fun z _ => congrArg (tensor q z * ·)
      (mean _ (incoming_nonempty r.isLt.le) q hq).1
  · have eq := wins_mean (s := s) (g := g) (D := D) (A := A) (d := d) before
      (fun i => (hq i).law) (fun i => (hq i).law)
    rw [show splice r q q = q from funext fun i => by simp [splice]] at eq
    rw [eq, cost]
    refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_
      ((isProbVec_tensor fun i => (hq i).law).nonneg z)
    exact (mean _ (incoming_nonempty r.isLt.le) q hq).2

/-- An independently chosen pivot row may serve a fixed distribution of incoming sets. -/
theorem realize (hK : IsRowStochastic K) (hs : Observed K s)
    (lt : r < u) (out : u ∉ D)
    (between : ∀ i : Fin T, r < i → i < u → ¬ Varies K s D i)
    (after : ∀ i j, u < i → u < j → Varies K s D i → Varies K s D j → i = j)
    (before : ∀ i ∈ I, i < r)
    {q : (i : Fin T) → StepRow V i → ℝ} (hq : ∀ i, PosteriorRow K s i (q i))
    {p : StepRow V r → ℝ} (hp : PosteriorRow K s r p) :
    ∃ x : (i : Fin T) → StepRow V i → ℝ, (∀ i, PosteriorRow K s i (x i)) ∧
      eventMass (tensor x) (wins s g D A d I) =
        ∑ z, tensor q z * ∑ w, p w * value
          (EarlyGrid.mask (incoming s D (earlyRows A d I z) r) (profile K s g D r u)) w := by
  obtain ⟨low, hlow, mean⟩ := profile_costs (g := g) hK hs lt out between after
  have h' := posterior_update hlow hp
  refine ⟨splice r q (Function.update low r p), posterior_splice hq h', ?_⟩
  rw [wins_mean before (fun i => (hq i).law) (fun i => (h' i).law)]
  refine Finset.sum_congr rfl fun z _ => congrArg (tensor q z * ·) ?_
  have eq := (mean (incoming s D (earlyRows A d I z) r) (incoming_nonempty r.isLt.le)
    (Function.update q r p) (posterior_update hq hp)).1
  rwa [Function.update_self] at eq

end WhichStep.Joint.EarlyProfiles
