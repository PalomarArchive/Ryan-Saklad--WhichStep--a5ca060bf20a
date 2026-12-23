module

public import WhichStep.Replay.LastTwoSteps

/-! # The point of no return: how many reruns or questions find it

An agent draws `T` tokens one after another, and its run fails. A rerun from the prefix of `m`
tokens keeps the first `m` tokens of the run and draws the later ones afresh. `rerunChance` is the
chance that it succeeds. Once this chance is zero for a prefix, it is zero for every longer prefix
(`rerunChance_eq_zero_of_le`). The point of no return is the least `m` with chance zero. If it is
not `0`, it is the first step, counted from `1`, after which the run can no longer succeed.

What does it cost to find this point? Let a rerun from any shorter prefix succeed with probability
at least `v`, where `0 < v < 1`, and let `δ` be the allowed probability of an error.

* *A plan that is fixed in advance.* `⌈log (1 / δ) / log (1 / (1 - v))⌉` reruns from each prefix of
  `1, …, T - 1` tokens are enough (`isCorrectPlan_lastSuccess`). At least
  `log ((1 - δ) / δ) / log (1 / (1 - v))` reruns from each of them are needed
  (`le_reruns_of_isCorrectPlan`), even if the plan sees all tokens of its reruns and tosses coins.
* *Bisection with reruns.* `⌈log (⌈log₂ T⌉ / δ) / log (1 / (1 - v))⌉` reruns for each of at most
  `⌈log₂ T⌉` questions are enough (`isCorrectPlan_bisect`).

*Proofs.* A success from the prefix of `m` tokens shows that the point of no return is later. So
reruns mislead only if all of them fail at a prefix from which success is possible, and for `n`
reruns this has probability at most `(1 - v) ^ n`. For the lower bound take agents that wait, and
that can win only in one of their first `t` steps (`waitKernel`). For the run that only waits, the
point of no return is `t`. The agents for `t` and `t + 1` differ in the reruns from the prefix of
`t` tokens. These always fail for the first agent, and they all fail with probability `(1 - v) ^ n`
for the second. A plan that is right for both agents needs a large `n`.
-/

@[expose] public section

namespace WhichStep.Replay

open Set
open scoped Finset
open Basic.Decision (expectation)
open Basic.Probability (IsProbVec IsRowStochastic eventMass eventMass_biUnion_le eventMass_compl_eq
  eventMass_def eventMass_nonneg eventMass_tensor_pi eventMass_univ isProbVec_tensor tensor)
open Basic.Sequence (QueryTree TokenKernel before traceMass traceMass_nonneg traceMass_succ
  traceMass_sum)

universe u

/-! ### Reruns from a prefix -/

section Reruns

variable {V : Type u} [Fintype V] {T : ℕ}

/-- The expected outcome of a rerun that keeps the first `m` tokens of the run `s` and draws the
later tokens afresh. If the outcome has the values `0` and `1`, this is the chance that the rerun
succeeds. -/
noncomputable def rerunChance (K : TokenKernel V) (g : List V → ℝ) (s : Fin T → V) (m : ℕ) : ℝ :=
  value K g (T - m) ((List.ofFn s).take m)

variable {K : TokenKernel V} {g : List V → ℝ} {s : Fin T → V}

/-- A rerun that keeps all tokens has the outcome of the run. -/
theorem rerunChance_of_le {m : ℕ} (le : T ≤ m) : rerunChance K g s m = g (List.ofFn s) := by
  rw [rerunChance, Nat.sub_eq_zero_of_le le, value_at_end, List.take_of_length_le (by simpa)]

/-- One more token of the run cannot bring back a chance of success. -/
private theorem rerunChance_succ_eq_zero (hK : IsRowStochastic K) (nonneg : ∀ h, 0 ≤ g h)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) {m : ℕ} (lost : rerunChance K g s m = 0) :
    rerunChance K g s (m + 1) = 0 := by
  rcases lt_or_ge m T with lt | le
  · have take : (List.ofFn s).take (m + 1) = (List.ofFn s).take m ++ [s ⟨m, lt⟩] := by
      rw [List.take_add_one]
      simp [lt]
    rw [rerunChance, show T - m = T - (m + 1) + 1 by omega, value_one_step] at lost
    have term := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => mul_nonneg ((hK _).nonneg b)
      (Finset.sum_nonneg fun y _ => mul_nonneg
        (traceMass_nonneg K (fun h => (hK h).nonneg) _ _ y) (nonneg _))).mp lost (s ⟨m, lt⟩)
          (Finset.mem_univ _)
    rw [rerunChance, take]
    exact (mul_eq_zero.mp term).resolve_left (pos ⟨m, lt⟩).ne'
  · rwa [rerunChance_of_le (by omega), ← rerunChance_of_le (K := K) (g := g) (s := s) le]

/-- **No way back.** Take a run of positive probability, and an outcome that is never negative. If
reruns from a prefix have the expected outcome zero, then reruns from every longer prefix have it
too. -/
theorem rerunChance_eq_zero_of_le (hK : IsRowStochastic K) (nonneg : ∀ h, 0 ≤ g h)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) {t m : ℕ} (lost : rerunChance K g s t = 0)
    (le : t ≤ m) : rerunChance K g s m = 0 := by
  induction m, le using Nat.le_induction with
  | base => exact lost
  | succ m _ ih => exact rerunChance_succ_eq_zero hK nonneg pos ih

end Reruns

/-! ### Plans with reruns -/

section Plans

variable {V : Type u} {T : ℕ}

/-- The data of a plan with `N m` reruns from the prefix of `m` tokens, for every `m < T`: the new
tokens of all its reruns. -/
abbrev Reruns (V : Type u) {T : ℕ} (N : Fin T → ℕ) : Type u :=
  (i : (m : Fin T) × Fin (N m)) → Fin (T - i.1) → V

/-- The joint law of the new tokens of all reruns. The reruns are independent. -/
noncomputable def rerunLaw (K : TokenKernel V) (s : Fin T → V) (N : Fin T → ℕ) :
    Reruns V N → ℝ :=
  tensor fun i => traceMass K ((List.ofFn s).take i.1) (T - i.1)

/-- The rerun with the index `i` succeeds: the outcome of its transcript is `1`. -/
def Succeeds (g : List V → ℝ) (s : Fin T → V) {N : Fin T → ℕ} (x : Reruns V N)
    (i : (m : Fin T) × Fin (N m)) : Prop :=
  g ((List.ofFn s).take i.1 ++ List.ofFn (x i)) = 1

variable [Fintype V]

/-- The probability that a plan names the number `t`. After the plan has seen the new tokens `x` of
all its reruns, it names a number drawn from `answer x`. -/
noncomputable def nameChance (K : TokenKernel V) (s : Fin T → V) {N : Fin T → ℕ}
    (answer : Reruns V N → PMF ℕ) (t : ℕ) : ℝ :=
  ∑ x, rerunLaw K s N x * (answer x t).toReal

/-- A plan is correct for the run `s` and the outcome `g` with error probability at most `δ`. Take
any agent that gives the run positive probability. Let the run be lost after `t ≥ 1` tokens, so that
a rerun that keeps `t` tokens cannot succeed. Let a rerun that keeps fewer tokens succeed with
probability at least `v`. Then the plan names `t` with probability at least `1 - δ`. -/
def IsCorrectPlan (g : List V → ℝ) (s : Fin T → V) (v δ : ℝ) {N : Fin T → ℕ}
    (answer : Reruns V N → PMF ℕ) : Prop :=
  ∀ K : TokenKernel V, IsRowStochastic K → (∀ r, 0 < K (before [] s r) (s r)) →
    ∀ t, 0 < t → rerunChance K g s t = 0 → (∀ m < t, v ≤ rerunChance K g s m) →
      1 - δ ≤ nameChance K s answer t

variable {K : TokenKernel V} {g : List V → ℝ} {s : Fin T → V} {N : Fin T → ℕ}

/-- The joint law of the reruns is a probability vector. -/
theorem isProbVec_rerunLaw (hK : IsRowStochastic K) : IsProbVec (rerunLaw K s N) :=
  isProbVec_tensor fun _ => ⟨traceMass_nonneg K (fun h => (hK h).nonneg) _ _,
    traceMass_sum (fun h => (hK h).sum_eq_one) _ _⟩

/-- The chance of a rerun is the probability that it succeeds. -/
private theorem eventMass_success (zero_one : ∀ h, g h = 0 ∨ g h = 1) (m : ℕ) :
    eventMass (traceMass K ((List.ofFn s).take m) (T - m))
      {y | g ((List.ofFn s).take m ++ List.ofFn y) = 1} = rerunChance K g s m := by
  classical
  rw [eventMass_def, rerunChance, value, expectation]
  refine Finset.sum_congr rfl fun y _ => ?_
  rcases zero_one ((List.ofFn s).take m ++ List.ofFn y) with h | h <;> simp [h]

/-- A rerun that cannot succeed does not succeed. -/
private theorem rerunLaw_eq_zero (hK : IsRowStochastic K) (zero_one : ∀ h, g h = 0 ∨ g h = 1)
    {x : Reruns V N} {i : (m : Fin T) × Fin (N m)} (lost : rerunChance K g s i.1 = 0)
    (success : Succeeds g s x i) : rerunLaw K s N x = 0 := by
  classical
  rw [← eventMass_success zero_one, eventMass_def] at lost
  have term := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => by
    split_ifs
    · exact traceMass_nonneg K (fun h => (hK h).nonneg) _ _ y
    · exact le_rfl).mp lost (x i) (Finset.mem_univ _)
  rw [Succeeds] at success
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [success] using term)

/-- If each rerun from the prefix of `m` tokens succeeds with probability at least `v`, then all
`N m` of them fail with probability at most `(1 - v) ^ N m`. -/
private theorem eventMass_all_fail_le (hK : IsRowStochastic K) (zero_one : ∀ h, g h = 0 ∨ g h = 1)
    {v : ℝ} (m : Fin T) (chance : v ≤ rerunChance K g s m) :
    eventMass (rerunLaw K s N) {x | ∀ i, i.1 = m → ¬Succeeds g s x i} ≤ (1 - v) ^ N m := by
  classical
  let fails (i : (m : Fin T) × Fin (N m)) : Set (Fin (T - i.1) → V) :=
    {y | i.1 = m → ¬g ((List.ofFn s).take i.1 ++ List.ofFn y) = 1}
  have each (i : (m : Fin T) × Fin (N m)) :
      eventMass (traceMass K ((List.ofFn s).take i.1) (T - i.1)) (fails i) ≤
        if i.1 = m then 1 - v else 1 := by
    have prob : IsProbVec (traceMass K ((List.ofFn s).take i.1) (T - i.1)) :=
      ⟨traceMass_nonneg K (fun h => (hK h).nonneg) _ _,
        traceMass_sum (fun h => (hK h).sum_eq_one) _ _⟩
    by_cases h : i.1 = m
    · have eq : fails i = {y | g ((List.ofFn s).take i.1 ++ List.ofFn y) = 1}ᶜ := by
        ext y
        simp [fails, h]
      rw [eq, eventMass_compl_eq prob, eventMass_success zero_one, ite_eq_left h]
      exact sub_le_sub_left (by rwa [h]) 1
    · have eq : fails i = univ := by
        ext y
        simp [fails, h]
      rw [eq, eventMass_univ, ite_eq_right h, prob.sum_eq_one]
  calc eventMass (rerunLaw K s N) {x | ∀ i, i.1 = m → ¬Succeeds g s x i}
      = ∏ i : (m : Fin T) × Fin (N m),
          eventMass (traceMass K ((List.ofFn s).take i.1) (T - i.1)) (fails i) :=
        eventMass_tensor_pi (fun i : (m : Fin T) × Fin (N m) =>
          traceMass K ((List.ofFn s).take i.1) (T - i.1)) fails
    _ ≤ ∏ i : (m : Fin T) × Fin (N m), if i.1 = m then 1 - v else 1 :=
        Finset.prod_le_prod₀ (fun i _ => eventMass_nonneg
          (traceMass_nonneg K (fun h => (hK h).nonneg) _ _) _) fun i _ => each i
    _ = (1 - v) ^ N m := by
        rw [Fintype.prod_sigma, Finset.prod_eq_single m]
        · simp
        · intro m' _ ne
          simp [ne]
        · simp

/-- A plan without coins names `t`, except with the probability of a set `B` that contains all data
on which it errs. -/
private theorem one_sub_le_nameChance (hK : IsRowStochastic K) {rule : Reruns V N → ℕ} {t : ℕ}
    {B : Set (Reruns V N)} (errs : ∀ x, rerunLaw K s N x ≠ 0 → rule x ≠ t → x ∈ B) :
    1 - eventMass (rerunLaw K s N) B ≤ nameChance K s (fun x => PMF.pure (rule x)) t := by
  classical
  have law := isProbVec_rerunLaw (s := s) (N := N) hK
  rw [sub_le_iff_le_add, ← law.sum_eq_one, eventMass_def, nameChance, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have nonneg := law.nonneg x
  by_cases zero : rerunLaw K s N x = 0
  · simp [zero]
  by_cases right : rule x = t
  · have : (0 : ℝ) ≤ if x ∈ B then rerunLaw K s N x else 0 := by split_ifs <;> simp [nonneg]
    simpa [PMF.pure_apply, right] using this
  · simp [PMF.pure_apply, Ne.symm right, errs x zero right]

/-- If the run is lost after `t` tokens and not before, then `t ≤ T`. -/
private theorem le_of_lost {v : ℝ} (hv : 0 < v) {t : ℕ} (lost : rerunChance K g s t = 0)
    (chance : ∀ m < t, v ≤ rerunChance K g s m) : t ≤ T := by
  by_contra lt
  have zero := chance T (not_le.mp lt)
  rw [rerunChance_of_le le_rfl, ← rerunChance_of_le (K := K) (g := g) (s := s) (m := t)
    (by omega), lost] at zero
  exact absurd zero (not_le.mpr hv)

open Real in
/-- With `n ≥ log (c / δ) / log (1 / (1 - v))` one has `c (1 - v) ^ n ≤ δ`. -/
private theorem mul_pow_le {c v δ : ℝ} (hc : 0 ≤ c) (hv : 0 < v) (hv' : v < 1) (hδ : 0 < δ)
    {n : ℕ} (enough : ⌈log (c / δ) / log (1 / (1 - v))⌉₊ ≤ n) : c * (1 - v) ^ n ≤ δ := by
  rcases hc.eq_or_lt with rfl | hc
  · simpa using hδ.le
  have q_pos : 0 < 1 - v := sub_pos.mpr hv'
  have many : log (c / δ) / log (1 / (1 - v)) ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast enough)
  rw [div_le_iff₀ (log_pos (one_lt_one_div q_pos (by linarith))), one_div, log_inv,
    log_div hc.ne' hδ.ne'] at many
  rw [← log_le_log_iff (by positivity) hδ, log_mul hc.ne' (by positivity), log_pow]
  linarith

/-! ### A plan that is fixed in advance -/

open Classical in
/-- The length of the longest prefix from which a rerun succeeded, and `0` if there is none. -/
noncomputable def lastSuccess (g : List V → ℝ) (s : Fin T → V) {N : Fin T → ℕ}
    (x : Reruns V N) : ℕ :=
  ({i | Succeeds g s x i} : Finset _).sup fun i => (i.1 : ℕ)

/-- The rule can only err if all reruns from the last prefix before the point of no return fail. -/
private theorem wrong_name (hK : IsRowStochastic K) (zero_one : ∀ h, g h = 0 ∨ g h = 1)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) {t : ℕ} (ht : 0 < t)
    (lost : rerunChance K g s t = 0) {x : Reruns V N} (occurs : rerunLaw K s N x ≠ 0)
    (wrong : lastSuccess g s x + 1 ≠ t) :
    1 < t ∧ ∀ i : (m : Fin T) × Fin (N m), i.1.val + 1 = t → ¬Succeeds g s x i := by
  classical
  have nonneg (h : List V) : 0 ≤ g h := by rcases zero_one h with h | h <;> simp [h]
  have late (i : (m : Fin T) × Fin (N m)) (success : Succeeds g s x i) : i.1.val < t := by
    by_contra le
    exact occurs (rerunLaw_eq_zero hK zero_one
      (rerunChance_eq_zero_of_le hK nonneg pos lost (not_lt.mp le)) success)
  have below : lastSuccess g s x + 1 ≤ t := by
    have le : lastSuccess g s x ≤ t - 1 := Finset.sup_le fun i hi => by
      have := late i (by simpa using hi)
      omega
    omega
  have fails (i : (m : Fin T) × Fin (N m)) (hi : i.1.val + 1 = t) : ¬Succeeds g s x i :=
    fun success => by
      have le : i.1.val ≤ lastSuccess g s x :=
        Finset.le_sup (f := fun i : (m : Fin T) × Fin (N m) => (i.1 : ℕ)) (by simpa using success)
      omega
  exact ⟨by omega, fails⟩

open Real in
/-- **Enough reruns.** Let `0 < v < 1` and `0 < δ`, and let the outcome have the values `0` and `1`.
Make `⌈log (1 / δ) / log (1 / (1 - v))⌉` reruns, or more, from each prefix of `1, …, T - 1` tokens.
Name the step after the last prefix with a successful rerun, or step `1` if there is none. This plan
is correct with error probability at most `δ`. -/
theorem isCorrectPlan_lastSuccess {v δ : ℝ} (hv : 0 < v) (hv' : v < 1) (hδ : 0 < δ)
    (zero_one : ∀ h, g h = 0 ∨ g h = 1)
    (enough : ∀ m : Fin T, 0 < m.val → ⌈log (1 / δ) / log (1 / (1 - v))⌉₊ ≤ N m) :
    IsCorrectPlan g s v δ fun x : Reruns V N => PMF.pure (lastSuccess g s x + 1) := by
  intro K hK pos t ht lost chance
  have le : t ≤ T := le_of_lost hv lost chance
  refine le_trans (sub_le_sub_left ?_ 1) (one_sub_le_nameChance hK
    (B := {x | 1 < t ∧ ∀ i, i.1.val + 1 = t → ¬Succeeds g s x i})
    fun x occurs wrong => wrong_name hK zero_one pos ht lost occurs wrong)
  rcases (Nat.succ_le_of_lt ht).eq_or_lt with one | two
  · have none : {x : Reruns V N | 1 < t ∧ ∀ i, i.1.val + 1 = t → ¬Succeeds g s x i} = ∅ := by
      ext x
      simp [← one]
    rw [none]
    simpa [eventMass_def] using hδ.le
  -- the last prefix before the point of no return
  let m : Fin T := ⟨t - 1, by omega⟩
  have eq : {x : Reruns V N | 1 < t ∧ ∀ i, i.1.val + 1 = t → ¬Succeeds g s x i} =
      {x | ∀ i, i.1 = m → ¬Succeeds g s x i} := by
    ext x
    have same (i : (m : Fin T) × Fin (N m)) : i.1.val + 1 = t ↔ i.1 = m := by
      rw [Fin.ext_iff]
      change _ ↔ i.1.val = t - 1
      omega
    simp [same, show 1 < t from two]
  rw [eq]
  refine (eventMass_all_fail_le hK zero_one m (chance _ (Nat.sub_lt ht one_pos))).trans ?_
  simpa using mul_pow_le zero_le_one hv hv' hδ (enough m (Nat.sub_pos_of_lt two))

end Plans

/-! ### Bisection -/

section Bisection

/-- Bisection for a number among the `n` numbers from `lo` on. It asks whether the number is at most
the last one of the first half, and continues with one of the two halves. -/
def bisect (n lo : ℕ) : QueryTree ℕ Bool ℕ :=
  if h : n ≤ 1 then .done lo
  else .ask (lo + n / 2 - 1) fun yes =>
    if yes then bisect (n / 2) lo else bisect (n - n / 2) (lo + n / 2)
termination_by n
decreasing_by all_goals omega

/-- If every answer is exact and the number `t` is one of the `n` numbers from `lo` on, then
bisection returns `t`. -/
theorem run_bisect {oracle : ℕ → Bool} {t : ℕ} (exact_answers : ∀ m, oracle m = decide (t ≤ m))
    {n lo : ℕ} (lower : lo ≤ t) (upper : t < lo + n) : (bisect n lo).run oracle = t := by
  induction n using Nat.strong_induction_on generalizing lo with
  | ind n ih =>
    rw [bisect]
    split_ifs with small
    · rw [QueryTree.run_done]
      omega
    · rw [QueryTree.run_ask, exact_answers]
      by_cases le : t ≤ lo + n / 2 - 1
      · simp only [le, decide_true, ite_true]
        exact ih _ (by omega) lower (by omega)
      · simp only [le, decide_false, Bool.false_eq_true, ite_false]
        exact ih _ (by omega) (by omega) (by omega)

/-- Whatever the answers are, bisection among `n` numbers asks at most `⌈log₂ n⌉` questions. -/
theorem depth_bisect_le (oracle : ℕ → Bool) (n lo : ℕ) :
    (bisect n lo).depth oracle ≤ Nat.clog 2 n := by
  induction n using Nat.strong_induction_on generalizing lo with
  | ind n ih =>
    rw [bisect]
    split_ifs with small
    · simp [QueryTree.depth]
    · have half : Nat.clog 2 n = Nat.clog 2 (n - n / 2) + 1 := by
        rw [Nat.clog_of_two_le one_lt_two (by omega), show (n + 2 - 1) / 2 = n - n / 2 by omega]
      rw [half, QueryTree.depth, QueryTree.queries_ask, List.length_cons]
      refine Nat.succ_le_succ ?_
      cases oracle (lo + n / 2 - 1)
      · exact ih (n - n / 2) (by omega) (lo + n / 2)
      · exact (ih (n / 2) (by omega) lo).trans (Nat.clog_mono_right 2 (by omega))

open Classical in
/-- The exact answer about the prefix of `m` tokens: `true` if reruns from this prefix have the
expected outcome zero. -/
noncomputable def isLost {V : Type u} [Fintype V] {T : ℕ} (K : TokenKernel V) (g : List V → ℝ)
    (s : Fin T → V) (m : ℕ) : Bool :=
  decide (rerunChance K g s m = 0)

variable {V : Type u} [Fintype V] {T : ℕ} {K : TokenKernel V} {g : List V → ℝ} {s : Fin T → V}

/-- The exact answer about the prefix of `m` tokens says whether `m` has reached the point of no
return. -/
private theorem isLost_eq (hK : IsRowStochastic K) (nonneg : ∀ h, 0 ≤ g h)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) {t : ℕ}
    (least : IsLeast {m | rerunChance K g s m = 0} t) (m : ℕ) :
    isLost K g s m = decide (t ≤ m) :=
  decide_eq_decide.mpr ⟨fun lost => least.2 lost,
    fun le => rerunChance_eq_zero_of_le hK nonneg pos least.1 le⟩

open Classical in
/-- The answer that reruns give to the question about the prefix of `m` tokens: `true` if no rerun
from this prefix succeeded. -/
noncomputable def allFailed (g : List V → ℝ) (s : Fin T → V) {N : Fin T → ℕ} (x : Reruns V N)
    (m : ℕ) : Bool :=
  decide (∀ i : (m : Fin T) × Fin (N m), i.1.val = m → ¬Succeeds g s x i)

open Real in
/-- **Bisection with reruns.** Let `0 < v < 1` and `0 < δ`, and let the outcome have the values `0`
and `1`. Bisect among `1, …, T`, and answer every question by `k` reruns from its prefix: the run is
lost if all of them fail. Let `k` be at least `⌈log (⌈log₂ T⌉ / δ) / log (1 / (1 - v))⌉`. Then this
plan is correct with error probability at most `δ`, and it asks at most `⌈log₂ T⌉` questions. The
data `x` hold `k` reruns from every prefix, but a question looks only at the `k` reruns from its own
prefix. So `k ⌈log₂ T⌉` reruns are enough. -/
theorem isCorrectPlan_bisect {v δ : ℝ} (hv : 0 < v) (hv' : v < 1) (hδ : 0 < δ)
    (zero_one : ∀ h, g h = 0 ∨ g h = 1) {k : ℕ}
    (enough : ⌈log (Nat.clog 2 T / δ) / log (1 / (1 - v))⌉₊ ≤ k) :
    IsCorrectPlan g s v δ (fun x : Reruns V fun _ : Fin T => k =>
        PMF.pure ((bisect T 1).run (allFailed g s x))) ∧
      ∀ x : Reruns V fun _ : Fin T => k,
        (bisect T 1).depth (allFailed g s x) ≤ Nat.clog 2 T := by
  classical
  refine ⟨?_, fun x => depth_bisect_le _ _ _⟩
  intro K hK pos t ht lost chance
  have nonneg (h : List V) : 0 ≤ g h := by rcases zero_one h with h | h <;> simp [h]
  have le : t ≤ T := le_of_lost hv lost chance
  have least : IsLeast {m | rerunChance K g s m = 0} t := ⟨lost, fun m zero => by
    by_contra lt
    exact absurd (chance m (not_le.mp lt)) (not_le.mpr (zero.trans_lt hv))⟩
  have exact_answers := isLost_eq hK nonneg pos least
  -- the questions that exact answers lead to, before the point of no return
  let Q : Finset (Fin T) := {m | m.val ∈ (bisect T 1).queries (isLost K g s) ∧ m.val < t}
  refine le_trans (sub_le_sub_left ?_ 1) (one_sub_le_nameChance hK
    (B := ⋃ m ∈ Q, {x | ∀ i, i.1 = m → ¬Succeeds g s x i}) fun x occurs wrong => ?_)
  · have size : #Q ≤ Nat.clog 2 T := by
      refine le_trans ?_ (depth_bisect_le (isLost K g s) T 1)
      refine le_trans ?_ ((bisect T 1).queries (isLost K g s)).toFinset_card_le
      refine (Finset.card_map Fin.valEmbedding).symm.trans_le (Finset.card_le_card fun m hm => ?_)
      obtain ⟨m', hm', rfl⟩ := Finset.mem_map.mp hm
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hm').2.1
    calc eventMass (rerunLaw K s fun _ => k) (⋃ m ∈ Q, {x | ∀ i, i.1 = m → ¬Succeeds g s x i})
        ≤ ∑ m ∈ Q, eventMass (rerunLaw K s fun _ => k) {x | ∀ i, i.1 = m → ¬Succeeds g s x i} :=
          eventMass_biUnion_le (isProbVec_rerunLaw hK).nonneg Q _
      _ ≤ ∑ _m ∈ Q, (1 - v) ^ k := Finset.sum_le_sum fun m hm =>
          eventMass_all_fail_le hK zero_one m (chance m (Finset.mem_filter.mp hm).2.2)
      _ = #Q * (1 - v) ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Nat.clog 2 T * (1 - v) ^ k := by
          have : 0 ≤ 1 - v := by linarith
          gcongr
      _ ≤ δ := mul_pow_le (Nat.cast_nonneg _) hv hv' hδ enough
  · by_contra good
    refine wrong (Eq.trans ?_ (run_bisect (n := T) (lo := 1) exact_answers ht (by omega)))
    refine (QueryTree.run_congr _ _ _ fun m asked => ?_).symm
    rw [exact_answers]
    by_cases before : m < t
    · have hm : (⟨m, before.trans_le le⟩ : Fin T) ∈ Q := by simp [Q, asked, before]
      simp only [mem_iUnion, not_exists] at good
      have some_success := good _ hm
      rw [decide_eq_false (not_le.mpr before), eq_comm, allFailed, decide_eq_false_iff_not]
      intro all
      exact some_success fun i hi => all i (congrArg Fin.val hi)
    · rw [decide_eq_true (not_lt.mp before), eq_comm, allFailed, decide_eq_true_eq]
      intro i hi success
      exact occurs (rerunLaw_eq_zero hK zero_one (rerunChance_eq_zero_of_le hK nonneg pos lost
        (hi ▸ not_lt.mp before)) success)

end Bisection

/-! ### Agents that are hard to tell apart -/

/-- Three tokens: wait, lose, or win. -/
inductive WaitToken
  | wait
  | lose
  | win
  deriving DecidableEq

open WaitToken

instance : Fintype WaitToken where
  elems := {wait, lose, win}
  complete c := by cases c <;> simp

private theorem sum_waitToken (p : WaitToken → ℝ) : ∑ c, p c = p wait + (p lose + p win) := by
  have univ_eq : (Finset.univ : Finset WaitToken) = {wait, lose, win} := rfl
  rw [univ_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]

/-- An agent that can win only at one of its first `t` steps. As long as it has only waited, it wins
with probability `v` at each of the first `t` steps and with probability `0` later, it waits with
probability `ε`, and otherwise it loses. After it has won or lost it repeats this token. -/
noncomputable def waitKernel (v ε : ℝ) (t : ℕ) : TokenKernel WaitToken := fun h =>
  match h.getLast? with
  | some lose => Pi.single lose 1
  | some win => Pi.single win 1
  | _ => fun
    | wait => ε
    | win => if h.length < t then v else 0
    | lose => 1 - ε - if h.length < t then v else 0

/-- The run that waits at all `T` steps. -/
def waitRun (T : ℕ) : Fin T → WaitToken := fun _ => wait

section WaitAgents

variable {v ε : ℝ} {t T : ℕ}

private theorem waitKernel_append {c : WaitToken} (hc : c ≠ wait) (h : List WaitToken) :
    waitKernel v ε t (h ++ [c]) = Pi.single c 1 := by
  cases c <;> simp_all [waitKernel]

private theorem waitKernel_replicate (m : ℕ) :
    waitKernel v ε t (List.replicate m wait) = fun
      | wait => ε
      | win => if m < t then v else 0
      | lose => 1 - ε - if m < t then v else 0 := by
  have last : (List.replicate m wait).getLast? = none ∨
      (List.replicate m wait).getLast? = some wait := by
    cases m <;> simp [List.getLast?_replicate]
  rcases last with last | last <;> simp [waitKernel, last]

/-- The agent has a probability vector after every history. -/
theorem isRowStochastic_waitKernel (hv : 0 ≤ v) (hε : 0 ≤ ε) (le : v + ε ≤ 1) :
    IsRowStochastic (waitKernel v ε t) := by
  intro h
  unfold waitKernel
  split
  · exact Basic.Decision.isProbVec_single _
  · exact Basic.Decision.isProbVec_single _
  · have chance : 0 ≤ (if h.length < t then v else 0) ∧ (if h.length < t then v else 0) ≤ v := by
      split_ifs
      · exact ⟨hv, le_rfl⟩
      · exact ⟨le_rfl, hv⟩
    refine ⟨fun c => ?_, ?_⟩
    · cases c
      · exact hε
      · exact (by linarith : 0 ≤ 1 - ε - if h.length < t then v else 0)
      · exact chance.1
    · rw [sum_waitToken]
      ring

/-- After it has won or lost, the outcome is settled. -/
private theorem value_waitKernel_append {c : WaitToken} (hc : c ≠ wait) (n : ℕ)
    (h : List WaitToken) :
    value (waitKernel v ε t) (lastIs win) n (h ++ [c]) = if c = win then 1 else 0 := by
  induction n generalizing h with
  | zero => rw [value_at_end, lastIs_append]
  | succ n ih =>
    rw [value_one_step, waitKernel_append hc, Finset.sum_eq_single c]
    · rw [Pi.single_eq_same, one_mul, ih]
    · intro b _ ne
      rw [Pi.single_eq_of_ne ne, zero_mul]
    · simp

/-- The chance of winning after `m` waits. -/
private theorem value_waitKernel_succ (n m : ℕ) :
    value (waitKernel v ε t) (lastIs win) (n + 1) (List.replicate m wait) =
      ε * value (waitKernel v ε t) (lastIs win) n (List.replicate (m + 1) wait) +
        if m < t then v else 0 := by
  rw [value_one_step, sum_waitToken, value_waitKernel_append (c := lose) (by decide),
    value_waitKernel_append (c := win) (by decide), waitKernel_replicate, ← List.replicate_succ']
  simp

private theorem take_waitRun {m : ℕ} (le : m ≤ T) :
    (List.ofFn (waitRun T)).take m = List.replicate m wait := by
  change (List.ofFn fun _ : Fin T => wait).take m = _
  rw [List.ofFn_const, List.take_replicate, min_eq_left le]

/-- After `t` or more waits the agent cannot win. -/
theorem rerunChance_waitRun_eq_zero {m : ℕ} (le : t ≤ m) :
    rerunChance (waitKernel v ε t) (lastIs win) (waitRun T) m = 0 := by
  have none (n m : ℕ) (le : t ≤ m) :
      value (waitKernel v ε t) (lastIs win) n (List.replicate m wait) = 0 := by
    induction n generalizing m with
    | zero =>
      rw [value_at_end]
      cases m <;> simp [lastIs, List.getLast?_replicate]
    | succ n ih => rw [value_waitKernel_succ, ih (m + 1) (by omega), ite_eq_right (by omega)]; simp
  rcases le_total m T with le' | le'
  · rw [rerunChance, take_waitRun le', none _ _ le]
  · rw [rerunChance_of_le le']
    change lastIs win (List.ofFn fun _ : Fin T => wait) = 0
    rw [List.ofFn_const]
    cases T <;> simp [lastIs, List.getLast?_replicate]

/-- After fewer than `t` waits, and with a step left, the agent wins with probability at least
`v`. -/
theorem le_rerunChance_waitRun (hv : 0 ≤ v) (hε : 0 ≤ ε) (le : v + ε ≤ 1) {m : ℕ} (lt : m < t)
    (lt' : m < T) : v ≤ rerunChance (waitKernel v ε t) (lastIs win) (waitRun T) m := by
  obtain ⟨n, hn⟩ : ∃ n, T - m = n + 1 := ⟨T - m - 1, by omega⟩
  rw [rerunChance, take_waitRun lt'.le, hn, value_waitKernel_succ, ite_eq_left lt]
  refine le_add_of_nonneg_left (mul_nonneg hε (Finset.sum_nonneg fun y _ => mul_nonneg
    (traceMass_nonneg _ (fun h => (isRowStochastic_waitKernel hv hε le h).nonneg) _ _ y)
    (lastIs_mem_Icc _ _).1))

/-- The run that waits at all steps has positive probability if `ε` is positive. -/
theorem waitRun_pos (hε : 0 < ε) (r : Fin T) :
    0 < waitKernel v ε t (before [] (waitRun T) r) (waitRun T r) := by
  have eq : before [] (waitRun T) r = List.replicate r wait := by
    rw [← take_waitRun r.isLt.le]
    exact List.nil_append _
  rw [eq, waitKernel_replicate]
  exact hε

/-- All agents continue in the same way after they have won or lost. -/
private theorem traceMass_waitKernel_append {c : WaitToken} (hc : c ≠ wait) (t t' n : ℕ)
    (h : List WaitToken) (y : Fin n → WaitToken) :
    traceMass (waitKernel v ε t) (h ++ [c]) n y = traceMass (waitKernel v ε t') (h ++ [c]) n y := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [traceMass_succ, traceMass_succ, waitKernel_append hc, waitKernel_append hc]
    by_cases eq : y 0 = c
    · rw [eq, ih]
    · rw [Pi.single_eq_of_ne eq, zero_mul, zero_mul]

/-- One rerun from the prefix of `m` tokens, for the agents with `ε = 0` and the points of no return
`j` and `j + 1`. The two laws agree if `m ≠ j`. If `m = j`, every outcome of the rerun has at least
`1 - v` times the probability for the second agent that it has for the first. -/
private theorem traceMass_waitKernel_le (hv : 0 ≤ v) (hv' : v ≤ 1) (j m : ℕ) {k : ℕ} (hk : 0 < k)
    (y : Fin k → WaitToken) :
    (if m = j then 1 - v else 1) *
        traceMass (waitKernel v 0 j) (List.replicate m wait) k y ≤
      traceMass (waitKernel v 0 (j + 1)) (List.replicate m wait) k y := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have after (h : List WaitToken) : 0 ≤ traceMass (waitKernel v 0 (j + 1)) h n (Fin.tail y) :=
    traceMass_nonneg _ (fun h => (isRowStochastic_waitKernel hv le_rfl (by linarith) h).nonneg)
      _ _ _
  rw [traceMass_succ, traceMass_succ]
  cases first : y 0
  · simp [waitKernel_replicate]
  · rw [traceMass_waitKernel_append (by decide) j (j + 1), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (after _)
    simp only [waitKernel_replicate]
    rcases lt_trichotomy m j with lt | eq | gt
    · simp [lt, lt.ne, lt.trans j.lt_succ_self]
    · simp [eq]
    · simp [gt.ne', gt.not_gt, show ¬m < j + 1 by omega]
  · rw [traceMass_waitKernel_append (by decide) j (j + 1), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (after _)
    simp only [waitKernel_replicate]
    rcases lt_trichotomy m j with lt | eq | gt
    · simp [lt, lt.ne, lt.trans j.lt_succ_self]
    · simpa [eq] using hv
    · simp [gt.ne', gt.not_gt, show ¬m < j + 1 by omega]

/-- All reruns of a plan, for the same two agents. -/
private theorem rerunLaw_waitKernel_le (hv : 0 ≤ v) (hv' : v ≤ 1) {N : Fin T → ℕ} (j : Fin T)
    (x : Reruns WaitToken N) :
    (1 - v) ^ N j * rerunLaw (waitKernel v 0 j) (waitRun T) N x ≤
      rerunLaw (waitKernel v 0 (j + 1)) (waitRun T) N x := by
  have power : (1 - v) ^ N j =
      ∏ i : (m : Fin T) × Fin (N m), if i.1.val = j.val then 1 - v else 1 := by
    rw [Fintype.prod_sigma, Finset.prod_eq_single j]
    · simp
    · intro m _ ne
      simp [Fin.val_ne_of_ne ne]
    · simp
  rw [power, rerunLaw, rerunLaw, tensor, tensor, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg ?_ ?_) fun i _ => ?_
  · split_ifs
    · linarith
    · exact zero_le_one
  · exact traceMass_nonneg _
      (fun h => (isRowStochastic_waitKernel hv le_rfl (by linarith) h).nonneg) _ _ _
  · rw [take_waitRun i.1.isLt.le]
    exact traceMass_waitKernel_le hv hv' j i.1 (Nat.sub_pos_of_lt i.1.isLt) _

private theorem continuous_waitKernel (v : ℝ) (t : ℕ) (h : List WaitToken) (c : WaitToken) :
    Continuous fun ε => waitKernel v ε t h c := by
  have waiting : Continuous fun ε : ℝ => (match c with
      | wait => ε
      | win => if h.length < t then v else 0
      | lose => 1 - ε - if h.length < t then v else 0 : ℝ) := by
    cases c
    · exact continuous_id
    · exact (continuous_const.sub continuous_id).sub continuous_const
    · exact continuous_const
  unfold waitKernel
  rcases h.getLast? with _ | _ | _ | _
  · exact waiting
  · exact waiting
  · exact continuous_const
  · exact continuous_const

private theorem continuous_nameChance (v : ℝ) (t t' : ℕ) {N : Fin T → ℕ}
    (answer : Reruns WaitToken N → PMF ℕ) :
    Continuous fun ε => nameChance (waitKernel v ε t) (waitRun T) answer t' := by
  have trace (h : List WaitToken) (n : ℕ) (y : Fin n → WaitToken) :
      Continuous fun ε => traceMass (waitKernel v ε t) h n y := by
    induction n generalizing h with
    | zero => exact continuous_const
    | succ n ih => exact (continuous_waitKernel v t h _).mul (ih _ _)
  exact continuous_finsetSum _ fun x _ =>
    (continuous_finsetProd _ fun i _ => trace _ _ _).mul continuous_const

end WaitAgents

/-! ### The number of reruns that a plan needs -/

section Needed

private theorem toReal_add_toReal_le_one (p : PMF ℕ) {a b : ℕ} (ne : a ≠ b) :
    (p a).toReal + (p b).toReal ≤ 1 := by
  rw [← ENNReal.toReal_add (p.apply_ne_top a) (p.apply_ne_top b), ← ENNReal.toReal_one]
  refine ENNReal.toReal_mono ENNReal.one_ne_top ?_
  rw [← p.tsum_coe, ← Finset.sum_pair ne]
  exact sum_le_tsum _

open Real Filter Topology in
/-- **Needed reruns.** Let `0 < v < 1` and `0 < δ < 1`. A plan for the run that waits at all `T`
steps is correct with error probability at most `δ`. Then it makes at least
`log ((1 - δ) / δ) / log (1 / (1 - v))` reruns from each prefix of `1, …, T - 1` tokens. -/
theorem le_reruns_of_isCorrectPlan {v δ : ℝ} (hv : 0 < v) (hv' : v < 1) (hδ : 0 < δ) (hδ' : δ < 1)
    {T : ℕ} {N : Fin T → ℕ} {answer : Reruns WaitToken N → PMF ℕ}
    (correct : IsCorrectPlan (lastIs win) (waitRun T) v δ answer) (m : Fin T) (hm : 0 < m.val) :
    log ((1 - δ) / δ) / log (1 / (1 - v)) ≤ N m := by
  -- the plan is right for all small `ε`, and so for `ε = 0`
  have limit (t : ℕ) (ht : 0 < t) (le : t ≤ T) :
      1 - δ ≤ nameChance (waitKernel v 0 t) (waitRun T) answer t := by
    have tends : Tendsto (fun ε => nameChance (waitKernel v ε t) (waitRun T) answer t) (𝓝[>] 0)
        (𝓝 (nameChance (waitKernel v 0 t) (waitRun T) answer t)) :=
      ((continuous_nameChance v t t answer).tendsto 0).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto tends ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hv')] with ε hε
    have sum : v + ε ≤ 1 := by linarith [hε.2]
    exact correct _ (isRowStochastic_waitKernel hv.le hε.1.le sum) (waitRun_pos hε.1) t ht
      (rerunChance_waitRun_eq_zero le_rfl) fun m lt =>
        le_rerunChance_waitRun hv.le hε.1.le sum lt (lt.trans_le le)
  have first := limit m hm m.isLt.le
  have second := limit (m + 1) (Nat.succ_pos _) m.isLt
  have law := isProbVec_rerunLaw (s := waitRun T) (N := N)
    (isRowStochastic_waitKernel (t := m + 1) hv.le le_rfl (by linarith : v + 0 ≤ 1))
  -- for the second agent the plan rarely names the point of the first agent
  have rare : nameChance (waitKernel v 0 (m + 1)) (waitRun T) answer m ≤ δ := by
    have both : nameChance (waitKernel v 0 (m + 1)) (waitRun T) answer m +
        nameChance (waitKernel v 0 (m + 1)) (waitRun T) answer (m + 1) ≤ 1 := by
      rw [nameChance, nameChance, ← Finset.sum_add_distrib, ← law.sum_eq_one]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← mul_add]
      exact mul_le_of_le_one_right (law.nonneg x)
        (toReal_add_toReal_le_one _ (Nat.succ_ne_self _).symm)
    linarith
  have compare : (1 - v) ^ N m * nameChance (waitKernel v 0 m) (waitRun T) answer m ≤
      nameChance (waitKernel v 0 (m + 1)) (waitRun T) answer m := by
    rw [nameChance, nameChance, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (rerunLaw_waitKernel_le hv.le hv'.le m x) ENNReal.toReal_nonneg
  have q_pos : 0 < 1 - v := sub_pos.mpr hv'
  have power : 0 < (1 - v) ^ N m := pow_pos q_pos _
  have key : (1 - v) ^ N m * (1 - δ) ≤ δ :=
    (mul_le_mul_of_nonneg_left first power.le).trans (compare.trans rare)
  have odds : 0 < (1 - δ) / δ := div_pos (sub_pos.mpr hδ') hδ
  rw [div_le_iff₀ (log_pos (one_lt_one_div q_pos (by linarith))), ← log_pow,
    log_le_log_iff odds (by positivity), one_div, inv_pow, div_le_iff₀ hδ, ← div_eq_inv_mul,
    le_div_iff₀ power, mul_comm]
  exact key

end Needed

end WhichStep.Replay
