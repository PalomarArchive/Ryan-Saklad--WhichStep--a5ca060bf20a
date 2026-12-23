module

public import WhichStep.Basic.Coupling

/-! # The least and the greatest mean under laws below a bound -/

@[expose] public section

section

/-! ## Moment bounds for capped posterior rows -/

namespace WhichStep.Basic.Bounds

universe u

/-- Probability laws with likelihood ratio relative to `q` at most
`1/α`, written also for atoms of zero nominal probability. -/
def rowEnvelope {V : Type*} [Fintype V] (q : V → ℝ) (α : ℝ) : Set (V → ℝ) :=
  {r | (∀ a, 0 ≤ r a ∧ r a ≤ q a / α) ∧ ∑ a, r a = 1}

/-- The least mean of `z` over the laws with likelihood ratio relative to `q` at most `1/α`:
the mean over the lowest part of `q` of mass `α` (lower CVaR). -/
noncomputable def lowerTail {V : Type*} [Fintype V] (q : V → ℝ) (α : ℝ) (z : V → ℝ) : ℝ :=
  sInf ((fun r => ∑ a, r a * z a) '' rowEnvelope q α)

/-- The greatest mean of `z` over the laws with likelihood ratio relative to `q` at most `1/α`:
the mean over the highest part of `q` of mass `α` (upper CVaR). -/
noncomputable def upperTail {V : Type*} [Fintype V] (q : V → ℝ) (α : ℝ) (z : V → ℝ) : ℝ :=
  sSup ((fun r => ∑ a, r a * z a) '' rowEnvelope q α)

end WhichStep.Basic.Bounds

end

section

/-! ## Lower and upper tails of an event under a posterior cap

For a probability row `q`, a cap `1/α` on the posterior ratio and an event `B`, the
expected indicator of `B` over the capped row envelope `rowEnvelope q α` ranges exactly
over `[max 0 (1 - (1 - q B)/α), min 1 (q B/α)]` (`HardEdit.indicator_cvar`, whose set
of event masses is the image of the envelope: `indicator_image_rowEnvelope`). So the
conditional-value-at-risk tails `lowerTail` and `upperTail` of an event indicator have
these closed forms (`lowerTail_indicator`, `upperTail_indicator`), which is the
one-step case of the nested recursion `nested_lower_succ`, `nested_upper_succ` for events.
-/

namespace WhichStep.Basic.Bounds

open Probability (IsProbVec)

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem sum_mul_indicator (r : V → ℝ) (B : Finset V) :
    ∑ a, r a * (if a ∈ B then 1 else 0) = ∑ s ∈ B, r s := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- The event masses of the capped row envelope are the set of `indicator_cvar`. -/
theorem indicator_image_rowEnvelope (q : V → ℝ) (α : ℝ) (B : Finset V) :
    (fun r => ∑ a, r a * (if a ∈ B then 1 else 0)) '' rowEnvelope q α =
      {v | ∃ r : V → ℝ, ((∀ s, 0 ≤ r s ∧ r s ≤ q s / α) ∧ ∑ s, r s = 1) ∧
        ∑ s ∈ B, r s = v} := by
  ext v
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, hr, (sum_mul_indicator r B).symm⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, hr, sum_mul_indicator r B⟩

/-- The lower tail of an event indicator under the cap `1/α` is
`max 0 (1 - (1 - q B)/α)`. -/
theorem lowerTail_indicator {q : V → ℝ} (hq : IsProbVec q) {α : ℝ} (ha : 0 < α)
    (ha1 : α ≤ 1) (B : Finset V) :
    lowerTail q α (fun a => if a ∈ B then 1 else 0) = max 0 (1 - (1 - ∑ s ∈ B, q s) / α) := by
  have h := Coupling.HardEdit.indicator_cvar hq ha ha1 B
  rw [lowerTail, indicator_image_rowEnvelope]
  exact h.2.2.1

/-- The upper tail of an event indicator under the cap `1/α` is `min 1 (q B/α)`. -/
theorem upperTail_indicator {q : V → ℝ} (hq : IsProbVec q) {α : ℝ} (ha : 0 < α)
    (ha1 : α ≤ 1) (B : Finset V) :
    upperTail q α (fun a => if a ∈ B then 1 else 0) = min 1 ((∑ s ∈ B, q s) / α) := by
  have h := Coupling.HardEdit.indicator_cvar hq ha ha1 B
  rw [upperTail, indicator_image_rowEnvelope]
  exact h.2.2.2

end WhichStep.Basic.Bounds

end

section

/-! ## Backward induction on finite prefix trees

A policy chooses a feasible law for every prefix and remaining horizon.
The backward recursion gives the minimum and maximum expected terminal values.
-/

namespace WhichStep.Basic.Bounds

open Probability (IsProbVec)
open Set

variable {S A : Type*} [Fintype A]

structure PolicyMachine (S A : Type*) [Fintype A] where
  advance : S → A → S
  choices : S → Set (A → ℝ)
  available : ∀ s, (choices s).Nonempty
  compact : ∀ s, IsCompact (choices s)
  law : ∀ s {k}, k ∈ choices s → IsProbVec k

namespace PolicyMachine

theorem nonneg (M : PolicyMachine S A) : ∀ s {k}, k ∈ M.choices s → ∀ a, 0 ≤ k a :=
  fun s _ hk => (M.law s hk).nonneg

variable (M : PolicyMachine S A)

/-- Policies have a coordinate for every number of steps remaining and
every paired prefix. -/
def IsPolicy (J : ℕ → S → A → ℝ) : Prop := ∀ n s, J n s ∈ M.choices s

def expected (J : ℕ → S → A → ℝ) (cost : S → ℝ) : ℕ → S → ℝ
  | 0, s => cost s
  | n+1, s => ∑ a, J n s a * expected J cost n (M.advance s a)

def pathMass (J : ℕ → S → A → ℝ) (s : S) : (n : ℕ) → (Fin n → A) → ℝ
  | 0, _ => 1
  | n+1, a => J n s (a 0) * pathMass J (M.advance s (a 0)) n (Fin.tail a)

def terminal (s : S) : (n : ℕ) → (Fin n → A) → S
  | 0, _ => s
  | n+1, a => terminal (M.advance s (a 0)) n (Fin.tail a)

theorem expected_eq_path_sum (J : ℕ → S → A → ℝ) (cost : S → ℝ) (n : ℕ) (s : S) :
    M.expected J cost n s =
      ∑ a : Fin n → A, M.pathMass J s n a * cost (M.terminal s n a) := by
  induction n generalizing s with
  | zero => simp [expected, pathMass, terminal]
  | succ n ih =>
      rw [← (Fin.consEquiv (fun _ : Fin (n+1) => A)).sum_comp, Fintype.sum_prod_type]
      simp [Fin.consEquiv, expected, pathMass, terminal, ih, Finset.mul_sum, mul_assoc]

/-- The backward-induction value: the terminal cost at horizon zero, and
otherwise the infimum over feasible one-step laws of the expected value one
step later. It is written as an infimum before showing that every one-step
minimum is attained. -/
noncomputable def bellman (cost : S → ℝ) : ℕ → S → ℝ
  | 0, s => cost s
  | n+1, s => sInf ((fun k : A → ℝ => ∑ a, k a * bellman cost n (M.advance s a)) '' M.choices s)

theorem bellman_step (cost : S → ℝ) (n : ℕ) (s : S) :
    IsLeast ((fun k : A → ℝ => ∑ a, k a * M.bellman cost n (M.advance s a)) '' M.choices s)
      (M.bellman cost (n+1) s) := by
  let f (k : A → ℝ) := ∑ a, k a * M.bellman cost n (M.advance s a)
  have cont : Continuous f := by unfold f; fun_prop
  obtain ⟨k, hk, least⟩ := (M.compact s).exists_isMinOn (M.available s) cont.continuousOn
  have best : IsLeast (f '' M.choices s) (f k) :=
    ⟨⟨k, hk, rfl⟩, fun _ ⟨j, hj, eq⟩ => eq ▸ least hj⟩
  change IsLeast (f '' M.choices s) (sInf (f '' M.choices s))
  rw [best.csInf_eq]
  exact best

theorem bellman_le (cost : S → ℝ) {J : ℕ → S → A → ℝ} (valid : M.IsPolicy J)
    (n : ℕ) (s : S) : M.bellman cost n s ≤ M.expected J cost n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      calc
        _ ≤ ∑ a, J n s a * M.bellman cost n (M.advance s a) :=
          (M.bellman_step cost n s).2 ⟨J n s, valid n s, rfl⟩
        _ ≤ _ := Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (ih _) (M.nonneg s (valid n s) a)

theorem bellman_attains (cost : S → ℝ) :
    ∃ J, M.IsPolicy J ∧ ∀ n s, M.expected J cost n s = M.bellman cost n s := by
  classical
  have pick (n : ℕ) (s : S) :
      ∃ k ∈ M.choices s, (∑ a, k a * M.bellman cost n (M.advance s a)) =
        M.bellman cost (n+1) s := (M.bellman_step cost n s).1
  choose J valid own using pick
  refine ⟨J, valid, ?_⟩
  intro n s
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simpa only [expected, ih] using own n s

theorem bellman_minimum (cost : S → ℝ) (n : ℕ) (s : S) :
    IsLeast {v | ∃ J, M.IsPolicy J ∧ M.expected J cost n s = v} (M.bellman cost n s) := by
  obtain ⟨J, valid, attain⟩ := M.bellman_attains cost
  exact ⟨⟨J, valid, attain n s⟩, fun _ ⟨K, validK, eq⟩ =>
    eq ▸ M.bellman_le cost validK n s⟩

theorem expected_neg (J : ℕ → S → A → ℝ) (cost : S → ℝ) (n : ℕ) (s : S) :
    M.expected J (fun t => -cost t) n s = -M.expected J cost n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [expected, ih, Finset.sum_neg_distrib]

theorem bellman_maximum (cost : S → ℝ) (n : ℕ) (s : S) :
    IsGreatest {v | ∃ J, M.IsPolicy J ∧ M.expected J cost n s = v}
      (-M.bellman (fun t => -cost t) n s) := by
  obtain ⟨J, valid, attain⟩ := M.bellman_attains (fun t => -cost t)
  refine ⟨⟨J, valid, ?_⟩, ?_⟩
  · have h := attain n s
    rw [M.expected_neg] at h
    linarith
  · rintro _ ⟨K, validK, rfl⟩
    have h := M.bellman_le (fun t => -cost t) validK n s
    rw [M.expected_neg] at h
    linarith

end PolicyMachine

end WhichStep.Basic.Bounds

end

section

/-! ## Nested CVaR for rectangular posterior rows

At each prefix `h` the transition law may be any law `r` with `r ≤ q/α` coordinatewise,
where `q = Q.prob h` is the nominal law and `α ∈ (0, 1]` is a level that depends on the
depth (a capped probability simplex). Over all such choices the lowest and highest
conditional expectations of a terminal payoff are the nested recursions that take, at each
prefix, the lower and upper CVaR at level `α` of the continuation values, and the set of
attainable expectations is exactly the interval between them.
-/

open WhichStep.Basic.Probability (IsProbVec)
namespace WhichStep.Basic.Bounds

open Set
open scoped Pointwise

namespace PolicyMachine

variable {S A : Type*} [Fintype A]

/-- Convex local choices and finite horizon give a full interval of
expectations, although the trajectory laws themselves may be nonconvex. -/
theorem expected_range_iff (M : PolicyMachine S A) (convex : ∀ s, Convex ℝ (M.choices s))
    (cost : S → ℝ) (n : ℕ) (s : S) (v : ℝ) :
    (∃ J, M.IsPolicy J ∧ M.expected J cost n s = v) ↔
      v ∈ Icc (M.bellman cost n s) (-M.bellman (fun t => -cost t) n s) := by
  have lo := M.bellman_minimum cost n s
  have hi := M.bellman_maximum cost n s
  constructor
  · intro h
    exact ⟨lo.2 h, hi.2 h⟩
  · intro h
    obtain ⟨J, hJ, reachesLo⟩ := lo.1
    obtain ⟨K, hK, reachesHi⟩ := hi.1
    let mix (θ : ℝ) (k : ℕ) (u : S) (a : A) := (1-θ) * J k u a + θ * K k u a
    have feasible (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) : M.IsPolicy (mix θ) := by
      intro k u
      exact convex u (hJ k u) (hK k u) (sub_nonneg.mpr hθ.2) hθ.1 (sub_add_cancel 1 θ)
    have cont (k : ℕ) (u : S) : Continuous (fun θ : ℝ => M.expected (mix θ) cost k u) := by
      induction k generalizing u with
      | zero => exact continuous_const
      | succ k ih =>
        simp only [expected]
        exact continuous_finsetSum _ fun a _ => (by unfold mix; fun_prop : Continuous fun θ =>
          mix θ k u a).mul (ih (M.advance u a))
    have mix_zero : mix 0 = J := by funext k u a; simp [mix]
    have mix_one : mix 1 = K := by funext k u a; simp [mix]
    have atZero : M.expected (mix 0) cost n s = M.bellman cost n s := mix_zero ▸ reachesLo
    have atOne : M.expected (mix 1) cost n s = -M.bellman (fun t => -cost t) n s :=
      mix_one ▸ reachesHi
    have between : v ∈ Icc (M.expected (mix 0) cost n s) (M.expected (mix 1) cost n s) := by
      rwa [atZero, atOne]
    obtain ⟨θ, hθ, eq⟩ :=
      intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) (cont n s).continuousOn between
    exact ⟨mix θ, feasible θ hθ, eq⟩

end PolicyMachine

section Envelope

variable {V : Type*} [Fintype V]

theorem nominal_mem_envelope (q : V → ℝ) (nn : IsProbVec q)
    {α : ℝ} (positive : 0 < α) (one : α ≤ 1) : q ∈ rowEnvelope q α := by
  obtain ⟨nn, norm⟩ := nn
  refine ⟨fun a => ⟨nn a, (le_div_iff₀ positive).mpr ?_⟩, norm⟩
  simpa using mul_le_mul_of_nonneg_left one (nn a)

theorem envelope_compact (q : V → ℝ) (α : ℝ) : IsCompact (rowEnvelope q α) := by
  have eq : rowEnvelope q α = Icc (fun _ => 0) (fun a => q a / α) ∩ {r | ∑ a, r a = 1} := by
    ext r
    simp only [rowEnvelope, mem_ofPred_eq, mem_inter_iff, mem_Icc, Pi.le_def]
    exact ⟨fun h => ⟨⟨fun a => (h.1 a).1, fun a => (h.1 a).2⟩, h.2⟩,
      fun h => ⟨fun a => ⟨h.1.1 a, h.1.2 a⟩, h.2⟩⟩
  rw [eq]
  exact isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)

theorem envelope_convex (q : V → ℝ) (α : ℝ) : Convex ℝ (rowEnvelope q α) := by
  intro r hr s hs u v hu hv total
  refine ⟨fun a => ?_, ?_⟩
  · change 0 ≤ u * r a + v * s a ∧ u * r a + v * s a ≤ q a / α
    refine ⟨add_nonneg (mul_nonneg hu (hr.1 a).1) (mul_nonneg hv (hs.1 a).1), ?_⟩
    calc
      _ ≤ u * (q a / α) + v * (q a / α) :=
        add_le_add (mul_le_mul_of_nonneg_left (hr.1 a).2 hu) (mul_le_mul_of_nonneg_left (hs.1 a).2 hv)
      _ = _ := by rw [← add_mul, total, one_mul]
  · change (∑ a, (u * r a + v * s a)) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hr.2, hs.2, mul_one, mul_one, total]

theorem upperTail_eq_neg_lowerTail (q : V → ℝ) (α : ℝ) (z : V → ℝ) :
    upperTail q α z = -lowerTail q α (fun a => -z a) := by
  have img : ((fun r => ∑ a, r a * z a) '' rowEnvelope q α) =
      -((fun r => ∑ a, r a * (-z a)) '' rowEnvelope q α) := by
    ext v
    rw [Set.mem_neg]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r, hr, by simp [mul_neg, Finset.sum_neg_distrib]⟩
    · rintro ⟨r, hr, eq⟩
      refine ⟨r, hr, ?_⟩
      simp [mul_neg, Finset.sum_neg_distrib] at eq
      exact eq
  rw [upperTail, img, Real.sSup_neg, lowerTail]

/-- The posterior prefix tree with a separate propensity at every depth. -/
def envelopeTree (Q : Coupling.HardEdit.Kernels V) (α : ℕ → ℝ) (positive : ∀ t, 0 < α t)
    (one : ∀ t, α t ≤ 1) : PolicyMachine (List V) V where
  advance h a := h ++ [a]
  choices h := rowEnvelope (Q.prob h) (α h.length)
  available h := ⟨Q.prob h, nominal_mem_envelope _ ⟨Q.nonneg h, Q.normalized h⟩
    (positive _) (one _)⟩
  compact h := envelope_compact (Q.prob h) (α h.length)
  law _ _ hk := ⟨fun a => (hk.1 a).1, hk.2⟩

variable (Q : Coupling.HardEdit.Kernels V) (α : ℕ → ℝ) (positive : ∀ t, 0 < α t) (one : ∀ t, α t ≤ 1)

local notation "M" => envelopeTree Q α positive one

theorem nested_lower_succ (cost : List V → ℝ) (n : ℕ) (h : List V) :
    (M).bellman cost (n+1) h = lowerTail (Q.prob h) (α h.length)
      (fun a => (M).bellman cost n (h ++ [a])) := rfl

theorem nested_upper_succ (cost : List V → ℝ) (n : ℕ) (h : List V) :
    -(M).bellman (fun g => -cost g) (n+1) h = upperTail (Q.prob h) (α h.length)
      (fun a => -(M).bellman (fun g => -cost g) n (h ++ [a])) := by
  rw [upperTail_eq_neg_lowerTail, nested_lower_succ Q α positive one (fun g => -cost g) n h]
  simp only [neg_neg]

/-- The exact set of conditional expected terminal payoffs for arbitrary
choices of capped transition laws. -/
theorem nested_range_iff (cost : List V → ℝ) (n : ℕ) (h : List V) (v : ℝ) :
    (∃ J, (M).IsPolicy J ∧ (M).expected J cost n h = v) ↔
      v ∈ Icc ((M).bellman cost n h) (-(M).bellman (fun g => -cost g) n h) :=
  (M).expected_range_iff (fun g => envelope_convex (Q.prob g) (α g.length)) cost n h v

theorem terminal_eq_append (n : ℕ) (h : List V) (y : Fin n → V) :
    (M).terminal h n y = h ++ List.ofFn y := by
  induction n generalizing h with
  | zero => simp [PolicyMachine.terminal]
  | succ n ih =>
    change (M).terminal (h ++ [y 0]) n (Fin.tail y) = _
    rw [ih]
    simp [List.ofFn_succ, List.append_assoc, Fin.tail_def]

end Envelope

end WhichStep.Basic.Bounds

end

section

/-! ## Path masses of the envelope tree as token-kernel trace masses -/

namespace WhichStep.Basic.Bounds

open Sequence (traceMass)

variable {V : Type*} [Fintype V]

/-- A depth-indexed policy on the envelope tree has the trace mass of the history kernel
that reads the remaining depth off the history length. -/
theorem envelopeTree_pathMass_eq_traceMass
    (Q : Coupling.HardEdit.Kernels V) (α : ℕ → ℝ)
    (positive : ∀ t, 0 < α t) (one : ∀ t, α t ≤ 1) (J : ℕ → List V → V → ℝ) (n : ℕ)
    (h : List V) (y : Fin n → V) :
    (envelopeTree Q α positive one).pathMass J h n y =
      traceMass (fun g => J (h.length + n - (g.length + 1)) g) h n y := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    change J n h (y 0) * (envelopeTree Q α positive one).pathMass J (h ++ [y 0]) n (Fin.tail y) =
      J (h.length + (n + 1) - (h.length + 1)) h (y 0) *
        traceMass (fun g => J (h.length + (n + 1) - (g.length + 1)) g) (h ++ [y 0]) n
          (Fin.tail y)
    have len : (h ++ [y 0]).length + n = h.length + (n + 1) := by
      simp only [List.length_append, List.length_singleton]
      omega
    rw [ih, len, show h.length + (n + 1) - (h.length + 1) = n by omega]

end WhichStep.Basic.Bounds

end
