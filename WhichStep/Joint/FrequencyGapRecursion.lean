module

public import Mathlib.Algebra.Order.Star.Real
public import WhichStep.Joint.FrequencyBound
public import WhichStep.Joint.FrequencyGapStatement

/-! # The value of the recursion in the example with many labels

The recursion returns `(p - η) / (1 - η)`, the smallest conditional chance of a one in one trial.

* `Gap.passBound_le_potential`: the bound after a history is at most one if some trial has returned
  a one, at most this chance if the history can still reach the trial of its label, and zero
  otherwise. A deterministic answer has at least the probability of the recorded token, so the
  smallest mean is at most its value.
* `Gap.le_passBound`: change the first bit, and hold all other bits before the trial of the label
  that consists of zeros.
* `Gap.passBound_labelKernel`: the exact value.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability
open Basic.Bounds

namespace Gap

open Frequency

variable {k : ℕ} {e : (Fin k → Bool) ≃ Fin (2 ^ k)} {p η : ℝ}

/-! ### The kernel -/

theorem length_trialStart (b : Fin k → Bool) : (trialStart e b).length = k + 1 + e b := by
  simp only [trialStart, List.length_cons, List.length_append, List.length_ofFn,
    List.length_replicate]
  omega

theorem chance_trial (b : Fin k → Bool) : chanceOfOne e p η (trialStart e b) = p := by
  rw [chanceOfOne, ite_eq_left ⟨b, rfl⟩]

theorem chance_label {h : List Bool} (one : h.head? = some true) (short : h.length ≤ k) :
    chanceOfOne e p η h = 1 - η := by
  have no : ¬ ∃ b, h = trialStart e b := by
    rintro ⟨b, rfl⟩
    rw [length_trialStart] at short
    omega
  rw [chanceOfOne, ite_eq_right no, ite_eq_left ⟨one, short⟩]

theorem chance_other {h : List Bool} (no : ¬ ∃ b, h = trialStart e b)
    (other : ¬ (h.head? = some true ∧ h.length ≤ k)) : chanceOfOne e p η h = η := by
  rw [chanceOfOne, ite_eq_right no, ite_eq_right other]

theorem isRowStochastic_labelKernel (p0 : 0 ≤ p) (p1 : p ≤ 1) (η0 : 0 ≤ η) (η1 : η ≤ 1) :
    IsRowStochastic (labelKernel e p η) := by
  intro h
  apply isProbVec_bernoulliVec <;> unfold chanceOfOne <;> split_ifs <;> linarith

theorem labelKernel_pos (p0 : 0 < p) (p1 : p < 1) (η0 : 0 < η) (η1 : η < 1) (h : List Bool)
    (a : Bool) : 0 < labelKernel e p η h a := by
  cases a
  · rw [labelKernel, bernoulliVec_apply_false]
    unfold chanceOfOne
    split_ifs <;> linarith
  · rw [labelKernel, bernoulliVec_apply_true]
    unfold chanceOfOne
    split_ifs <;> linarith

theorem head_ne_of_zeros (r : Fin (labelSteps k)) :
    (before [] (zeroRun k) r).head? ≠ some true := by
  intro one
  have mem := List.mem_of_mem_head? (Option.mem_def.mpr one)
  rw [before, List.nil_append] at mem
  simpa [zeroRun] using List.mem_of_mem_take mem

/-- After the recorded history every step returns the recorded zero with probability `1 - η`. -/
theorem factual_chance (r : Fin (labelSteps k)) :
    labelKernel e p η (before [] (zeroRun k) r) (zeroRun k r) = 1 - η := by
  have head := head_ne_of_zeros r
  rw [labelKernel, chance_other, zeroRun, bernoulliVec_apply_false]
  · rintro ⟨b, eq⟩
    rw [eq] at head
    exact head rfl
  · exact fun both => head both.1

theorem observed (η1 : η < 1) : Observed (labelKernel e p η) (zeroRun k) := fun r => by
  rw [factual_chance]
  linarith

/-! ### Histories that can still reach a trial -/

theorem someTrial_append {h : List Bool} {a : Bool} :
    someTrial k (h ++ [a]) = true ↔ someTrial k h = true ∨ a = true ∧ k + 1 ≤ h.length := by
  by_cases late : k + 1 ≤ h.length
  · simp [someTrial, List.drop_append, late, Nat.sub_eq_zero_of_le late]
  · obtain ⟨d, hd⟩ : ∃ d, k + 1 - h.length = d + 1 := ⟨k - h.length, by omega⟩
    simp [someTrial, List.drop_append, late, hd]

theorem someTrial_trialStart (b : Fin k → Bool) : someTrial k (trialStart e b) = false := by
  have cut : (trialStart e b).drop (k + 1) = List.replicate (e b) false := by
    rw [trialStart, List.drop_succ_cons, List.drop_append]
    simp
  simp [someTrial, cut]

/-- No trial starts after a zero in the trial of the label. -/
theorem not_prefix (b : Fin k → Bool) : ¬ ∃ b', trialStart e b ++ [false] <+: trialStart e b' := by
  rintro ⟨b', pre⟩
  have short : trialStart e b <+: trialStart e b' := (List.prefix_append _ _).trans pre
  have label (b : Fin k → Bool) : (trialStart e b).take (k + 1) = true :: List.ofFn b := by
    rw [trialStart, List.take_succ_cons, List.take_append]
    simp
  have same : true :: List.ofFn b = true :: List.ofFn b' := by
    rw [← label, ← label]
    obtain ⟨t, eq⟩ := short
    rw [← eq, List.take_append_of_le_length (by rw [length_trialStart]; omega)]
  obtain rfl : b = b' := List.ofFn_injective (List.cons.inj same).2
  have := pre.length_le
  simp at this

open Classical in
/-- An upper bound for the recursion after the history `h`, if a trial has the smallest conditional
chance `c`. -/
noncomputable def potential (e : (Fin k → Bool) ≃ Fin (2 ^ k)) (c : ℝ) (h : List Bool) : ℝ :=
  if someTrial k h = true then 1 else if ∃ b, h <+: trialStart e b then c else 0

theorem potential_nonneg {c : ℝ} (c0 : 0 ≤ c) (h : List Bool) : 0 ≤ potential e c h := by
  unfold potential
  split_ifs <;> linarith

/-- One more token does not raise the potential, unless it is a one in a trial. -/
theorem potential_append_le {c : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) {h : List Bool} {a : Bool}
    (quiet : ¬ (a = true ∧ k + 1 ≤ h.length)) : potential e c (h ++ [a]) ≤ potential e c h := by
  by_cases win : someTrial k h = true
  · rw [potential, potential, ite_eq_left win]
    split_ifs <;> linarith
  · have lose : ¬ someTrial k (h ++ [a]) = true := fun w =>
      (someTrial_append.mp w).elim win quiet
    by_cases reach : ∃ b, h ++ [a] <+: trialStart e b
    · have before : ∃ b, h <+: trialStart e b :=
        reach.imp fun b pre => (List.prefix_append _ _).trans pre
      rw [potential, potential, ite_eq_right lose, ite_eq_right win, ite_eq_left reach,
        ite_eq_left before]
    · rw [potential, ite_eq_right lose, ite_eq_right reach]
      exact potential_nonneg c0 h

/-! ### The recursion -/

theorem least_nonneg (p1 : p ≤ 1) (ηp : η ≤ p) : 0 ≤ (p - η) / (1 - η) :=
  div_nonneg (by linarith) (by linarith)

theorem least_le_one (p1 : p ≤ 1) (η1 : η < 1 / 2) : (p - η) / (1 - η) ≤ 1 :=
  (div_le_one₀ (by linarith)).mpr (by linarith)

section Value

variable (p1 : p ≤ 1) (η0 : 0 ≤ η) (ηp : η ≤ p) (η1 : η < 1 / 2)

include p1 η0 ηp η1

/-- **The bound is small.** The recursion stays below the potential. -/
theorem passBound_le_potential {n : ℕ} {h : List Bool} (len : h.length + n = labelSteps k) :
    passBound (labelKernel e p η) (zeroRun k) (someTrial k) {firstStep k} n h ≤
      potential e ((p - η) / (1 - η)) h := by
  have c0 := least_nonneg p1 ηp
  have c1 := least_le_one p1 η1
  have hK : IsRowStochastic (labelKernel e p η) :=
    isRowStochastic_labelKernel (η0.trans ηp) p1 η0 (by linarith)
  have hs : Observed (labelKernel e p η) (zeroRun k) := observed (by linarith)
  induction n generalizing h with
  | zero =>
    rw [passBound_zero]
    by_cases win : someTrial k h = true
    · rw [potential, ite_eq_left win, ite_eq_left win]
    · rw [ite_eq_right win]
      exact potential_nonneg c0 h
  | succ n ih =>
    by_cases win : someTrial k h = true
    · rw [potential, ite_eq_left win]
      exact (passBound_mem_Icc hK hs _ _).2
    have next (a : Bool) := ih (h := h ++ [a]) (by simp; omega)
    by_cases first : h = []
    · subst first
      rw [passBound_edit (r := firstStep k) rfl (Finset.mem_singleton_self _)]
      exact Finset.sup'_le _ _ fun a _ =>
        (next a).trans (potential_append_le c0 c1 fun both => by simp at both)
    have pos : 0 < h.length := List.length_pos_of_ne_nil first
    let r : Fin (labelSteps k) := ⟨h.length, by omega⟩
    have out : r ∉ ({firstStep k} : Finset (Fin (labelSteps k))) := fun mem => by
      have := congrArg Fin.val (Finset.mem_singleton.mp mem)
      simp only [r, firstStep] at this
      omega
    have zero := (next false).trans (potential_append_le c0 c1 (a := false) (by simp))
    rw [passBound_run (r := r) rfl out, factual_chance]
    refine max_le zero ?_
    by_cases trial : ∃ b, h = trialStart e b
    · obtain ⟨b, rfl⟩ := trial
      have reach : ∃ b', trialStart e b <+: trialStart e b' := ⟨b, List.prefix_refl _⟩
      have lose : ¬ someTrial k (trialStart e b ++ [false]) = true := by
        rw [someTrial_append, someTrial_trialStart]
        simp
      have fail := next false
      rw [potential, ite_eq_right lose, ite_eq_right (not_prefix b)] at fail
      rw [potential, ite_eq_right win, ite_eq_left reach]
      have mem : bernoulliVec ((p - η) / (1 - η)) ∈
          rowEnvelope (labelKernel e p η (trialStart e b)) (1 - η) := by
        have total := (isProbVec_bernoulliVec c0 c1)
        refine ⟨fun a => ⟨total.nonneg a, ?_⟩, total.sum_eq_one⟩
        rw [labelKernel, chance_trial]
        cases a
        · rw [bernoulliVec_apply_false, bernoulliVec_apply_false, one_sub_div (by linarith)]
          exact div_le_div_of_nonneg_right (by linarith) (by linarith)
        · exact div_le_div_of_nonneg_right (by simp [bernoulliVec]; linarith) (by linarith)
      refine (lowerTail_le mem _).trans ?_
      rw [Fintype.sum_bool, bernoulliVec_apply_true, bernoulliVec_apply_false]
      have good := (passBound_mem_Icc (g := someTrial k) (D := {firstStep k}) hK hs n
        (trialStart e b ++ [true])).2
      nlinarith
    · by_cases label : h.head? = some true ∧ h.length ≤ k
      · refine (lowerTail_le_apply (a := true) (hK h) (by linarith) ?_ _).trans
          ((next true).trans (potential_append_le c0 c1 fun both => by omega))
        rw [labelKernel, chance_label label.1 label.2, bernoulliVec_apply_true]
      · refine (lowerTail_le_apply (a := false) (hK h) (by linarith) ?_ _).trans zero
        rw [labelKernel, chance_other trial label, bernoulliVec_apply_false]

/-- **The bound is attained.** Change the first bit and hold every other bit before the trial. -/
theorem le_passBound : (p - η) / (1 - η) ≤
    passBound (labelKernel e p η) (zeroRun k) (someTrial k) {firstStep k} (labelSteps k) [] := by
  have hK : IsRowStochastic (labelKernel e p η) :=
    isRowStochastic_labelKernel (η0.trans ηp) p1 η0 (by linarith)
  have hs : Observed (labelKernel e p η) (zeroRun k) := observed (by linarith)
  -- a one in a trial is never lost
  have won : ∀ {n : ℕ} {h : List Bool}, h.length + n = labelSteps k → someTrial k h = true →
      passBound (labelKernel e p η) (zeroRun k) (someTrial k) {firstStep k} n h = 1 := by
    intro n
    induction n with
    | zero =>
      intro h _ win
      rw [passBound_zero, ite_eq_left win]
    | succ n ih =>
      intro h len win
      refine le_antisymm (passBound_mem_Icc hK hs _ _).2 ?_
      rw [← ih (h := h ++ [false]) (by simp; omega) (someTrial_append.mpr (.inl win))]
      exact passBound_hold_le (r := ⟨h.length, by omega⟩) rfl
  let b : Fin k → Bool := fun _ => false
  have start : trialStart e b = true :: List.replicate (k + e b) false := by
    rw [trialStart, List.ofFn_const, List.replicate_append_replicate]
  have small : (e b).val < 2 ^ k := (e b).isLt
  have steps : labelSteps k = k + 1 + 2 ^ k := rfl
  have path : ∀ d i n : ℕ, i + d = k + e b → i + 1 + n = labelSteps k →
      (p - η) / (1 - η) ≤ passBound (labelKernel e p η) (zeroRun k) (someTrial k) {firstStep k} n
        (true :: List.replicate i false) := by
    intro d
    induction d with
    | zero =>
      intro i n hi hn
      obtain rfl : i = k + e b := by omega
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [← start]
      have len := length_trialStart (e := e) b
      let r : Fin (labelSteps k) := ⟨(trialStart e b).length, by omega⟩
      have out : r ∉ ({firstStep k} : Finset (Fin (labelSteps k))) := fun mem => by
        have := congrArg Fin.val (Finset.mem_singleton.mp mem)
        simp only [r, firstStep] at this
        omega
      rw [passBound_run (r := r) rfl out, factual_chance]
      apply le_max_of_le_right
      obtain ⟨c, hc, eq⟩ := exists_eq_lowerTail (hK (trialStart e b)) (α := 1 - η) (by linarith)
        (by linarith) fun a => passBound (labelKernel e p η) (zeroRun k) (someTrial k)
          {firstStep k} n (trialStart e b ++ [a])
      rw [← eq, Fintype.sum_bool, won (by simp; omega)
        (someTrial_append.mpr (.inr ⟨rfl, by omega⟩)), mul_one]
      have total := hc.2
      have cap := (hc.1 false).2
      have other := mul_nonneg (hc.1 false).1 (passBound_mem_Icc (g := someTrial k)
        (D := {firstStep k}) hK hs n (trialStart e b ++ [false])).1
      rw [Fintype.sum_bool] at total
      rw [labelKernel, chance_trial, bernoulliVec_apply_false] at cap
      have split : (p - η) / (1 - η) = 1 - (1 - p) / (1 - η) := by
        rw [one_sub_div (by linarith)]
        ring
      rw [split]
      linarith
    | succ d ih =>
      intro i n hi hn
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      refine (ih (i + 1) n (by omega) (by omega)).trans ?_
      have grow : true :: List.replicate (i + 1) false =
          (true :: List.replicate i false) ++ [false] := by
        rw [List.replicate_succ', List.cons_append]
      rw [grow]
      exact passBound_hold_le (r := ⟨(true :: List.replicate i false).length, by simp; omega⟩) rfl
  obtain ⟨n, hn⟩ : ∃ n, labelSteps k = n + 1 := ⟨k + 2 ^ k, by omega⟩
  refine (path (k + e b) 0 n (by omega) (by omega)).trans ?_
  have edit := passBound_edit (K := labelKernel e p η) (s := zeroRun k) (g := someTrial k)
    (D := {firstStep k}) (n := n) (h := []) (r := firstStep k) rfl (Finset.mem_singleton_self _)
  rw [← hn] at edit
  rw [edit]
  exact Finset.le_sup' (fun a => passBound (labelKernel e p η) (zeroRun k) (someTrial k)
    {firstStep k} n ([] ++ [a])) (Finset.mem_univ true)

/-- **The value of the recursion.** It is the smallest conditional chance of a one in one trial. -/
theorem passBound_labelKernel :
    passBound (labelKernel e p η) (zeroRun k) (someTrial k) {firstStep k} (labelSteps k) [] =
      (p - η) / (1 - η) := by
  refine le_antisymm ((passBound_le_potential p1 η0 ηp η1 (by simp)).trans_eq ?_)
    (le_passBound p1 η0 ηp η1)
  have lose : ¬ someTrial k [] = true := by simp [someTrial]
  rw [potential, ite_eq_right lose, ite_eq_left ⟨fun _ => false, List.nil_prefix⟩]

end Value

end Gap

end WhichStep.Joint
