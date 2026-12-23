module

public import WhichStep.Replay.BlameRangeAttained

/-! # What plain reruns say about the blame of a step

The blame of a step lies in an interval that the kernel determines (`blameRange`), and one sampler
realises any choice of numbers from all these intervals (`blameRangeAttained`). This file draws
the consequences for plain reruns.

Let `Π` be the product of the probabilities that the run gave to its tokens after the changed
step.

* `prod_mul_blame_le_rerunBlame`, `prod_mul_one_sub_blame_le`: for an outcome in `[0, 1]`, the
  blame is at most `1 / Π` times the expected outcome of plain reruns after the change. The same
  holds for one minus the blame and one minus this expected outcome.
* `blameRerunError`: so the blame and the expected outcome of reruns differ by at most `1 - Π`.
* `blameCertainty`: every sampler is certain about the effect of a change exactly when plain
  reruns after it never succeed or always succeed.
* `blameRanking`: every sampler gives one change at least the blame of another exactly when the
  lower end of the first interval is at least the upper end of the second.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Bounds (nominal_mem_envelope upperTail)
open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel before)

universe u v

/-! ### Plain reruns against the two ends -/

section Ratio

variable {V : Type u} [Fintype V] {K : TokenKernel V} {α : ℕ → ℝ} {g : List V → ℝ}

/-- For a nonnegative outcome, the best case times the product of the masses `α r` of the later
steps is at most the expected outcome. -/
theorem prod_mul_best_le_value (hK : IsRowStochastic K) (h0 : ∀ r, 0 < α r) (h1 : ∀ r, α r ≤ 1)
    (hg : ∀ h, 0 ≤ g h) (n : ℕ) (h : List V) :
    (∏ k ∈ Finset.range n, α (h.length + k)) * best K α g n h ≤ value K g n h := by
  induction n generalizing h with
  | zero => simp [best, value_at_end]
  | succ n ih =>
    let later := ∏ k ∈ Finset.range n, α (h.length + 1 + k)
    have pos : 0 < later := Finset.prod_pos fun _ _ => h0 _
    have split : ∏ k ∈ Finset.range (n + 1), α (h.length + k) = α h.length * later := by
      rw [Finset.prod_range_succ', mul_comm]
      simp only [later, Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
    have bound : upperTail (K h) (α h.length) (fun b => best K α g n (h ++ [b])) ≤
        (∑ b, K h b * value K g n (h ++ [b])) / (α h.length * later) := by
      refine csSup_le (Set.Nonempty.image _ ⟨_, nominal_mem_envelope _ (hK h) (h0 _) (h1 _)⟩) ?_
      rintro _ ⟨r, hr, rfl⟩
      dsimp only
      rw [le_div_iff₀ (mul_pos (h0 _) pos), Finset.sum_mul]
      refine Finset.sum_le_sum fun b _ => ?_
      have row : r b * α h.length ≤ K h b := (le_div_iff₀ (h0 _)).mp (hr.1 b).2
      have next : later * best K α g n (h ++ [b]) ≤ value K g n (h ++ [b]) := by
        simpa [later] using ih (h ++ [b])
      have nonneg : 0 ≤ best K α g n (h ++ [b]) :=
        (le_worst hK h0 h1 hg n _).trans
          ((worst_le_value hK h0 h1 g n _).trans (value_le_best hK h0 h1 g n _))
      calc r b * best K α g n (h ++ [b]) * (α h.length * later)
          = r b * α h.length * (later * best K α g n (h ++ [b])) := by ring
        _ ≤ K h b * value K g n (h ++ [b]) :=
          mul_le_mul row next (mul_nonneg pos.le nonneg) (hK.nonneg h b)
    rw [split, best, value_one_step, mul_comm]
    exact (le_div_iff₀ (mul_pos (h0 _) pos)).mp bound

/-- For an outcome that is at most one, the distance of the worst case from one, times the product
of the masses `α r` of the later steps, is at most the distance of the expected outcome from
one. -/
theorem prod_mul_one_sub_worst_le (hK : IsRowStochastic K) (h0 : ∀ r, 0 < α r)
    (h1 : ∀ r, α r ≤ 1) (hg : ∀ h, g h ≤ 1) (n : ℕ) (h : List V) :
    (∏ k ∈ Finset.range n, α (h.length + k)) * (1 - worst K α g n h) ≤ 1 - value K g n h := by
  have key := prod_mul_best_le_value hK h0 h1 (g := fun h' => 1 - g h')
    (fun h' => sub_nonneg.mpr (hg h')) n h
  rw [value_const_sub hK, best_eq_sub_worst hK h0 h1 _ 1] at key
  simpa only [sub_sub_cancel] using key

end Ratio

/-! ### One run -/

section Run

variable {V : Type u} [Fintype V] {K : TokenKernel V} {T : ℕ} {s : Fin T → V}

omit [Fintype V] in
/-- In a run of positive probability every step gave its token a positive probability. -/
theorem taken_pos (hs : ∀ r, 0 < K (before [] s r) (s r)) (r : ℕ) : 0 < taken K s r := by
  unfold taken
  split
  · exact hs _
  · exact one_pos

/-- Every step gave the token of the run a probability of at most one. -/
theorem taken_le_one (hK : IsRowStochastic K) (s : Fin T → V) (r : ℕ) :
    taken K s r ≤ 1 := by
  unfold taken
  split
  · exact (hK _).le_one _
  · exact le_rfl

omit [Fintype V] in
private theorem prod_taken_eq (K : TokenKernel V) (s : Fin T → V) (t : Fin T) (a : V) :
    ∏ r ∈ Finset.Ico (t.val + 1) T, taken K s r =
      ∏ k ∈ Finset.range (T - (t + 1)), taken K s ((before [] s t ++ [a]).length + k) := by
  have len : (before [] s t ++ [a]).length = t + 1 := by simp [before, t.2.le]
  rw [Finset.prod_Ico_eq_prod_range, len]

/-- The expected outcome of plain reruns after a change lies in the interval for the blame. -/
theorem rerunBlame_mem (hK : IsRowStochastic K) (g : List V → ℝ)
    (hs : ∀ r, 0 < K (before [] s r) (s r)) (t : Fin T) (a : V) :
    rerunBlame K g s t a ∈ Icc (worstBlame K g s t a) (bestBlame K g s t a) :=
  ⟨worst_le_value hK (taken_pos hs) (taken_le_one hK s) g _ _,
    value_le_best hK (taken_pos hs) (taken_le_one hK s) g _ _⟩

end Run

/-! ### One run and one sampler -/

section Sampler

variable {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V} {g : List V → ℝ} {T : ℕ}
  {s : Fin T → V} {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
  {f : List V → U → V}

/-- **Reruns bound the blame from above.** For a nonnegative outcome, the blame times the product
of the probabilities that the run gave to its tokens after step `t` is at most the expected
outcome of plain reruns after the change. -/
theorem prod_mul_blame_le_rerunBlame (hK : IsRowStochastic K)
    (hg : ∀ h, 0 ≤ g h) (hs : ∀ r, 0 < K (before [] s r) (s r)) (hf : IsSampler K T μ f)
    (t : Fin T) (a : V) (ha : a ≠ s t) :
    (∏ r ∈ Finset.Ico (t.val + 1) T, taken K s r) * blame μ f g s t a ≤ rerunBlame K g s t a := by
  refine (mul_le_mul_of_nonneg_left (blameRange hK g s hs hf t a ha).2
    (Finset.prod_nonneg fun r _ => (taken_pos hs r).le)).trans ?_
  rw [prod_taken_eq K s t a]
  exact prod_mul_best_le_value hK (taken_pos hs) (taken_le_one hK s) hg _ _

/-- **Reruns bound the blame from below.** For an outcome that is at most one, the distance of the
blame from one, times the product of the probabilities that the run gave to its tokens after step
`t`, is at most the distance from one of the expected outcome of plain reruns after the change. -/
theorem prod_mul_one_sub_blame_le (hK : IsRowStochastic K)
    (hg : ∀ h, g h ≤ 1) (hs : ∀ r, 0 < K (before [] s r) (s r)) (hf : IsSampler K T μ f)
    (t : Fin T) (a : V) (ha : a ≠ s t) :
    (∏ r ∈ Finset.Ico (t.val + 1) T, taken K s r) * (1 - blame μ f g s t a) ≤
      1 - rerunBlame K g s t a := by
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left (blameRange hK g s hs hf t a ha).1 1)
    (Finset.prod_nonneg fun r _ => (taken_pos hs r).le)).trans ?_
  rw [prod_taken_eq K s t a]
  exact prod_mul_one_sub_worst_le hK (taken_pos hs) (taken_le_one hK s) hg _ _

/-- The blame for an outcome in `[0, 1]` is in `[0, 1]`. -/
private theorem blame_mem_unit (hK : IsRowStochastic K)
    (hg : ∀ h, g h ∈ Icc (0 : ℝ) 1) (hs : ∀ r, 0 < K (before [] s r) (s r))
    (hf : IsSampler K T μ f) (t : Fin T) (a : V) (ha : a ≠ s t) :
    blame μ f g s t a ∈ Icc (0 : ℝ) 1 :=
  ⟨(le_worst hK (taken_pos hs) (taken_le_one hK s) (fun h => (hg h).1) _ _).trans
      (blameRange hK g s hs hf t a ha).1,
    (blameRange hK g s hs hf t a ha).2.trans
      (best_le hK (taken_pos hs) (taken_le_one hK s) (fun h => (hg h).2) _ _)⟩

end Sampler

/-! ### The three corollaries -/

/-- **Error of plain reruns.** For an outcome in `[0, 1]`, the blame differs from the expected
outcome of plain reruns by at most one minus the product of the probabilities that the run gave
to its tokens after the changed step. -/
theorem blameRerunError : BlameRerunError.{u, v} := by
  intro V _ _ K hK g hg T s hs U _ μ _ f hf t a ha
  have above := prod_mul_blame_le_rerunBlame hK (fun h => (hg h).1) hs hf t a ha
  have below := prod_mul_one_sub_blame_le hK (fun h => (hg h).2) hs hf t a ha
  obtain ⟨nonneg, le_one⟩ := blame_mem_unit hK hg hs hf t a ha
  have small : ∏ r ∈ Finset.Ico (t.val + 1) T, taken K s r ≤ 1 :=
    Finset.prod_le_one₀ (fun r _ => (taken_pos hs r).le) fun r _ => taken_le_one hK s r
  rw [abs_le]
  constructor <;> nlinarith

/-- **Certainty.** For an outcome with the values `0` and `1`, every sampler with the given kernel
has the blame `0` or `1` exactly when plain reruns after the change never succeed or always
succeed. -/
theorem blameCertainty : BlameCertainty.{u} := by
  intro V _ _ K hK g hg T s hs t a ha
  constructor
  · intro certain
    obtain ⟨U, _, μ, f, _, hf, eq⟩ :=
      blameRangeAttained hK g s hs (rerunBlame K g s) fun r b _ => rerunBlame_mem hK g hs r b
    simpa only [eq t a ha] using certain hf
  · intro sure U _ μ _ f hf
    have unit (h : List V) : g h ∈ Icc (0 : ℝ) 1 := by rcases hg h with e | e <;> simp [e]
    have pos : 0 < ∏ r ∈ Finset.Ico (t.val + 1) T, taken K s r :=
      Finset.prod_pos fun r _ => taken_pos hs r
    obtain ⟨nonneg, le_one⟩ := blame_mem_unit hK unit hs hf t a ha
    rcases sure with never | always
    · have above := prod_mul_blame_le_rerunBlame hK (fun h => (unit h).1) hs hf t a ha
      rw [never] at above
      exact .inl (le_antisymm (nonpos_of_mul_nonpos_right above pos) nonneg)
    · have below := prod_mul_one_sub_blame_le hK (fun h => (unit h).2) hs hf t a ha
      rw [always, sub_self] at below
      exact .inr (le_antisymm le_one (sub_nonpos.mp (nonpos_of_mul_nonpos_right below pos)))

/-- **Ranking.** Every sampler with the given kernel gives one change at least the blame of another
exactly when the lower end of the first interval is at least the upper end of the second. -/
theorem blameRanking : BlameRanking.{u} := by
  intro V _ _ K hK g T s hs t t' a a' ha ha' ne
  constructor
  · intro ranked
    have ends (r : Fin T) (b : V) : worstBlame K g s r b ≤ bestBlame K g s r b :=
      (rerunBlame_mem hK g hs r b).1.trans (rerunBlame_mem hK g hs r b).2
    obtain ⟨U, _, μ, f, _, hf, eq⟩ := blameRangeAttained hK g s hs
      (fun r b => if (r, b) = (t, a) then worstBlame K g s r b else bestBlame K g s r b)
      fun r b _ => by
        split
        · exact left_mem_Icc.mpr (ends r b)
        · exact right_mem_Icc.mpr (ends r b)
    have le := ranked hf
    rwa [eq t a ha, eq t' a' ha', ite_eq_left rfl, ite_eq_right ne.symm] at le
  · intro le U _ μ _ f hf
    exact (blameRange hK g s hs hf t' a' ha').2.trans (le.trans (blameRange hK g s hs hf t a ha).1)

end WhichStep.Replay
