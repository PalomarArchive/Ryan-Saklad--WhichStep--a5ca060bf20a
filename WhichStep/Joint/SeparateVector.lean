module

public import WhichStep.Joint.BackwardPassVectors
public import WhichStep.Joint.RowMean
public import WhichStep.Joint.RowRange
public import WhichStep.Joint.SeparateMinimaStatement

/-! # Rules for the vector of separate minima

* `separateVector_step`: an entry is a smallest mean over one row.
* `separateVector_le`: every entry is at most the probability of a success, for all possible laws
  of the rows.
* `rowMean_fromSome`: an entry of `successVector` is the conditional probability that one can start
  at some history of the set and finish with a success.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability

variable {V : Type} [Fintype V] {T : ℕ} {K : TokenKernel V} {s : Fin T → V} {g : List V → Bool}
  {D : Finset (Fin T)}

/-- The calculation starts with the grades. -/
theorem separateVector_last : separateVector K s g D T = gradeVector g T := by
  rw [separateVector, dite_eq_right (lt_irrefl T)]

/-- One step of the calculation. -/
theorem separateVector_step (r : Fin T) (B : Finset (Fin r → V)) :
    separateVector K s g D r B = sInf {p | ∃ q, PosteriorRow K s r q ∧
      (rowExpect q fun z => separateVector K s g D (r + 1) (nextStarts s D r z B)) = p} := by
  rw [separateVector, dite_eq_left r.isLt]
  rfl

/-- No entry is negative. -/
theorem separateVector_nonneg {n : ℕ} (le : n ≤ T) :
    ∀ B, 0 ≤ separateVector K s g D n B := by
  induction le using Nat.decreasingInduction with
  | self =>
    intro B
    rw [separateVector_last, gradeVector]
    split_ifs <;> norm_num
  | of_succ n lt ih =>
    intro B
    let r : Fin T := ⟨n, lt⟩
    change 0 ≤ separateVector K s g D r B
    rw [separateVector_step]
    refine Real.sInf_nonneg ?_
    rintro _ ⟨q, hq, rfl⟩
    exact (rowExpect_const hq 0).symm.le.trans (rowExpect_mono hq fun z _ => ih _)

/-- The entry is at most the update with any possible law. -/
theorem separateVector_le_step (r : Fin T) {q : StepRow V r → ℝ} (hq : PosteriorRow K s r q)
    (B : Finset (Fin r → V)) : separateVector K s g D r B ≤
      rowExpect q fun z => separateVector K s g D (r + 1) (nextStarts s D r z B) := by
  rw [separateVector_step]
  refine csInf_le ⟨0, ?_⟩ ⟨q, hq, rfl⟩
  rintro _ ⟨q', hq', rfl⟩
  exact (rowExpect_const hq' 0).symm.le.trans
    (rowExpect_mono hq' fun z _ => separateVector_nonneg r.isLt _)

/-- A number below the update for all possible laws is below the entry. -/
theorem le_separateVector [Inhabited V] (hK : IsRowStochastic K) (hs : Observed K s) (r : Fin T)
    {B : Finset (Fin r → V)} {a : ℝ} (below : ∀ q, PosteriorRow K s r q →
      a ≤ rowExpect q fun z => separateVector K s g D (r + 1) (nextStarts s D r z B)) :
    a ≤ separateVector K s g D r B := by
  obtain ⟨q, hq⟩ := exists_posteriorRow hK hs
  rw [separateVector_step]
  refine le_csInf ⟨_, q r, hq r, rfl⟩ ?_
  rintro _ ⟨q, hq, rfl⟩
  exact below q hq

/-- Every entry is at most the probability of a success, for all possible row laws. -/
theorem separateVector_le {q : (r : Fin T) → StepRow V r → ℝ}
    (hq : ∀ r, PosteriorRow K s r (q r)) {n : ℕ} (le : n ≤ T) :
    ∀ B, separateVector K s g D n B ≤ successVector s g D q n B := by
  induction le using Nat.decreasingInduction with
  | self =>
    intro B
    rw [separateVector_last, successVector_last fun r => (hq r).law]
  | of_succ n lt ih =>
    intro B
    let r : Fin T := ⟨n, lt⟩
    change separateVector K s g D r B ≤ successVector s g D q r B
    rw [successVector_step r (hq r).law, stepBack_eq_rowExpect]
    exact (separateVector_le_step r (hq r) B).trans (rowExpect_mono (hq r) fun z _ => ih _)

/-! ### Success from some history of a set -/

omit [Fintype V] in
/-- For the table with the rows `z`, a success from some history of `B` is a path that starts in
`B` and ends in a success. -/
theorem fromSome_iff_succeeds [Inhabited V] {z : (r : Fin T) → StepRow V r} {n : ℕ} (le : n ≤ T)
    (B : Finset (Fin n → V)) : FromSome s g D B (assembled z) ↔ Succeeds s g D z n B := by
  have natural (x : Fin T → V) (i : Fin T) : assembled z (before [] x i) = z i (past x i) := by
    rw [← ofFn_past, assembled_ofFn]
  constructor
  · rintro ⟨y, hy, play⟩
    obtain ⟨x, start, win, D', sub, -, path⟩ :=
      (play_iff_completes _ s g D (T - n) (List.ofFn y) _ (by simp; omega)).mp play
    refine ⟨x, win, ⟨y, hy, fun i lt => ?_⟩, fun i late => ?_⟩
    · have same := congrArg (fun h : List V => h[i.val]?) start
      simpa [lt, List.getElem?_take] using same
    · rw [← natural]
      exact (path i (by simpa using late)).imp_left fun mem => sub mem
  · rintro ⟨x, win, ⟨y, hy, agree⟩, path⟩
    refine ⟨y, hy, (play_iff_completes _ s g D (T - n) (List.ofFn y) _ (by simp; omega)).mpr
      ⟨x, ?_, win, D, Finset.Subset.refl D, le_rfl, fun i late => ?_⟩⟩
    · refine List.ext_getElem (by simp [le]) fun i short _ => ?_
      have lt : i < n := by simp at short; omega
      simpa using agree ⟨i, lt.trans_le le⟩ lt
    · rw [natural]
      exact path i (by simpa using late)

/-- The probability of a success from some history of `B` under independent rows. -/
theorem rowMean_fromSome [Inhabited V] (q : (r : Fin T) → StepRow V r → ℝ) {n : ℕ} (le : n ≤ T)
    (B : Finset (Fin n → V)) :
    rowMean q (FromSome s g D B) = successVector s g D q n B := by
  classical
  rw [rowMean_eq_eventMass, successVector]
  simp only [fromSome_iff_succeeds le]

end WhichStep.Joint
