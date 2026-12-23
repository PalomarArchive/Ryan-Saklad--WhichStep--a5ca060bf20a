module

public import WhichStep.Joint.PassGridBitsInput
public import WhichStep.Joint.QuantilePass

/-! # Backward evaluation using only integer table entries

At the last possible variable step the continuation is binary. The algorithm sums the
successful input parts, subtracts the missing mass with truncation, and takes the maximum
with holding. All other steps take maxima. The same denominator works at every node.
-/

@[expose] public section

namespace WhichStep.Joint.PassGridBits

open Basic.Sequence Basic.Probability
open Replay Basic.Bounds
open Quantile Frequency

variable {A : AgentTable} {s : Fin A.steps → Fin A.tokens}

/-- Integer test for a possible answer after the given history at step `i`. -/
def supported (A : AgentTable) (s : Fin A.steps → Fin A.tokens) (i : Fin A.steps)
    (h : List (Fin A.tokens)) (b : Fin A.tokens) : Bool :=
  decide (0 < A.parts h b ∧ (h = before [] s i → b = s i))

/-- Integer recursion below the second variable depth. The only possible variable step
is `v`, whose recorded numerator is the common unit for a certain success. -/
def suffix (A : AgentTable) (s : Fin A.steps → Fin A.tokens) (D : Finset (Fin A.steps))
    (v : Fin A.steps) : ℕ → List (Fin A.tokens) → ℕ
  | 0, h => if A.success h then A.parts (before [] s v) (s v) else 0
  | k + 1, h =>
    if lt : h.length < A.steps then
      let i : Fin A.steps := ⟨h.length, lt⟩
      let val := fun b => suffix A s D v k (h ++ [b])
      let e := A.parts (before [] s v) (s v)
      if i ∈ D then Finset.univ.sup val
      else max (val (s i)) (if i = v then
        e + (∑ b with val b = e, A.parts h b) - A.denominator
        else Finset.univ.sup fun b => if supported A s i h b then val b else 0)
    else 0

/-- The integer score of choosing an answer, still allowing a hold. -/
def score (A : AgentTable) (s : Fin A.steps → Fin A.tokens) (D : Finset (Fin A.steps))
    (u v : Fin A.steps) (x : Fin u → Fin A.tokens) (b : Fin A.tokens) : ℕ :=
  let next := fun a => suffix A s D v (A.steps - (u.val + 1)) (List.ofFn x ++ [a])
  max (next (s u)) (next b)

variable (run : IsFailedRun A s) (c : Fin A.tokens)

local notation "K" => completed A.kernel A.steps c

include run in
theorem supported_iff (i : Fin A.steps) {h : List (Fin A.tokens)} (len : h.length = i.val)
    (b : Fin A.tokens) : supported A s i h b ↔ Allowed K s h b := by
  have pos := run.denominator_pos (Nat.zero_lt_of_lt i.isLt)
  rw [supported, decide_eq_true_eq, Allowed, completed_of_lt c (len.trans_lt i.isLt),
    AgentTable.kernel, div_pos_iff_of_pos_right (Nat.cast_pos.mpr pos), Nat.cast_pos]
  refine and_congr_right fun _ => ⟨fun ok j ej => ?_, fun ok => ok i⟩
  have same : i = j := Fin.ext (by rw [← len, ej, length_before_nil])
  subst j
  exact ok ej

include run in
theorem recorded_pos (v : Fin A.steps) : 0 < A.parts (before [] s v) (s v) := by
  have obs := run.observed v
  rw [AgentTable.kernel, div_pos_iff_of_pos_right (Nat.cast_pos.mpr
    (run.denominator_pos (Nat.zero_lt_of_lt v.isLt))), Nat.cast_pos] at obs
  exact obs

private theorem sub_cast (x y : ℕ) : max (0 : ℝ) (x - (y : ℝ)) = ↑(x - y) := by
  rcases le_total x y with le | le
  · rw [max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr le)), Nat.sub_eq_zero_of_le le, Nat.cast_zero]
  · rw [max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr le)), Nat.cast_sub le]

include run in
private theorem binary_tail (v : Fin A.steps) {h : List (Fin A.tokens)} (len : h.length = v.val)
    (w : Fin A.tokens → ℝ) (val : Fin A.tokens → ℕ)
    (binary : ∀ b, w b = 0 ∨ w b = 1)
    (scaled : ∀ b, w b * (A.parts (before [] s v) (s v) : ℝ) = val b) :
    let e := A.parts (before [] s v) (s v)
    lowerTail (K h) (K (before [] s v) (s v)) w * (e : ℝ) =
      ↑(e + (∑ b with val b = e, A.parts h b) - A.denominator) := by
  let e := A.parts (before [] s v) (s v)
  let B := Finset.univ.filter fun b => val b = e
  have pos := run.denominator_pos (Nat.zero_lt_of_lt v.isLt)
  have hK : IsRowStochastic K := isRowStochastic_completed c run.rows
  have he : 0 < e := recorded_pos run v
  have ind : w = (fun b => if b ∈ B then 1 else 0) := by
    funext b
    have se : w b * (e : ℝ) = val b := scaled b
    rcases binary b with eq | eq
    · have zero : val b = 0 := by simpa [eq] using se.symm
      simp [B, eq, zero, he.ne]
    · have same : val b = e := by simpa [eq] using se.symm
      simp [B, eq, same]
  let α := K (before [] s v) (s v)
  have ha : 0 < α := observed run c v
  have ea : α * (A.denominator : ℝ) = e :=
    parts_eq c pos (by rw [length_before_nil]; exact v.isLt) _
  have sum : (∑ b ∈ B, K h b) * (A.denominator : ℝ) = ↑(∑ b ∈ B, A.parts h b) := by
    rw [Finset.sum_mul, Nat.cast_sum]
    exact Finset.sum_congr rfl fun b _ => parts_eq c pos (len.trans_lt v.isLt) b
  change lowerTail (K h) α w * (e : ℝ) = ↑(e + (∑ b ∈ B, A.parts h b) - A.denominator)
  rw [ind, lowerTail_indicator (hK h) ha ((hK _).le_one _) B,
    max_mul_of_nonneg _ _ (Nat.cast_nonneg e), zero_mul, ← sub_cast, Nat.cast_add, ← ea, ← sum]
  congr 1
  field_simp
  ring

private theorem scaled_sup {V : Type} [Fintype V] [Nonempty V] (w : V → ℝ) (y : V → ℕ)
    (e : ℕ) (scale : ∀ b, w b * (e : ℝ) = y b) :
    Finset.univ.sup' Finset.univ_nonempty w * (e : ℝ) = ↑(Finset.univ.sup y) := by
  rw [Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty (fun x : ℝ => x * (e : ℝ))
    (fun x y => max_mul_of_nonneg x y (Nat.cast_nonneg e)),
    ← Finset.sup'_eq_sup Finset.univ_nonempty,
    Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty (fun x : ℕ => (x : ℝ)) Nat.cast_max]
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun b _ => scale b

variable [Nonempty (Fin A.tokens)]

include run in
/-- The integer recursion computes the pass bound at every node in the suffix. -/
theorem suffix_eq (D : Finset (Fin A.steps)) (v : Fin A.steps)
    {k : ℕ} {h : List (Fin A.tokens)} (len : h.length + k = A.steps)
    (last : ∀ i : Fin A.steps, h.length ≤ i.val → Varies K s D i → i = v) :
    passBound K s A.success D k h * (A.parts (before [] s v) (s v) : ℝ) =
      suffix A s D v k h := by
  have hK : IsRowStochastic K := isRowStochastic_completed c run.rows
  have hs := observed run c
  induction k generalizing h with
  | zero =>
    rw [passBound_zero, suffix]
    split_ifs <;> simp
  | succ k ih =>
    have lt : h.length < A.steps := by omega
    let i : Fin A.steps := ⟨h.length, lt⟩
    let val := fun b => suffix A s D v k (h ++ [b])
    let w := fun b => passBound K s A.success D k (h ++ [b])
    let e := A.parts (before [] s v) (s v)
    have next (b) : w b * (e : ℝ) = val b :=
      ih (h := h ++ [b]) (by simp; omega) (fun j hj => last j (by simp at hj; omega))
    rw [suffix, dite_eq_left lt]
    change _ = ((if i ∈ D then Finset.univ.sup val
      else max (val (s i)) (if i = v then
        e + (∑ b with val b = e, A.parts h b) - A.denominator
        else Finset.univ.sup fun b => if supported A s i h b then val b else 0) : ℕ) : ℝ)
    by_cases mem : i ∈ D
    · rw [passBound_edit (r := i) rfl mem]
      simp only [ite_eq_left mem]
      exact scaled_sup w val e next
    · simp only [ite_eq_right mem, Nat.cast_max]
      by_cases same : i = v
      · have lenv : h.length = v.val := congrArg Fin.val same
        have fixed (j : Fin A.steps) (hj : h.length + 1 ≤ j.val) : ¬ Varies K s D j := by
          intro vj
          have hjv := congrArg Fin.val (last j (by omega) vj)
          omega
        have bin (b) : w b = 0 ∨ w b = 1 := passBound_zero_or_one (k := k) hK hs
          (by omega) fixed (h := h ++ [b]) (by simp)
        rw [passBound_run (r := i) rfl mem, max_mul_of_nonneg _ _ (Nat.cast_nonneg _)]
        simp only [ite_eq_left same]
        exact congrArg₂ max (next (s i)) (by
          rw [same]
          exact binary_tail run c v lenv w val bin next)
      · have fixed : ¬ Varies K s D i := fun vi => same (last i le_rfl vi)
        obtain ⟨b, hb⟩ := exists_allowed hK hs h
        have ok := (supported_iff run c i (h := h) rfl b).mpr hb
        have top : Finset.univ.sup (fun a => if supported A s i h a then val a else 0) = val b := by
          apply le_antisymm
          · refine Finset.sup_le fun a _ => ?_
            split_ifs with ha
            · rw [allowed_unique mem fixed rfl ((supported_iff run c i rfl a).mp ha) hb]
            · exact Nat.zero_le _
          · have le : val b ≤ (if supported A s i h b then val b else 0) := by rw [ite_eq_left ok]
            exact le.trans
              (Finset.le_sup (f := fun a => if supported A s i h a then val a else 0)
                (Finset.mem_univ b))
        rw [passBound_fixed (r := i) hK hs mem fixed rfl hb,
          max_mul_of_nonneg _ _ (Nat.cast_nonneg _)]
        simp only [ite_eq_right same]
        exact congrArg₂ max (next (s i)) ((next b).trans (congrArg Nat.cast top.symm))

include run in
/-- The integer scores represent all answers at the second variable step, with the
last step's observed numerator as denominator. -/
theorem score_eq (D : Finset (Fin A.steps)) (u v : Fin A.steps)
    (last : ∀ i, u < i → Varies K s D i → i = v) (x : Fin u → Fin A.tokens)
    (b : Fin A.tokens) : answerScore K s A.success D u x b *
      (A.parts (before [] s v) (s v) : ℝ) = score A s D u v x b := by
  simp only [answerScore, score, max_mul_of_nonneg _ _ (Nat.cast_nonneg _), Nat.cast_max]
  exact congrArg₂ max (suffix_eq run c D v (by simp)
    (fun i hi => last i (by simpa using hi)))
      (suffix_eq run c D v (by simp) (fun i hi => last i (by simpa using hi)))

end WhichStep.Joint.PassGridBits
