module

public import WhichStep.Joint.CountableStatement

/-! # The value of the auxiliary experiment

The value lies in the unit interval and rises with the budget. At every history it is attained up
to any positive loss by a hold, by one paid token, or by the natural mean.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence

variable {V : Type} {T : ℕ} {K : TokenKernel V} {s : Fin T → V} {g : List V → Bool}
  {D : Finset (Fin T)} {n k : ℕ} {h : List V}

/-! ### Laws on a countable alphabet -/

/-- The probabilities in a row are summable. -/
theorem CountableRows.summable (hK : CountableRows K) (h : List V) : Summable (K h) :=
  (hK.total h).summable

/-- Some token has positive probability after every history. -/
theorem CountableRows.exists_pos (hK : CountableRows K) (h : List V) : ∃ a, 0 < K h a := by
  by_contra none
  push Not at none
  have zero : K h = fun _ => 0 := funext fun a => le_antisymm (none a) (hK.nonneg h a)
  have one := hK.total h
  rw [zero] at one
  exact zero_ne_one (hasSum_zero.unique one)

/-- A law keeps its summability after weighting by numbers in the unit interval. -/
theorem summable_weighted {p v : V → ℝ} (hp : ∀ a, 0 ≤ p a) (sum : Summable p)
    (hv : ∀ a, v a ∈ Set.Icc (0 : ℝ) 1) : Summable fun a => p a * v a :=
  sum.of_nonneg_of_le (fun a => mul_nonneg (hp a) (hv a).1)
    fun a => mul_le_of_le_one_right (hp a) (hv a).2

/-- The row of the auxiliary experiment has no negative entry. -/
theorem pinnedRow_nonneg (hK : CountableRows K) (s : Fin T → V) (i : Fin T) (h : List V) (b : V) :
    0 ≤ pinnedRow K s i h b := by
  unfold pinnedRow
  split_ifs
  exacts [zero_le_one, le_rfl, hK.nonneg h b]

/-- The row of the auxiliary experiment has total mass one. -/
theorem pinnedRow_total (hK : CountableRows K) (s : Fin T → V) (i : Fin T) (h : List V) :
    HasSum (pinnedRow K s i h) 1 := by
  classical
  by_cases fact : h = before [] s i
  · have eq : pinnedRow K s i h = fun b => if b = s i then 1 else 0 :=
      funext fun b => ite_eq_left fact
    rw [eq]
    exact hasSum_ite_eq (s i) 1
  · have eq : pinnedRow K s i h = K h := funext fun b => ite_eq_right fact
    rw [eq]
    exact hK.total h

/-- Off the recorded run the auxiliary experiment uses the row of the kernel. -/
theorem pinnedRow_of_ne {i : Fin T} (ne : h ≠ before [] s i) : pinnedRow K s i h = K h :=
  funext fun _ => ite_eq_right ne

/-- On the recorded run the mean is the value after the recorded token. -/
theorem tsum_pinnedRow_fact {i : Fin T} (fact : h = before [] s i) (v : V → ℝ) :
    ∑' b, pinnedRow K s i h b * v b = v (s i) := by
  classical
  have eq : (fun b => pinnedRow K s i h b * v b) = fun b => if b = s i then v b else 0 := by
    funext b
    simp only [pinnedRow, fact, ite_true]
    split_ifs <;> simp
  rw [eq, tsum_ite_eq]

/-! ### Bounds and the three branches -/

/-- The step that comes next after a history with `n + 1` steps left. -/
theorem next_step (len : h.length + (n + 1) = T) : ∃ i : Fin T, h.length = i.val :=
  ⟨⟨h.length, by omega⟩, rfl⟩

open Classical in
/-- The recursion for the value, with the next step named. -/
theorem bestChance_succ {i : Fin T} (len : h.length = i.val) :
    bestChance K s g D (n + 1) h k =
      if i ∈ D ∧ 0 < k then
        max (max (bestChance K s g D n (h ++ [s i]) k)
          (⨆ a, bestChance K s g D n (h ++ [a]) (k - 1)))
          (∑' b, pinnedRow K s i h b * bestChance K s g D n (h ++ [b]) k)
      else max (bestChance K s g D n (h ++ [s i]) k)
        (∑' b, pinnedRow K s i h b * bestChance K s g D n (h ++ [b]) k) := by
  have lt : h.length < T := len.trans_lt i.isLt
  have eq : (⟨h.length, lt⟩ : Fin T) = i := Fin.ext len
  rw [bestChance, dite_eq_left lt]
  simp only [eq]

/-- Holding the recorded token never helps more than the value. -/
theorem hold_le {i : Fin T} (len : h.length = i.val) :
    bestChance K s g D n (h ++ [s i]) k ≤ bestChance K s g D (n + 1) h k := by
  classical
  rw [bestChance_succ len]
  split_ifs
  exacts [(le_max_left _ _).trans (le_max_left _ _), le_max_left _ _]

/-- The natural mean never helps more than the value. -/
theorem mean_le {i : Fin T} (len : h.length = i.val) :
    ∑' b, pinnedRow K s i h b * bestChance K s g D n (h ++ [b]) k ≤
      bestChance K s g D (n + 1) h k := by
  classical
  rw [bestChance_succ len]
  split_ifs
  exacts [le_max_right _ _, le_max_right _ _]

variable [Inhabited V]

/-- The value is a probability. -/
theorem bestChance_mem (hK : CountableRows K) (s : Fin T → V) (g : List V → Bool)
    (D : Finset (Fin T)) (n : ℕ) (h : List V) (k : ℕ) :
    bestChance K s g D n h k ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  induction n generalizing h k with
  | zero =>
    rw [bestChance]
    split_ifs
    exacts [⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩]
  | succ n ih =>
    by_cases lt : h.length < T
    · have mean : ∑' b, pinnedRow K s ⟨h.length, lt⟩ h b * bestChance K s g D n (h ++ [b]) k ≤
          1 := by
        rw [← (pinnedRow_total hK s ⟨h.length, lt⟩ h).tsum_eq]
        exact (summable_weighted (pinnedRow_nonneg hK s _ h) (pinnedRow_total hK s _ h).summable
          fun b => ih _ _).tsum_le_tsum (fun b => mul_le_of_le_one_right
            (pinnedRow_nonneg hK s _ h b) (ih _ _).2) (pinnedRow_total hK s _ h).summable
      rw [bestChance_succ (i := ⟨h.length, lt⟩) rfl]
      split_ifs
      · exact ⟨(ih _ _).1.trans ((le_max_left _ _).trans (le_max_left _ _)),
          max_le (max_le (ih _ _).2 (ciSup_le fun a => (ih _ _).2)) mean⟩
      · exact ⟨(ih _ _).1.trans (le_max_left _ _), max_le (ih _ _).2 mean⟩
    · rw [bestChance, dite_eq_right lt]
      exact ⟨le_rfl, zero_le_one⟩

/-- The values after one more token are bounded, so their supremum is a true supremum. -/
theorem bestChance_bddAbove (hK : CountableRows K) (s : Fin T → V) (g : List V → Bool)
    (D : Finset (Fin T)) (n : ℕ) (h : List V) (k : ℕ) :
    BddAbove (Set.range fun a => bestChance K s g D n (h ++ [a]) k) :=
  ⟨1, by rintro _ ⟨a, rfl⟩; exact (bestChance_mem hK s g D n _ k).2⟩

/-- Weighted child values are summable for the row of the kernel. -/
theorem summable_children (hK : CountableRows K) (s : Fin T → V) (g : List V → Bool)
    (D : Finset (Fin T)) (n : ℕ) (h : List V) (k : ℕ) :
    Summable fun b => K h b * bestChance K s g D n (h ++ [b]) k :=
  summable_weighted (hK.nonneg h) (hK.summable h) fun _ => bestChance_mem hK s g D n _ k

/-- A paid edit never helps more than the value. -/
theorem edit_le (hK : CountableRows K) {i : Fin T} (len : h.length = i.val) (mem : i ∈ D)
    (pos : 0 < k) (a : V) :
    bestChance K s g D n (h ++ [a]) (k - 1) ≤ bestChance K s g D (n + 1) h k := by
  classical
  rw [bestChance_succ len, ite_eq_left ⟨mem, pos⟩]
  exact ((le_ciSup (bestChance_bddAbove hK s g D n h (k - 1)) a).trans
    (le_max_right _ _)).trans (le_max_left _ _)

/-- One of the three branches attains the value up to any positive loss. -/
theorem branch_attains {i : Fin T} (len : h.length = i.val) {ε : ℝ} (pos : 0 < ε) :
    bestChance K s g D (n + 1) h k = bestChance K s g D n (h ++ [s i]) k ∨
    (i ∈ D ∧ 0 < k ∧ ∃ a, bestChance K s g D (n + 1) h k - ε <
      bestChance K s g D n (h ++ [a]) (k - 1)) ∨
    bestChance K s g D (n + 1) h k =
      ∑' b, pinnedRow K s i h b * bestChance K s g D n (h ++ [b]) k := by
  classical
  rw [bestChance_succ len]
  split_ifs with paid
  · rcases max_choice (max (bestChance K s g D n (h ++ [s i]) k)
      (⨆ a, bestChance K s g D n (h ++ [a]) (k - 1)))
      (∑' b, pinnedRow K s i h b * bestChance K s g D n (h ++ [b]) k) with eq | eq
    · rcases max_choice (bestChance K s g D n (h ++ [s i]) k)
        (⨆ a, bestChance K s g D n (h ++ [a]) (k - 1)) with eq' | eq'
      · exact Or.inl (eq.trans eq')
      · refine Or.inr (Or.inl ⟨paid.1, paid.2, ?_⟩)
        rw [eq, eq']
        exact exists_lt_of_lt_ciSup (sub_lt_self _ pos)
    · exact Or.inr (Or.inr eq)
  · rcases max_choice (bestChance K s g D n (h ++ [s i]) k)
      (∑' b, pinnedRow K s i h b * bestChance K s g D n (h ++ [b]) k) with eq | eq
    · exact Or.inl eq
    · exact Or.inr (Or.inr eq)

/-- A larger budget never lowers the value. -/
theorem bestChance_mono (hK : CountableRows K) (s : Fin T → V) (g : List V → Bool)
    (D : Finset (Fin T)) (n : ℕ) (h : List V) {j k : ℕ} (le : j ≤ k) :
    bestChance K s g D n h j ≤ bestChance K s g D n h k := by
  classical
  induction n generalizing h j k with
  | zero => simp only [bestChance, le_refl]
  | succ n ih =>
    by_cases lt : h.length < T
    · have len : h.length = (⟨h.length, lt⟩ : Fin T).val := rfl
      have mean := ((summable_weighted (pinnedRow_nonneg hK s ⟨h.length, lt⟩ h)
        (pinnedRow_total hK s _ h).summable fun b => bestChance_mem hK s g D n (h ++ [b]) j)
        |>.tsum_le_tsum (fun b => mul_le_mul_of_nonneg_left (ih (h ++ [b]) le)
          (pinnedRow_nonneg hK s _ h b)) (summable_weighted (pinnedRow_nonneg hK s _ h)
          (pinnedRow_total hK s _ h).summable fun b => bestChance_mem hK s g D n (h ++ [b]) k))
      rw [bestChance_succ (k := j) len]
      split_ifs with paid
      · refine max_le (max_le ((ih _ le).trans (hold_le len)) (ciSup_le fun a => ?_))
          (mean.trans (mean_le len))
        exact (ih _ (Nat.sub_le_sub_right le 1)).trans
          (edit_le hK len paid.1 (paid.2.trans_le le) a)
      · exact max_le ((ih _ le).trans (hold_le len)) (mean.trans (mean_le len))
    · simp only [bestChance, lt, dite_false, le_refl]

end WhichStep.Joint
