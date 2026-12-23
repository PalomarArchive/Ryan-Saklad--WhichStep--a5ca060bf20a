module

public import WhichStep.Parents.HiddenPattern
public import WhichStep.Parents.ParentLowerBounds

/-! # What every procedure must pay

Two further lower bounds, and all of them together.

* A tree of depth `T` with binary answers has at most `2 ^ T` leaves. So it tells at most that many
  sets of parents apart (`count_supports`).
* A schedule of `t` rows shows at most `2 ^ t` different columns. If there are more candidates than
  that, two random columns often look the same, and no row reads `01` on them
  (`columns_look_alike`). This bound contains `log(1/δ)` even if every unit shows every parent.
* `everyMethodPays` collects the bounds for answers in any type with two values.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset Basic.Probability

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I]

theorem isProbVec_one : IsProbVec fun _ : Unit => (1 : ℝ) :=
  ⟨fun _ => zero_le_one, by simp⟩

/-! ### Counting the possible sets of parents -/

/-- The parity of the bits in `A`. Every unit has this table. -/
def parityTable (A : Finset I) (x : I → Bool) : Bool := (#{i ∈ A | x i = true}).bodd

omit [Fintype I] in
/-- Every bit in `A` changes the parity at every setting. -/
theorem parity_flip {A : Finset I} {i : I} (hi : i ∈ A) (x : I → Bool) :
    parityTable A (Function.update x i (!x i)) = !parityTable A x := by
  have rest : ({j ∈ A | Function.update x i (!x i) j = true}).erase i =
      ({j ∈ A | x j = true}).erase i := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  unfold parityTable
  by_cases hx : x i = true
  · have m : i ∈ ({j ∈ A | x j = true} : Finset I) := by simp [hi, hx]
    have n : i ∉ ({j ∈ A | Function.update x i (!x i) j = true} : Finset I) := by simp [hx]
    rw [erase_eq_of_notMem n] at rest
    rw [← card_erase_add_one m, ← rest]
    simp
  · have m : i ∈ ({j ∈ A | Function.update x i (!x i) j = true} : Finset I) := by simp [hi, hx]
    have n : i ∉ ({j ∈ A | x j = true} : Finset I) := by simp [hx]
    rw [erase_eq_of_notMem n] at rest
    rw [← card_erase_add_one m, rest]
    simp

omit [Fintype I] in
theorem parentSignal_parity (A : Finset I) {γ : ℝ} (h1 : γ ≤ 1) :
    ParentSignal (fun _ : Unit => parityTable A) (fun _ => 1) A γ := by
  classical
  refine ⟨fun _ _ x y eq => ?_, fun i hi => ?_⟩
  · simp only [parityTable]
    congr 2
    exact filter_congr fun j hj => by rw [eq j hj]
  · have : Pivotal (parityTable A) i := by
      rw [pivotal_iff_essential]
      refine ⟨fun _ => false, !false, ?_⟩
      have := parity_flip hi fun _ => false
      rw [this]
      simp
    simpa [this] using h1

/-- **Counting supports.** A procedure with at most `T` reads of binary answers and error at most
`δ` satisfies `(1 - δ) ∑_{j ≤ r} (d choose j) ≤ 2 ^ T`. -/
theorem count_supports {r : ℕ} {γ δ : ℝ} {T : ℕ} (h1 : γ ≤ 1) (h : Recovers I Bool r γ δ T) :
    (1 - δ) * ∑ j ∈ range (r + 1), ((Fintype.card I).choose j : ℝ) ≤ 2 ^ T := by
  classical
  obtain ⟨n, m, μ, tree, hμ, cost, err⟩ := h
  let targets : Finset (Finset I) := univ.filter fun A => #A ≤ r
  have number : (#targets : ℝ) = ∑ j ∈ range (r + 1), ((Fintype.card I).choose j : ℝ) := by
    have : targets = (range (r + 1)).biUnion fun j => univ.powersetCard j := by
      ext A
      simp [targets]
    rw [this, card_biUnion fun i _ j _ ne => pairwise_disjoint_powersetCard _ ne]
    simp
  let right (k : Fin m) (A : Finset I) : Prop :=
    (tree k).run (unitAnswers (fun _ : Unit => parityTable A) fun _ => ⟨⟩) = A
  have value (k : Fin m) (A : Finset I) :
      treeError (tree k) (fun _ : Unit => parityTable A) (fun _ => 1) A =
        if right k A then 0 else 1 := by
    rw [treeError_eq_sum, Fintype.sum_unique]
    rw [show tensor (fun _ : Fin n => fun _ : Unit => (1 : ℝ)) default = 1 by simp [tensor],
      one_mul]
  have total : ∑ A ∈ targets, ∑ k, μ k * treeError (tree k)
      (fun _ : Unit => parityTable A) (fun _ => 1) A ≤ #targets * δ := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun A hA =>
      err isProbVec_one (parentSignal_parity A h1) (mem_filter.mp hA).2
  have each (k : Fin m) : (#targets : ℝ) - 2 ^ T ≤ ∑ A ∈ targets, treeError (tree k)
      (fun _ : Unit => parityTable A) (fun _ => 1) A := by
    have few := correct_supports_le
      (fun A => unitAnswers (J := Fin n) (fun _ : Unit => parityTable A) fun _ => ⟨⟩)
      targets (tree k) (T := T) fun A _ => cost k _
    have split : (#targets : ℝ) = #{A ∈ targets | right k A} + #{A ∈ targets | ¬ right k A} := by
      exact_mod_cast (card_filter_add_card_filter_not (s := targets) (right k)).symm
    have : ∑ A ∈ targets, treeError (tree k) (fun _ : Unit => parityTable A) (fun _ => 1) A =
        #{A ∈ targets | ¬ right k A} := by
      rw [card_filter]
      push_cast
      refine sum_congr rfl fun A _ => ?_
      rw [value]
      split_ifs <;> rfl
    rw [this, split]
    have few' : (#{A ∈ targets | right k A} : ℝ) ≤ 2 ^ T := by exact_mod_cast few
    linarith
  rw [sum_comm] at total
  have mean : (#targets : ℝ) - 2 ^ T ≤ ∑ k, ∑ A ∈ targets, μ k * treeError (tree k)
      (fun _ : Unit => parityTable A) (fun _ => 1) A := by
    calc (#targets : ℝ) - 2 ^ T = ∑ k, μ k * (#targets - 2 ^ T) := by
          rw [← sum_mul, hμ.sum_eq_one, one_mul]
      _ ≤ _ := sum_le_sum fun k _ => by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (each k) (hμ.nonneg k)
  rw [← number]
  linarith

/-! ### Two columns that look the same -/

/-- The answer is 1 if the setting shows the pattern `c` on the columns `B` and reads `01` on the
columns `i, j`. Every unit has this table. -/
def pairTable (B : Finset I) (c : I → Bool) (i j : I) (x : I → Bool) : Bool :=
  decide (view B x = view B c) && (!x i && x j)

omit [Fintype I] in
theorem parentSignal_pair {B : Finset I} (c : I → Bool) {i j : I} (hi : i ∉ B) (hj : j ∉ B)
    (ne : i ≠ j) {γ : ℝ} (h1 : γ ≤ 1) :
    ParentSignal (fun _ : Unit => pairTable B c i j) (fun _ => 1)
      (insert i (insert j B)) γ := by
  classical
  refine ⟨fun _ _ x y eq => ?_, fun l hl => ?_⟩
  · have hB : view B x = view B y := funext fun l => eq l.1 (by simp)
    have hi' : x i = y i := eq i (by simp)
    have hj' : x j = y j := eq j (by simp)
    simp [pairTable, hB, hi', hj']
  · let x₀ : I → Bool := fun l => if l = i then false else if l = j then true else c l
    have onB (l : I) (h : l ∈ B) : x₀ l = c l := by
      have a : l ≠ i := fun e => hi (e ▸ h)
      have b : l ≠ j := fun e => hj (e ▸ h)
      simp [x₀, a, b]
    have atI : x₀ i = false := by simp [x₀]
    have atJ : x₀ j = true := by simp [x₀, ne.symm]
    have one : pairTable B c i j x₀ = true := by
      have : view B x₀ = view B c := funext fun l => onB l.1 l.2
      simp [pairTable, this, atI, atJ]
    have : Pivotal (pairTable B c i j) l := by
      rw [pivotal_iff_essential]
      refine ⟨x₀, !x₀ l, ?_⟩
      rw [one, ne_eq, Bool.not_eq_true]
      rcases mem_insert.mp hl with rfl | hl
      · simp [pairTable, atI]
      rcases mem_insert.mp hl with rfl | hl
      · simp [pairTable, atJ]
      · have : view B (Function.update x₀ l (!x₀ l)) ≠ view B c := fun h => by
          have := congrFun h ⟨l, hl⟩
          simp [onB l hl] at this
        simp [pairTable, this]
    simpa [this] using h1

/-- `|X|` rows show at most `2 ^ |X|` different columns. So many ordered pairs of distinct columns
in `O` agree on all rows of `X`. -/
theorem equal_columns (X : Finset (I → Bool)) (O : Finset I) :
    #O ^ 2 ≤ 2 ^ #X * (#O + #{p ∈ O.offDiag | ∀ x ∈ X, x p.1 = x p.2}) := by
  classical
  let col (i : I) : X → Bool := fun x => x.1 i
  let n (v : X → Bool) : ℕ := #{i ∈ O | col i = v}
  have total : #O = ∑ v ∈ O.image col, n v := card_eq_sum_card_image col O
  have pairs : #{p ∈ O ×ˢ O | col p.1 = col p.2} = ∑ v ∈ O.image col, n v ^ 2 := by
    rw [card_filter, sum_product]
    have : ∀ i ∈ O, (∑ j ∈ O, if col i = col j then 1 else 0) = n (col i) := fun i _ => by
      rw [← card_filter]
      exact congrArg card (filter_congr fun j _ => eq_comm)
    rw [sum_congr rfl this, sum_comp n col]
    exact sum_congr rfl fun v _ => by rw [smul_eq_mul, sq]
  have diag : #{p ∈ O ×ˢ O | col p.1 = col p.2} =
      #O + #{p ∈ O.offDiag | ∀ x ∈ X, x p.1 = x p.2} := by
    have same (p : I × I) : col p.1 = col p.2 ↔ ∀ x ∈ X, x p.1 = x p.2 := by
      simp [col, funext_iff]
    rw [← diag_union_offDiag, filter_union, card_union_of_disjoint
      ((disjoint_diag_offDiag O).mono (filter_subset _ _) (filter_subset _ _))]
    congr 1
    · rw [filter_true_of_mem fun p hp => by rw [(mem_diag.mp hp).2], diag_card]
    · exact congrArg card (filter_congr fun p _ => same p)
  have few : #(O.image col) ≤ 2 ^ #X := by
    refine (card_le_univ _).trans (le_of_eq ?_)
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  calc #O ^ 2 = (∑ v ∈ O.image col, n v) ^ 2 := by rw [← total]
    _ ≤ #(O.image col) * ∑ v ∈ O.image col, n v ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by
      rw [← pairs, diag]
      exact Nat.mul_le_mul_right _ few

/-- The expected number of rows of `X` that show the pattern of a uniform setting on `B`. -/
theorem mean_matching (X : Finset (I → Bool)) (B : Finset I) :
    ∑ c : I → Bool, uniformVec (I → Bool) c * (#{x ∈ X | view B x = view B c} : ℝ) =
      #X / 2 ^ #B := by
  classical
  simp_rw [card_filter]
  push_cast
  simp_rw [mul_sum]
  rw [sum_comm]
  have each (x : I → Bool) :
      ∑ c : I → Bool, uniformVec (I → Bool) c * (if view B x = view B c then (1 : ℝ) else 0) =
        1 / 2 ^ #B := by
    rw [← uniform_view B (view B x)]
    refine sum_congr rfl fun c _ => ?_
    simp only [mul_ite, mul_one, mul_zero, eq_comm]
  rw [sum_congr rfl fun x _ => each x, sum_const, nsmul_eq_mul, mul_one_div]

/-- Draw a uniform pattern on `B` and an ordered pair of distinct columns in `O`. The rows of `X`
that show the pattern often do not separate the two columns. -/
theorem mean_equal_columns (X : Finset (I → Bool)) (B O : Finset I) :
    (#O : ℝ) ^ 2 * 2 ^ (-((#X : ℝ) / 2 ^ #B)) - #O ≤
      ∑ c : I → Bool, uniformVec (I → Bool) c *
        #{p ∈ O.offDiag | ∀ x ∈ X, view B x = view B c → x p.1 = x p.2} := by
  classical
  let t (c : I → Bool) : ℕ := #{x ∈ X | view B x = view B c}
  let e (c : I → Bool) : ℕ :=
    #{p ∈ O.offDiag | ∀ x ∈ X, view B x = view B c → x p.1 = x p.2}
  have hu := isProbVec_uniformVec (α := I → Bool)
  have point (c : I → Bool) : (#O : ℝ) ^ 2 * (2 : ℝ) ^ (-(t c : ℝ)) - #O ≤ e c := by
    have h : #O ^ 2 ≤ 2 ^ t c * (#O + e c) := by
      have h := equal_columns {x ∈ X | view B x = view B c} O
      simp only [mem_filter, and_imp] at h
      exact h
    have h' : (#O : ℝ) ^ 2 ≤ 2 ^ t c * (#O + e c) := by exact_mod_cast h
    have pos : (0 : ℝ) < 2 ^ t c := by positivity
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← div_eq_mul_inv, sub_le_iff_le_add,
      div_le_iff₀ pos]
    linarith
  have conv (a : ℝ) : Real.exp (a * Real.log 2) = (2 : ℝ) ^ a := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  have jensen : (2 : ℝ) ^ (-((#X : ℝ) / 2 ^ #B)) ≤
      ∑ c, uniformVec (I → Bool) c * (2 : ℝ) ^ (-(t c : ℝ)) := by
    have cvx := convexOn_exp.map_sum_le (t := (univ : Finset (I → Bool)))
      (w := uniformVec (I → Bool)) (p := fun c => -(t c : ℝ) * Real.log 2)
      (fun c _ => hu.nonneg c) hu.sum_eq_one (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at cvx
    simp_rw [conv] at cvx
    refine le_trans (le_of_eq ?_) cvx
    have mean : ∑ c, uniformVec (I → Bool) c * (-(t c : ℝ) * Real.log 2) =
        -((#X : ℝ) / 2 ^ #B) * Real.log 2 := by
      rw [← mean_matching X B, ← sum_neg_distrib, sum_mul]
      exact sum_congr rfl fun c _ => by ring
    rw [mean, conv]
  calc (#O : ℝ) ^ 2 * 2 ^ (-((#X : ℝ) / 2 ^ #B)) - #O
      ≤ (#O : ℝ) ^ 2 * (∑ c, uniformVec (I → Bool) c * (2 : ℝ) ^ (-(t c : ℝ))) - #O := by
        linarith [mul_le_mul_of_nonneg_left jensen (sq_nonneg (#O : ℝ))]
    _ = ∑ c, uniformVec (I → Bool) c * ((#O : ℝ) ^ 2 * (2 : ℝ) ^ (-(t c : ℝ)) - #O) := by
        simp_rw [mul_sub, sum_sub_distrib]
        rw [← sum_mul, hu.sum_eq_one, one_mul, mul_sum]
        congr 1
        exact sum_congr rfl fun c _ => by ring
    _ ≤ _ := sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (point c) (hu.nonneg c)

/-- **Columns that look alike.** Let `D = d - r + 2` and `ρ = δ / (1 - δ)`. For `r ≥ 2` a procedure
with error at most `δ` makes at least `2^(r-2) log₂ (D / (1 + (D - 1) ρ))` reads, for every
`γ ≤ 1`. -/
theorem columns_look_alike {r : ℕ} {γ δ : ℝ} {T : ℕ} (hr : 2 ≤ r) (hd : r ≤ Fintype.card I)
    (h1 : γ ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1) (h : Recovers I Bool r γ δ T) :
    2 ^ (r - 2) * Real.logb 2 (((Fintype.card I : ℝ) - r + 2) /
      (1 + ((Fintype.card I : ℝ) - r + 2 - 1) * (δ / (1 - δ)))) ≤ T := by
  classical
  obtain ⟨B, -, hB⟩ := exists_subset_card_eq (s := (univ : Finset I)) (n := r - 2)
    (by rw [card_univ]; omega)
  let O : Finset I := Bᶜ
  have hO : #O = Fintype.card I - (r - 2) := by rw [card_compl, hB]
  have two : 2 ≤ #O := by omega
  have hD : (Fintype.card I : ℝ) - r + 2 = #O := by
    rw [hO, Nat.cast_sub (by omega), Nat.cast_sub hr]
    push_cast
    ring
  rw [hD]
  set D : ℝ := (#O : ℝ) with hDdef
  have D2 : 2 ≤ D := by
    rw [hDdef]
    exact_mod_cast two
  set ρ : ℝ := δ / (1 - δ)
  have hρ : 0 < ρ := div_pos hδ (by linarith)
  let Z : ℝ := Fintype.card (I → Bool)
  have hZ : 0 < Z := Nat.cast_pos.mpr Fintype.card_pos
  have hN : 0 < D * (D - 1) := mul_pos (by linarith) (by linarith)
  have offCard : (#O.offDiag : ℝ) = D * (D - 1) := by
    rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
    push_cast
    ring
  -- a random pattern on `B` and a random pair of further columns
  obtain ⟨n, path, short, quiet⟩ := exists_schedule hδ1 h
    ((univ : Finset (I → Bool)) ×ˢ O.offDiag)
    (p := fun _ => 1 / (Z * (D * (D - 1)))) (U := Unit)
    (F := fun a _ => pairTable B a.1 a.2.1 a.2.2) (w := fun _ _ => 1)
    (S := fun a => insert a.2.1 (insert a.2.2 B)) (fun _ _ => by positivity)
    (by
      rw [sum_const, card_product, card_univ, nsmul_eq_mul, Nat.cast_mul, offCard]
      exact mul_one_div_cancel (mul_pos hZ hN).ne')
    (fun _ _ => isProbVec_one)
    (fun a ha => by
      obtain ⟨hi, hj, ne⟩ := mem_offDiag.mp (mem_product.mp ha).2
      exact parentSignal_pair a.1 (mem_compl.mp hi) (mem_compl.mp hj) ne h1)
    (fun a ha => by
      obtain ⟨hi, hj, ne⟩ := mem_offDiag.mp (mem_product.mp ha).2
      rw [card_insert_of_notMem (by simp [ne, mem_compl.mp hi]),
        card_insert_of_notMem (mem_compl.mp hj), hB]
      omega)
    (fun a _ => insert_nonempty _ _)
  let X : Finset (I → Bool) := (path.map Prod.snd).toFinset
  have hX : (#X : ℝ) ≤ T := by
    have : #X ≤ T := (List.toFinset_card_le _).trans (by simpa using short)
    exact_mod_cast this
  -- no row reads `01` on two columns that agree
  have miss (c : I → Bool) (p : I × I) (same : ∀ x ∈ X, view B x = view B c → x p.1 = x p.2) :
      eventMass (tensor fun _ : Fin n => fun _ : Unit => (1 : ℝ))
        {z | ∀ q ∈ path, unitAnswers (fun _ : Unit => pairTable B c p.1 p.2) z q = false} = 1 := by
    have all : {z : Fin n → Unit | ∀ q ∈ path,
        unitAnswers (fun _ => pairTable B c p.1 p.2) z q = false} = Set.univ := by
      refine Set.eq_univ_of_forall fun z q hq => ?_
      change pairTable B c p.1 p.2 q.2 = false
      by_cases on : view B q.2 = view B c
      · have := same q.2 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, hq, rfl⟩)) on
        cases h2 : q.2 p.2 <;> simp [pairTable, this, h2]
      · simp [pairTable, on]
    rw [all, eventMass_univ, (isProbVec_tensor fun _ => isProbVec_one).sum_eq_one]
  have lower : ∑ c : I → Bool, uniformVec (I → Bool) c *
      (#{p ∈ O.offDiag | ∀ x ∈ X, view B x = view B c → x p.1 = x p.2} : ℝ) ≤
      D * (D - 1) * ρ := by
    have point (a : (I → Bool) × (I × I)) :
        (if ∀ x ∈ X, view B x = view B a.1 → x a.2.1 = x a.2.2 then (1 : ℝ) else 0) ≤
        eventMass (tensor fun _ : Fin n => fun _ : Unit => (1 : ℝ)) {z | ∀ q ∈ path,
          unitAnswers (fun _ : Unit => pairTable B a.1 a.2.1 a.2.2) z q = false} := by
      split_ifs with same
      · exact (miss a.1 a.2 same).ge
      · exact eventMass_nonneg (isProbVec_tensor fun _ => isProbVec_one).nonneg _
    have small := (sum_le_sum fun a (_ : a ∈ (univ : Finset (I → Bool)) ×ˢ O.offDiag) =>
      mul_le_mul_of_nonneg_left (point a)
        (show 0 ≤ 1 / (Z * (D * (D - 1))) by positivity)).trans quiet
    rw [← mul_sum, sum_product, one_div, inv_mul_le_iff₀ (mul_pos hZ hN)] at small
    calc _ = (∑ c : I → Bool, ∑ p ∈ O.offDiag,
          if ∀ x ∈ X, view B x = view B c → x p.1 = x p.2 then (1 : ℝ) else 0) / Z := by
          rw [sum_div]
          refine sum_congr rfl fun c _ => ?_
          rw [card_filter, uniformVec_apply, one_div, inv_mul_eq_div]
          push_cast
          rfl
      _ ≤ _ := by
          rw [div_le_iff₀ hZ]
          linarith
  have mean := (mean_equal_columns X B O).trans lower
  rw [hB, ← hDdef] at mean
  -- solve for `T`
  let q : ℝ := (2 : ℝ) ^ (-((T : ℝ) / 2 ^ (r - 2)))
  have less : q ≤ (2 : ℝ) ^ (-((#X : ℝ) / 2 ^ (r - 2))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (neg_le_neg (div_le_div_of_nonneg_right hX (by positivity)))
  have key : D * q ≤ 1 + (D - 1) * ρ := by
    have : D * (D * q) ≤ D * (1 + (D - 1) * ρ) := by
      nlinarith [mul_le_mul_of_nonneg_left less (sq_nonneg D)]
    exact le_of_mul_le_mul_left this (by linarith)
  have E : 0 < 1 + (D - 1) * ρ := by nlinarith
  have p2 : (0 : ℝ) < 2 ^ (r - 2) := by positivity
  rw [mul_comm, ← le_div_iff₀ p2, Real.logb_le_iff_le_rpow (by norm_num)
    (div_pos (by linarith) E), div_le_iff₀ E]
  have inv : (2 : ℝ) ^ ((T : ℝ) / 2 ^ (r - 2)) * q = 1 := by
    rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  calc D = (2 : ℝ) ^ ((T : ℝ) / 2 ^ (r - 2)) * (D * q) := by
        rw [mul_left_comm, inv, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left key (Real.rpow_nonneg (by norm_num) _)

/-- **Every procedure pays.** -/
theorem everyMethodPays : EveryMethodPays.{u, v} := by
  intro I _ _ Y _ r T γ δ hr hd h0 h1 hδ hδ1 h
  have bin := h.toBool
  have C := arrayCost_le hr hd h0.le h1 hδ1 bin
  have C' : (arrayCost I r γ δ : ℝ) ≤ T := Nat.cast_le.mpr C
  obtain ⟨union, rate⟩ := le_arrayCost hd h0 h1 hδ hδ1
  refine ⟨union.trans C', fun g => (rate g).trans C', ?_, fun two => ?_, C⟩
  · have pos : 0 < (1 - δ) * ∑ j ∈ range (r + 1), ((Fintype.card I).choose j : ℝ) :=
      mul_pos (by linarith) (sum_pos' (fun _ _ => Nat.cast_nonneg _)
        ⟨0, by simp, by simp⟩)
    rw [Real.logb_le_iff_le_rpow (by norm_num) pos, Real.rpow_natCast]
    exact count_supports h1 bin
  · exact columns_look_alike two hd h1 hδ hδ1 bin

end WhichStep.Parents
