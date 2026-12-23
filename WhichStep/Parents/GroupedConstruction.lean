module

public import WhichStep.Parents.GroupedConstructionStatement

/-! # Correctness and cost of constructing a binary covering list

The potential is the sum of integer pattern weights, rescaled at each new row.
Conditioning on a bit replaces each credit by two credits with the original mean.
The greedy bit therefore never lowers the total score. At the end of a row the score
is precisely the saving over doubling the potential, multiplied by `2^r`.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset

namespace CoveringList

variable {I : Type*} [DecidableEq I]

private theorem credit_step (xs : List (I → Bool)) (S : Finset I) (x : I → Bool)
    (i : I) (hi : i ∉ S) (A : Finset I) (p : A → Bool) :
    credit xs (insert i S) (Function.update x i false) A p +
      credit xs (insert i S) (Function.update x i true) A p = 2 * credit xs S x A p := by
  have agree (b : Bool) :
      (∀ j : A, j.val ∈ insert i S → Function.update x i b j = p j) ↔
        (∀ j : A, j.val ∈ S → x j = p j) ∧ (∀ h : i ∈ A, b = p ⟨i, h⟩) := by
    constructor
    · intro h
      refine ⟨fun j hj => ?_, fun hA => ?_⟩
      · have ne : j.val ≠ i := by rintro e; exact hi (e ▸ hj)
        simpa only [Function.update_of_ne ne] using h j (mem_insert_of_mem hj)
      · simpa using h ⟨i, hA⟩ (mem_insert_self i S)
    · rintro ⟨h, hA⟩ ⟨j, hj⟩ hmem
      rcases mem_insert.mp hmem with eq | mem
      · change j = i at eq
        subst j
        simpa using hA hj
      · have ne : j ≠ i := by rintro e; exact hi (e ▸ mem)
        rw [Function.update_of_ne ne]
        exact h ⟨j, hj⟩ mem
  unfold credit
  simp only [agree]
  by_cases hA : i ∈ A
  · have eq : A ∩ insert i S = insert i (A ∩ S) := by ext; simp; grind
    have fresh : i ∉ A ∩ S := by simp [hi]
    rw [eq, card_insert_of_notMem fresh, pow_succ]
    cases hp : p ⟨i, hA⟩ <;> simp [hA, hp] <;> split <;> ring
  · have eq : A ∩ insert i S = A ∩ S := by ext; simp; grind
    rw [two_mul]
    simp [eq, hA]

variable [Fintype I]

private theorem count_patterns (I : Type*) [DecidableEq I] [Fintype I] (r : ℕ) :
    (∑ A ∈ (univ : Finset I).powersetCard r, ∑ _ : A → Bool, (1 : ℕ)) =
      (Fintype.card I).choose r * 2 ^ r := by
  have eq (A : Finset I) (h : A ∈ (univ : Finset I).powersetCard r) :
      ∑ _ : A → Bool, (1 : ℕ) = 2 ^ r := by simp [(mem_powersetCard.mp h).2]
  rw [sum_congr rfl eq, sum_const, card_powersetCard, card_univ, nsmul_eq_mul, Nat.cast_id]

/-- A single candidate bit is evaluated by one visit to every pattern. -/
theorem evaluate_visits (r : ℕ) (xs : List (I → Bool)) (S : Finset I) (x : I → Bool) :
    (evaluate r xs S x).2 = (Fintype.card I).choose r * 2 ^ r := by
  simp only [evaluate, Prod.snd_sum, count_patterns]

/-- The two scores average to the score before the bit was fixed. -/
theorem evaluate_step (r : ℕ) (xs : List (I → Bool)) (S : Finset I) (x : I → Bool)
    (i : I) (hi : i ∉ S) :
    (evaluate r xs (insert i S) (Function.update x i false)).1 +
      (evaluate r xs (insert i S) (Function.update x i true)).1 =
      2 * (evaluate r xs S x).1 := by
  simp only [evaluate, Prod.fst_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun A _ => sum_congr rfl fun p _ => credit_step xs S x i hi A p

private def potential (r : ℕ) (xs : List (I → Bool)) : ℕ :=
  ∑ A ∈ (univ : Finset I).powersetCard r, ∑ p : A → Bool, weight xs A p

private theorem greedy (r : ℕ) (xs : List (I → Bool)) (order : List I) (h : order.Nodup) :
    potential r xs ≤ (evaluate r xs order.toFinset (fill r xs order).1).1 := by
  induction order with
  | nil => simp [fill, evaluate, Prod.fst_sum, credit, potential]
  | cons i is ih =>
    obtain ⟨hi, hs⟩ := List.nodup_cons.mp h
    have avg := evaluate_step r xs is.toFinset (fill r xs is).1 i (by simpa using hi)
    have prev := ih hs
    simp only [fill, List.toFinset_cons]
    split <;> omega

private theorem credit_saving (r : ℕ) (xs : List (I → Bool)) (x : I → Bool)
    (A : Finset I) (hA : #A = r) (p : A → Bool) :
    credit xs univ x A p + 2 ^ r * weight (x :: xs) A p = 2 ^ (r + 1) * weight xs A p := by
  have pat : (∀ j : A, j.val ∈ (univ : Finset I) → x j = p j) ↔ view A x = p := by
    simp [view, funext_iff]
  have hc : (xs.map (view A)).count p ≤ xs.length := by
    simpa using List.count_le_length (a := p) (l := xs.map (view A))
  simp only [credit, pat, inter_univ, hA, weight, List.length_cons, List.map_cons,
    List.count_cons, beq_iff_eq]
  by_cases hit : view A x = p
  · simp [hit, pow_succ]
    ring
  · simp [hit, Nat.succ_sub hc, pow_succ]
    ring

private theorem row_bound (r : ℕ) (xs : List (I → Bool)) (order : List I)
    (h : order.Nodup) (full : order.toFinset = univ) :
    2 ^ r * potential r ((fill r xs order).1 :: xs) ≤ (2 ^ (r + 1) - 1) * potential r xs := by
  have save (x : I → Bool) :
      (evaluate r xs univ x).1 + 2 ^ r * potential r (x :: xs) = 2 ^ (r + 1) * potential r xs := by
    simp only [evaluate, Prod.fst_sum, potential, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun A hA =>
      sum_congr rfl fun p _ => credit_saving r xs x A (mem_powersetCard.mp hA).2 p
  have good := greedy r xs order h
  rw [full] at good
  have eq := save (fill r xs order).1
  rw [Nat.sub_mul, one_mul]
  omega

private theorem fill_visits (r : ℕ) (xs : List (I → Bool)) (order : List I) :
    (fill r xs order).2 = 2 * order.length * ((Fintype.card I).choose r * 2 ^ r) := by
  induction order with
  | nil => simp [fill]
  | cons i is ih =>
    simp only [fill, List.length_cons, evaluate_visits, ih]
    ring

/-- The procedure returns one row per iteration and evaluates two scores per bit. -/
theorem build_cost (order : List I) (r n : ℕ) :
    (build order r n).1.length = n ∧
      (build order r n).2 = 2 * order.length * n * ((Fintype.card I).choose r * 2 ^ r) := by
  induction n with
  | zero => simp [build]
  | succ n ih =>
    simp only [build, List.length_cons, ih.1, ih.2, fill_visits, true_and]
    ring

/-- The integer score bound holds for any choice of values on any partial row. -/
theorem score_bound {r b N : ℕ} (size : (Fintype.card I).choose r * 2 ^ r ≤ 2 ^ b)
    (xs : List (I → Bool)) (len : xs.length ≤ N) (S : Finset I) (x : I → Bool) :
    (evaluate r xs S x).1 ≤ 2 ^ (N + r + b) := by
  simp only [evaluate, Prod.fst_sum]
  rw [pow_add _ (N + r)]
  refine le_trans ?_ (Nat.mul_le_mul_left _ size)
  rw [← count_patterns I]
  simp only [mul_sum, mul_one]
  refine sum_le_sum fun A hA => sum_le_sum fun p _ => ?_
  unfold credit weight
  split
  · rw [← pow_add]
    have card : #(A ∩ S) ≤ r := (card_le_card inter_subset_left).trans
      (mem_powersetCard.mp hA).2.le
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact Nat.zero_le _

private theorem iterate (order : List I) (h : order.Nodup) (full : order.toFinset = univ)
    (r n : ℕ) :
    (2 ^ r) ^ n * potential r (build order r n).1 ≤
      (2 ^ (r + 1) - 1) ^ n * ((Fintype.card I).choose r * 2 ^ r) := by
  induction n with
  | zero => simp only [build, pow_zero, one_mul, potential, weight, List.length_nil,
      Nat.zero_sub, count_patterns, le_refl]
  | succ n ih =>
    simp only [build, pow_succ _ n]
    rw [mul_assoc]
    refine (Nat.mul_le_mul_left _ (row_bound r _ order h full)).trans ?_
    rw [mul_left_comm, mul_comm _ (2 ^ (r + 1) - 1), mul_assoc]
    exact Nat.mul_le_mul_left _ ih

private theorem half_block (q : ℕ) (hq : 0 < q) : (q - 1) ^ q * 2 ≤ q ^ q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have binom (n : ℕ) : m ^ (n + 1) + (n + 1) * m ^ n ≤ (m + 1) ^ (n + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ (m + 1) (n + 1)]
      refine le_trans ?_ (Nat.mul_le_mul_right _ ih)
      rw [pow_succ m (n + 1), pow_succ m n]
      refine (Nat.le_add_right _ ((n + 1) * m ^ n)).trans ?_
      exact le_of_eq (by ring)
  have hb := binom m
  rw [Nat.succ_sub_one, pow_succ m m]
  rw [pow_succ m m] at hb
  refine le_trans ?_ hb
  refine (Nat.le_add_right _ (m ^ m)).trans ?_
  exact le_of_eq (by ring)

private theorem potential_bound (order : List I) (h : order.Nodup)
    (full : order.toFinset = univ) (r e b : ℕ)
    (size : (Fintype.card I).choose r * 2 ^ r ≤ 2 ^ b) :
    let N := 2 ^ (r + 1) * (e + 1 + b)
    potential r (build order r N).1 * 2 ^ (e + 1) ≤ 2 ^ N := by
  intro N
  have half := Nat.pow_le_pow_left (half_block (2 ^ (r + 1)) (by positivity)) (e + 1 + b)
  rw [mul_pow, ← pow_mul, ← pow_mul] at half
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2 ^ r) ^ N by positivity)
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_right _ (iterate order h full r N)).trans ?_
  rw [mul_assoc, mul_comm _ (2 ^ (e + 1))]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ size)).trans ?_
  rw [← pow_add, ← mul_pow, ← pow_succ]
  exact half

end CoveringList

open CoveringList

/-- The bitwise conditional-expectation algorithm attains the covering guarantee
with an explicit count of pattern visits and bound on score bit length. -/
theorem groupedConstruction : GroupedConstruction := by
  intro I _ _ order h full r e b M N size out
  have cost := build_cost order r N
  have cols : order.length = Fintype.card I := by
    rw [← List.toFinset_card_of_nodup h, full, card_univ]
  rw [cols] at cost
  refine ⟨cost.1, cost.2, fun A ha p => ?_, score_bound size⟩
  have le : weight out.1 A p ≤ CoveringList.potential r out.1 :=
    (single_le_sum (f := weight out.1 A) (fun _ _ => Nat.zero_le _) (mem_univ p)).trans
      (single_le_sum (f := fun B : Finset I => ∑ z : B → Bool, weight out.1 B z)
        (fun _ _ => Nat.zero_le _) (mem_powersetCard.mpr ⟨subset_univ A, ha⟩))
  have bound := (Nat.mul_le_mul_right _ le).trans (potential_bound order h full r e b size)
  rw [weight, ← pow_add, pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))] at bound
  have len : out.1.length = N := cost.1
  change out.1.length - (out.1.map (view A)).count p + (e + 1) ≤ N at bound
  omega

end WhichStep.Parents
