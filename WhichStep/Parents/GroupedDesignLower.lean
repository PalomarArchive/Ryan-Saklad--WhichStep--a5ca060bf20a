module

public import WhichStep.Parents.GroupedDesign
public import WhichStep.Parents.GroupedReadDecoder

/-! # The exact cost of finding the pivotal inputs of an arbitrary table with errors

On a constant-answer path, each pattern must occur more than `e` times before the final
`e` reads. Otherwise report the constant on that prefix and thereafter answer according to
a table singling out this pattern. This fits either table with at most `e` errors.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset Basic.Sequence

section Lower

variable {Q Y O P : Type*} {f g : Q → Y} {out alt : O} {e b T : ℕ}
  {tree : QueryTree Q Y O}

/-- With enough errors left to replace every remaining answer, the truthful path for
another oracle is a legal path for the first oracle as well. -/
private theorem coincide (h : ReadGuarantee f out tree e T)
    (k : ReadGuarantee g alt tree b T) (le : T ≤ e) : out = alt := by
  induction tree generalizing e T b with
  | done =>
    rw [ReadGuarantee] at h k
    exact h.symm.trans k
  | ask q next ih =>
    rw [ReadGuarantee] at h k
    by_cases same : g q = f q
    · have a := h.2.1
      rw [← same] at a
      exact ih _ a k.2.1 (by omega)
    · exact ih _ (h.2.2 _ same (by omega)) k.2.1 (by omega)

/-- The first oracle supplies a prefix and the second supplies the rest. Only queries
with projection `p` can need to spend the second oracle's errors on the prefix. -/
private theorem coincide_prefix [DecidableEq P] (proj : Q → P) (p : P)
    (agree : ∀ q, proj q ≠ p → f q = g q)
    (h : ReadGuarantee f out tree e T) (k : ReadGuarantee g alt tree b T) (n : ℕ)
    (len : T ≤ n + e) (few : (((tree.queries f).take n).map proj).count p ≤ b) :
    out = alt := by
  induction n generalizing tree T b with
  | zero => exact coincide h k (by omega)
  | succ n ih =>
    cases tree with
    | done =>
      rw [ReadGuarantee] at h k
      exact h.symm.trans k
    | ask q next =>
      rw [ReadGuarantee] at h k
      simp only [QueryTree.queries_ask, List.take_succ_cons, List.map_cons, List.count_cons,
        beq_iff_eq] at few
      by_cases same : f q = g q
      · have a := k.2.1
        rw [← same] at a
        exact ih h.2.1 a (by omega) (by omega)
      · have eq := of_not_not (fun ne => same (agree q ne))
        rw [ite_eq_left eq] at few
        exact ih h.2.1 (k.2.2 _ same (by omega)) (by omega) (by omega)

private theorem count_total [DecidableEq P] [Fintype P] (l : List P) :
    ∑ p, l.count p = l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.count_cons, sum_add_distrib, ih]

end Lower

variable {I Y : Type*} [Fintype I] [DecidableEq I] {r e T : ℕ}

/-- Exact recovery needs `e+1` copies of each pattern on a constant transcript even
after removing the last `e` queries. -/
theorem adaptiveReadCover : AdaptiveReadCover := by
  intro I _ _ Y _ r e T hr ok
  obtain ⟨tree, h⟩ := ok
  obtain ⟨a, b, ne⟩ := exists_pair_ne Y
  have base := h (fun _ => b) ∅ (by simp) (fun i =>
    iff_of_false (notMem_empty _) fun pivot => pivot (by intro x y _; rfl))
  let path := (tree.queries (fun _ => b)).take (T - e)
  refine ⟨path, by simp [path], fun A ha p => ?_⟩
  let xs := path.map (view A)
  show e + 1 ≤ xs.count p
  by_contra! few
  obtain ⟨x, rfl⟩ := view_surjective A p
  let g := fun u => if view A u = view A x then a else b
  have alt : ReadGuarantee g A tree e T := by
    apply h _ _ ha.le
    intro i
    constructor
    · intro hi
      rw [pivotal_iff_essential]
      refine ⟨x, !(x i), ?_⟩
      have diff : view A (Function.update x i (!(x i))) ≠ view A x := fun eq => by
        have := congrFun eq ⟨i, hi⟩
        simp at this
      simp [g, diff, ne.symm]
    · refine (dependsOn_iff_pivotal g A).mp ?_ i
      intro u v agree
      have : view A u = view A v := funext fun j => agree j.1 j.2
      simp [g, this]
  have eq := coincide_prefix (view A) (view A x) (fun q neq => (ite_eq_right neq).symm)
    base alt (T - e) (by omega) (show xs.count (view A x) ≤ e by omega)
  exact (show A.Nonempty from card_pos.mp (by omega)).ne_empty eq.symm

/-- Just one set of `r` columns already forces a cost exponential in `r`. -/
theorem AdaptiveReadCorrects.lower [Nontrivial Y]
    (ok : AdaptiveReadCorrects I Y r e T) (hr : 1 ≤ r) (hd : r ≤ Fintype.card I) :
    (e + 1) * 2 ^ r + e ≤ T := by
  obtain ⟨A, _, ha⟩ := exists_subset_card_eq (s := (univ : Finset I)) (by simpa using hd)
  obtain ⟨path, len, all⟩ := adaptiveReadCover I Y r e T hr ok
  let xs := path.map (view A)
  have hits := all A ha
  have sum : ∑ _ : A → Bool, (e + 1) ≤ ∑ p, xs.count p :=
    sum_le_sum fun p _ => hits p
  rw [count_total] at sum
  have le : (e + 1) * 2 ^ r ≤ T - e := by
    simpa [xs, Fintype.card_fun, ha, mul_comm] using
      sum.trans (show xs.length ≤ T - e by simpa [xs] using len)
  have pos : 0 < (e + 1) * 2 ^ r := by positivity
  omega

/-- Query the whole table with confirmation on one unit and compute its pivotal inputs. -/
theorem adaptiveReadCorrects_full [Nonempty Y] (le : (e + 1) * 2 ^ Fintype.card I + e ≤ T) :
    AdaptiveReadCorrects I Y r e T := by
  classical
  let decode := fun f : (I → Bool) → Y => univ.filter fun i => Pivotal f i
  let tree := QueryTree.readThen univ.toList (fun _ => Classical.arbitrary Y) decode
  obtain ⟨safe, ok⟩ := adaptiveReadSimulation _ _ _ tree e
  refine ⟨safe, fun f S _ hs => ?_⟩
  have eq : tree.run f = S := by
    unfold tree
    rw [QueryTree.run_readThen]
    · ext i
      simp [decode, hs]
    · intro g k agree
      exact congrArg decode (funext fun x => agree x (by simp))
  have bound := ok f
  rw [eq] at bound
  exact bound.mono (by simpa [tree, Fintype.card_fun] using le)

theorem adaptiveReadPrice : AdaptiveReadPrice := by
  intro I _ _ Y _ _ r e T hr hd
  have pos : 1 ≤ Fintype.card I := hr.trans hd
  refine ⟨fun h => h.lower hr hd, ⟨fun h => h.lower pos le_rfl, adaptiveReadCorrects_full⟩,
    fun _ _ _ h => h.rows_least pos le_rfl, ?_⟩
  apply readCorrects_iff.mpr
  intro f g S A _ _ fs ga ne
  have diff : f ≠ g := fun eq => ne (by subst g; ext i; rw [fs, ga])
  obtain ⟨x, hx⟩ := Function.ne_iff.mp diff
  let D := univ.filter fun z : (I → Bool) × Fin (2 * e + 1) => f z.1 ≠ g z.1
  have sub : ({x} : Finset (I → Bool)) ×ˢ (univ : Finset (Fin (2 * e + 1))) ⊆ D := by
    rintro ⟨y, i⟩ hy
    simp only [mem_product, mem_singleton, mem_univ, and_true] at hy
    exact mem_filter.mpr ⟨mem_univ _, by simpa [hy] using hx⟩
  have le := card_le_card sub
  simpa [hammingDist, D, Nat.succ_le_iff] using le

open Basic.Transformer

open Classical in
/-- Repeat legal replays with the tape fixed. Missing settings are handled by the distance
of the underlying tables. Confirmation protects against individual reporting errors. -/
theorem switches_of_confirmed_reads {J : Type*} [Fintype J] (Y : Type*) [Nonempty Y]
    [DecidableEq Y] (rows : J → I → Bool) (e : ℕ)
    (small : #(univ \ univ.image rows) < 2 ^ (Fintype.card I - r)) :
    ∃ tree : QueryTree J Y (Finset I),
      ∀ {V : Type*} [Fintype V] [DecidableEq V] {d h q f l : ℕ} {U B Q Ω : Type*}
      [MeasurableSpace Ω] (R : DecoderRun V d h q f l U B Q Ω)
      (s : U) (E : SwitchedLoop V I Y) (tape : Fin E.length → Ω),
      let S := univ.filter fun i => Pivotal (E.decision R s tape) i
      #S ≤ r → ReadGuarantee (E.decision R s tape ∘ rows) S tree e
        ((e + 1) * Fintype.card J + e) := by
  classical
  obtain ⟨decode, ok⟩ := switches_of_missing (e := 0) (r := r) Y rows (by simpa using small)
  let clean := QueryTree.readThen univ.toList (fun _ => Classical.arbitrary Y) decode
  obtain ⟨tree, safe⟩ := adaptiveReadSimulation _ _ _ clean e
  refine ⟨tree, ?_⟩
  intro V _ _ d h q f l U B Q Ω _ R s E tape S size
  let oracle := E.decision R s tape ∘ rows
  have eq : clean.run oracle = S := by
    unfold clean
    rw [QueryTree.run_readThen]
    · exact ok R s E tape size oracle (by simp [oracle])
    · intro g k agree
      exact congrArg decode (funext fun x => agree x (by simp))
  have correct := safe oracle
  rw [eq] at correct
  simpa [clean] using correct

section Cover

open Basic.Probability

private noncomputable def score (r : ℕ) (xs : List (I → Bool)) : ℝ :=
  ∑ A ∈ (univ : Finset I).powersetCard r, ∑ p : A → Bool,
    (1 / 2 : ℝ) ^ (xs.map (view A)).count p

private theorem average_score (xs : List (I → Bool)) (r : ℕ) :
    ∑ x, uniformVec (I → Bool) x * score r (x :: xs) =
      (1 - 1 / 2 ^ (r + 1) : ℝ) * score r xs := by
  classical
  have law := isProbVec_uniformVec (α := I → Bool)
  simp only [score, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun A hA => ?_
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  let c := (1 / 2 : ℝ) ^ (xs.map (view A)).count p
  have eq (x : I → Bool) :
      uniformVec (I → Bool) x * (1 / 2 : ℝ) ^ ((x :: xs).map (view A)).count p =
      uniformVec (I → Bool) x * c -
      (if view A x = p then uniformVec (I → Bool) x else 0) * c / 2 := by
    simp only [List.map_cons, List.count_cons, beq_iff_eq]
    split <;> simp [c, pow_succ]
    ring
  simp_rw [eq]
  rw [sum_sub_distrib, ← sum_mul, ← sum_div, ← sum_mul, uniform_view, law.sum_eq_one,
    (mem_powersetCard.mp hA).2, pow_succ]
  unfold c
  ring

private theorem low_score (I : Type*) [Fintype I] [DecidableEq I] (r n : ℕ) :
    ∃ xs : List (I → Bool), xs.length = n ∧
      score r xs ≤ (1 - 1 / 2 ^ (r + 1) : ℝ) ^ n *
        ((Fintype.card I).choose r * 2 ^ r : ℕ) := by
  induction n with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    have eq (A : Finset I) (h : A ∈ (univ : Finset I).powersetCard r) :
        ∑ _ : A → Bool, (1 : ℝ) = 2 ^ r := by
      simp [(mem_powersetCard.mp h).2]
    simp only [score, List.map_nil, List.count_nil, pow_zero, one_mul]
    rw [sum_congr rfl eq, sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
    simp
  | succ n ih =>
    obtain ⟨xs, hx, h⟩ := ih
    let a : ℝ := 1 - 1 / 2 ^ (r + 1)
    have pos : 0 ≤ a := sub_nonneg.mpr
      (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))
    have low : ∃ x, score r (x :: xs) ≤ a * score r xs := by
      by_contra! high
      have strict := sum_lt_sum_of_nonempty (univ_nonempty (α := I → Bool))
        (fun x _ => mul_lt_mul_of_pos_left (high x) (uniformVec_pos x))
      rw [← sum_mul, (isProbVec_uniformVec (α := I → Bool)).sum_eq_one, one_mul,
        average_score] at strict
      exact lt_irrefl _ strict
    obtain ⟨x, low⟩ := low
    refine ⟨x :: xs, by simp [hx], low.trans ?_⟩
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left h pos

private theorem half_block (r : ℕ) :
    (1 - 1 / 2 ^ (r + 1) : ℝ) ^ (2 ^ (r + 1)) ≤ 1 / 2 := by
  let q := 2 ^ (r + 1)
  have left : 0 ≤ (1 - 1 / 2 ^ (r + 1) : ℝ) := by
    exact sub_nonneg.mpr (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))
  calc
    _ ≤ Real.exp (-(1 / 2 ^ (r + 1))) ^ q :=
      pow_le_pow_left₀ left (by linarith [Real.add_one_le_exp (-(1 / 2 ^ (r + 1)))]) _
    _ = Real.exp (-1) := by
      rw [← Real.exp_nat_mul]
      congr 1
      unfold q
      push_cast
      field_simp
    _ ≤ 1 / 2 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) Real.exp_one_gt_two.le

theorem adaptiveReadList : AdaptiveReadList := by
  intro I _ _ r e b size
  obtain ⟨xs, len, small⟩ := low_score I r (2 ^ (r + 1) * (e + 1 + b))
  rw [pow_mul] at small
  have pos : 0 ≤ (1 - 1 / 2 ^ (r + 1) : ℝ) :=
    sub_nonneg.mpr (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))
  have bound : score r xs ≤ (1 / 2 : ℝ) ^ (e + 1) := by
    refine small.trans ?_
    calc
      _ ≤ (1 / 2 : ℝ) ^ (e + 1 + b) * 2 ^ b :=
        mul_le_mul (pow_le_pow_left₀ (pow_nonneg pos _) (half_block r) _)
          (by exact_mod_cast size) (by positivity) (by positivity)
      _ = _ := by rw [pow_add, mul_assoc, ← mul_pow, one_div_mul_cancel (by norm_num),
        one_pow, mul_one]
  refine ⟨xs, len, fun A ha p => ?_⟩
  have le : (1 / 2 : ℝ) ^ (xs.map (view A)).count p ≤ score r xs := by
    exact (single_le_sum (f := fun z => (1 / 2 : ℝ) ^ (xs.map (view A)).count z)
      (by intros; positivity) (mem_univ p)).trans
      (single_le_sum (f := fun B : Finset I =>
        ∑ z : B → Bool, (1 / 2 : ℝ) ^ (xs.map (view B)).count z)
        (fun _ _ => sum_nonneg (by intros; positivity))
        (mem_powersetCard.mpr ⟨subset_univ A, ha⟩))
  exact (pow_le_pow_iff_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)).mp (le.trans bound)

end Cover

end WhichStep.Parents
