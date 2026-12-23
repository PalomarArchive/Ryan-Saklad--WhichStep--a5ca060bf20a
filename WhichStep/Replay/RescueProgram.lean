module

public import WhichStep.Replay.RescuePlansSampler
public import WhichStep.Replay.RescueProgramStatement

/-! # The program for the range of the rescue probability is correct

The program `rescueEnds` rounds the probability of every token down to whole units. If there are `n`
tokens, then all of them together lose at most `n` units, and this is `1 / M` of all units. So the
program accepts every plan that the history can follow up to `1 / M`, and it accepts only plans that
the history can follow up to `2 / M`.

* `unitsOf_bounds`: rounding loses less than one unit.
* `addToken_value`, `rounds_value`: the marked lists are exactly the lists that the plans can have
  received from the tokens so far.
* `acceptedPlans_succ_value`: a plan is accepted if the units of some choice of plans cover it.
* `acceptedPlansCorrect`: what the program accepts.
* `rescueEndsCorrect`: the two fractions are close to the two ends of the range.
-/

@[expose] public section

namespace WhichStep.Replay

open Set
open scoped Finset

/-! ### The results of the single operations -/

namespace Counted

variable {α β ι κ : Type}

@[simp] theorem bind_value (x : Counted α) (f : α → Counted β) :
    (x >>= f).value = (f x.value).value := rfl

@[simp] theorem number_value (a : ℕ) : (number a).value = a := rfl

@[simp] theorem look_value (a : α) : (look a).value = a := rfl

@[simp] theorem table_value [Fintype ι] (f : ι → Counted α) :
    (table f).value = fun i => (f i).value := rfl

@[simp] theorem total_value [Fintype ι] (f : ι → Counted ℕ) :
    (total f).value = ∑ i, (f i).value := rfl

@[simp] theorem search_value [Fintype ι] (f : ι → Counted Bool) :
    (search f).value = decide (∃ i, (f i).value = true) := rfl

end Counted

open Counted

/-! ### Units -/

section Units

/-- Rounding down to units of `1 / N` loses less than one unit. -/
theorem unitsOf_bounds {x : ℚ} (hx : x ∈ Icc 0 1) (N : ℕ) :
    ((unitsOf N x).value : ℝ) ≤ N * (x : ℝ) ∧ N * (x : ℝ) - 1 ≤ (unitsOf N x).value := by
  have den : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  have num : ((x.num.toNat : ℕ) : ℝ) = x * x.den := by
    have cast : ((x.num.toNat : ℕ) : ℤ) = x.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx.1)
    have key : ((x.num.toNat : ℕ) : ℚ) = x * x.den := by
      rw [Rat.mul_den_eq_num]
      exact_mod_cast cast
    exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) key
  have le_one : (x : ℝ) ≤ 1 := by exact_mod_cast hx.2
  have value : (unitsOf N x).value = min (x.num.toNat * N / x.den) N := rfl
  have product : ((x.num.toNat * N : ℕ) : ℝ) / x.den = N * x := by
    push_cast
    rw [num]
    field_simp
  have lower : ((x.num.toNat * N / x.den : ℕ) : ℝ) ≤ N * x := by
    rw [← product]
    exact Nat.cast_div_le
  have upper : (N : ℝ) * x - 1 ≤ ((x.num.toNat * N / x.den : ℕ) : ℝ) := by
    have key : ((x.num.toNat * N : ℕ) : ℝ) / x.den < (x.num.toNat * N / x.den : ℕ) + 1 := by
      rw [div_lt_iff₀ den]
      exact_mod_cast (Nat.lt_mul_div_succ (x.num.toNat * N) x.den_pos).trans_eq (Nat.mul_comm _ _)
    rw [product] at key
    linarith
  rw [value, Nat.cast_min]
  refine ⟨(min_le_left _ _).trans lower, le_min upper ?_⟩
  have : (N : ℝ) * x ≤ N * 1 := mul_le_mul_of_nonneg_left le_one N.cast_nonneg
  linarith

/-- One plan whose tokens lose at most `r` units by rounding: a lower bound for the covered part. -/
theorem units_lower {N Q U c κ r : ℝ} (hN : 0 ≤ N) (hQ : 0 < Q) (hr : 0 ≤ r) (hc : c ≤ Q)
    (h : N * κ - r ≤ U) : N * Q * min κ (c / Q) - Q * r ≤ min (min N U * Q) (c * N) := by
  have NQ : 0 ≤ N * Q := mul_nonneg hN hQ.le
  have left : N * Q * min κ (c / Q) ≤ N * Q * κ := mul_le_mul_of_nonneg_left (min_le_left _ _) NQ
  have right : N * Q * min κ (c / Q) ≤ c * N := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) NQ).trans_eq ?_
    field_simp
  have drop : 0 ≤ Q * r := mul_nonneg hQ.le hr
  refine le_min ?_ (by linarith)
  rw [min_mul_of_nonneg _ _ hQ.le]
  refine le_min ?_ ?_
  · have := mul_le_mul_of_nonneg_right hc hN
    linarith [mul_comm N Q]
  · have := mul_le_mul_of_nonneg_left h hQ.le
    linarith [mul_comm Q U, show Q * (N * κ - r) = N * Q * κ - Q * r by ring]

/-- One plan: the covered part in units is at most the covered part of the probabilities. -/
theorem units_upper {N Q U c κ : ℝ} (hN : 0 ≤ N) (hQ : 0 < Q) (h : U ≤ N * κ) :
    min (min N U * Q) (c * N) ≤ N * Q * min κ (c / Q) := by
  rw [mul_min_of_nonneg _ _ (mul_nonneg hN hQ.le)]
  refine min_le_min ?_ (le_of_eq ?_)
  · calc _ ≤ U * Q := mul_le_mul_of_nonneg_right (min_le_right _ _) hQ.le
      _ ≤ N * κ * Q := mul_le_mul_of_nonneg_right h hQ.le
      _ = _ := by ring
  · field_simp

end Units

/-! ### The marked lists of units -/

section Lists

variable {X ι : Type} [Fintype X] [DecidableEq X] {N : ℕ}

/-- The plan `a` receives `s` units, and the other plans keep theirs. -/
theorem give_value (s : ℕ) (y : X → Fin (N + 1)) (a x : X) :
    (((give s y a).value x : Fin (N + 1)) : ℕ) = if x = a then min (y a + s) N else y x := by
  have value : (give s y a).value x =
      if x = a then Fin.ofNat (N + 1) (min (y a + s) N) else y x := rfl
  rw [value]
  split
  · rw [Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (min_le_right _ _))
  · rfl

/-- After one token the marked lists are the old ones and those in which one plan that the token
allows received its units. -/
theorem addToken_value (s : ℕ) (ok : X → Bool) (T : (X → Fin (N + 1)) → Bool)
    (z : X → Fin (N + 1)) : (addToken s ok T).value z = true ↔
      T z = true ∨ ∃ y a, T y = true ∧ ok a = true ∧ (give s y a).value = z := by
  have value : (addToken s ok T).value z = (T z || decide (∃ p : (X → Fin (N + 1)) × X,
      (if T p.1 && ok p.2 then some (give s p.1 p.2).value else none) = some z)) := rfl
  rw [value, Bool.or_eq_true, decide_eq_true_eq]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨⟨y, a⟩, h⟩
    by_cases both : (T y && ok a) = true
    · simp only [both, ite_true, Option.some.injEq] at h
      rw [Bool.and_eq_true] at both
      exact ⟨y, a, both.1, both.2, h⟩
    · simp [both] at h
  · rintro ⟨y, a, hy, ha, h⟩
    exact ⟨(y, a), by simp [hy, ha, h]⟩

/-- **All tokens of a list.** Start with the marked lists `T` and go through the tokens of `L`. Then
a list `z` is marked exactly if it comes from a marked list `y` and from a choice of plans for the
tokens. The plan of a token has to be allowed for it, and a token may have no plan. The list `z`
gives each plan its units in `y` and the units of its tokens, cut at `N`. -/
theorem rounds_value [DecidableEq ι] (s : ι → ℕ) (ok : ι → X → Bool) (L : List ι) (nodup : L.Nodup)
    (T : (X → Fin (N + 1)) → Bool) (z : X → Fin (N + 1)) :
    (rounds (fun b T => addToken (s b) (ok b) T) L T).value z = true ↔
      ∃ y, T y = true ∧ ∃ β : ι → Option X, (∀ b ∈ L, ∀ x, β b = some x → ok b x = true) ∧
        ∀ x, (z x : ℕ) = min (y x + (L.map fun b => if β b = some x then s b else 0).sum) N := by
  induction L generalizing T with
  | nil =>
    simp only [rounds, List.map_nil, List.sum_nil, add_zero, List.not_mem_nil, false_implies,
      implies_true, true_and]
    constructor
    · exact fun hz => ⟨z, hz, fun _ => none,
        fun x => (min_eq_left (Nat.lt_succ_iff.mp (z x).2)).symm⟩
    · rintro ⟨y, hy, -, eq⟩
      have : z = y := funext fun x => Fin.ext
        ((eq x).trans (min_eq_left (Nat.lt_succ_iff.mp (y x).2)))
      rwa [this]
  | cons c L ih =>
    have fresh : c ∉ L := (List.nodup_cons.mp nodup).1
    have step : (rounds (fun b T => addToken (s b) (ok b) T) (c :: L) T).value =
        (rounds (fun b T => addToken (s b) (ok b) T) L (addToken (s c) (ok c) T).value).value := rfl
    rw [step, ih (List.nodup_cons.mp nodup).2]
    -- a change of the choice at `c` does not concern the other tokens
    have others (β : ι → Option X) (v : Option X) (x : X) :
        (L.map fun b => if Function.update β c v b = some x then s b else 0) =
          L.map fun b => if β b = some x then s b else 0 := by
      refine List.map_congr_left fun b hb => ?_
      rw [Function.update_of_ne (fun e : b = c => fresh (e ▸ hb))]
    constructor
    · rintro ⟨y', hy', β, allowed, eq⟩
      rcases (addToken_value _ _ _ _).mp hy' with hy | ⟨y, a, hy, ha, rfl⟩
      · refine ⟨y', hy, Function.update β c none, fun b hb x hx => ?_, fun x => ?_⟩
        · rcases List.mem_cons.mp hb with rfl | hb
          · simp at hx
          · rw [Function.update_of_ne (fun e : b = c => fresh (e ▸ hb))] at hx
            exact allowed b hb x hx
        · rw [eq x, List.map_cons, List.sum_cons, others]
          simp
      · refine ⟨y, hy, Function.update β c (some a), fun b hb x hx => ?_, fun x => ?_⟩
        · rcases List.mem_cons.mp hb with rfl | hb
          · rw [Function.update_self] at hx
            exact Option.some.inj hx ▸ ha
          · rw [Function.update_of_ne (fun e : b = c => fresh (e ▸ hb))] at hx
            exact allowed b hb x hx
        · rw [eq x, List.map_cons, List.sum_cons, others, give_value, Function.update_self]
          by_cases hx : x = a
          · subst hx
            simp only [ite_true]
            omega
          · have : ¬some a = some x := fun e => hx (Option.some.inj e).symm
            simp only [hx, this, ite_false]
            omega
    · rintro ⟨y, hy, β, allowed, eq⟩
      rcases hc : β c with _ | a
      · refine ⟨y, (addToken_value _ _ _ _).mpr (Or.inl hy), β,
          fun b hb => allowed b (List.mem_cons_of_mem _ hb), fun x => ?_⟩
        rw [eq x, List.map_cons, List.sum_cons, hc]
        simp
      · refine ⟨(give (s c) y a).value, (addToken_value _ _ _ _).mpr (Or.inr ⟨y, a, hy,
          allowed c (List.mem_cons_self ..) a hc, rfl⟩), β,
          fun b hb => allowed b (List.mem_cons_of_mem _ hb), fun x => ?_⟩
        rw [eq x, List.map_cons, List.sum_cons, hc, give_value]
        by_cases hx : x = a
        · subst hx
          simp only [ite_true]
          omega
        · have : ¬some a = some x := fun e => hx (Option.some.inj e).symm
          simp only [hx, this, ite_false]
          omega

/-- A plan is covered if some marked list of units covers it except for a part of `2 * n / N`. -/
theorem covers_value {Q : ℕ} (n : ℕ) (T : (X → Fin (N + 1)) → Bool) (a : Fin Q → X) :
    (covers n T a).value = true ↔ ∃ y, T y = true ∧
      N * Q ≤ ∑ x, min (y x * Q) (#{j | a j = x} * N) + 2 * n * Q := by
  have value : (covers n T a).value = decide (∃ y, (T y && decide (N * Q ≤
      ∑ x, min (y x * Q) ((∑ j, if a j = x then 1 else 0) * N) + 2 * n * Q)) = true) := rfl
  rw [value, decide_eq_true_eq]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.sum_boole, Nat.cast_id]

end Lists

/-! ### The plans that the program accepts -/

section Accepted

variable {q : ℕ → ℕ} {M n : ℕ}

/-- With a token left, a plan is accepted exactly if one can give some tokens an accepted plan each
such that their units cover the plan except for a part of `2 / M`. -/
theorem acceptedPlans_succ_value (l : ℕ) (t : HistoryTree n (l + 1)) (a : Plan q (l + 1)) :
    (acceptedPlans q M (l + 1) t).value a = true ↔
      ∃ β : Fin n → Option (Plan q l),
        (∀ b x, β b = some x → (acceptedPlans q M l (t b).2).value x = true) ∧
        n * M * q (l + 1) ≤ ∑ x, min
          (min (∑ b with β b = some x, (unitsOf (n * M) (t b).1).value) (n * M) * q (l + 1))
          (#{j | a.place j = x} * (n * M)) + 2 * n * q (l + 1) := by
  let empty (y : Plan q l → Fin (n * M + 1)) : Bool := !decide (∃ x, decide (0 < (y x : ℕ)) = true)
  have value : (acceptedPlans q M (l + 1) t).value a = (covers n (rounds (fun b T => addToken
      (unitsOf (n * M) (t b).1).value (acceptedPlans q M l (t b).2).value T)
      (List.finRange n) empty).value a.place).value := rfl
  have start (y : Plan q l → Fin (n * M + 1)) : empty y = true ↔ ∀ x, (y x : ℕ) = 0 := by
    simp [empty]
  have sums (β : Fin n → Option (Plan q l)) (x : Plan q l) :
      ((List.finRange n).map fun b => if β b = some x then
        (unitsOf (n * M) (t b).1).value else 0).sum =
        ∑ b with β b = some x, (unitsOf (n * M) (t b).1).value := by
    rw [Finset.sum_filter, Fin.sum_univ_def]
  rw [value, covers_value]
  constructor
  · rintro ⟨z, hz, cover⟩
    obtain ⟨y, hy, β, allowed, eq⟩ := (rounds_value _ _ _ (List.nodup_finRange n) _ _).mp hz
    refine ⟨β, fun b => allowed b (List.mem_finRange b), ?_⟩
    simpa only [eq, (start y).mp hy, zero_add, sums] using cover
  · rintro ⟨β, allowed, cover⟩
    let z (x : Plan q l) : Fin (n * M + 1) :=
      ⟨min (∑ b with β b = some x, (unitsOf (n * M) (t b).1).value) (n * M), by omega⟩
    refine ⟨z, (rounds_value _ _ _ (List.nodup_finRange n) _ _).mpr ⟨fun _ => 0,
      (start _).mpr fun _ => rfl, β, fun b _ => allowed b, fun x => ?_⟩, cover⟩
    simp only [z, sums, Fin.val_zero, zero_add]

/-- **What the program accepts.** It accepts every plan that can be followed up to `1 / M`, and only
plans that can be followed up to `2 / M`. -/
theorem acceptedPlansCorrect : AcceptedPlansCorrect := by
  intro q hq M n hM hn k hk g l
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  induction l with
  | zero =>
    intro h a
    have value : (acceptedPlans q M 0 (historyTree k g 0 h)).value a = (a.outcome == g h) := rfl
    simp only [value, beq_iff_eq, Follows]
    cases a.outcome <;> cases g h <;> simp
  | succ l ih =>
    intro h a
    have Q0 : (0 : ℝ) < q (l + 1) := by exact_mod_cast hq l
    have N0 : (0 : ℝ) ≤ n * M := by positivity
    have units (b : Fin n) := unitsOf_bounds (hk h b) (n * M)
    push_cast at units
    have places (x : Plan q l) : (#{j | a.place j = x} : ℝ) ≤ q (l + 1) := by
      have := Finset.card_le_univ (Finset.univ.filter fun j => a.place j = x)
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    rw [acceptedPlans_succ_value]
    simp only [historyTree]
    constructor
    · rintro ⟨β, follows, cover⟩
      refine ⟨β, fun b x hx => (ih _ x).1 (follows b x hx), ?_⟩
      -- the tokens with the plan `x` lose at most one unit each
      have lose (x : Plan q l) : (n * M : ℝ) * ∑ b with β b = some x, (k h b : ℝ) -
          #{b | β b = some x} ≤ ∑ b with β b = some x, ((unitsOf (n * M) (k h b)).value : ℝ) := by
        rw [Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun b _ => by simpa using (units b).2
      have tokens : ∑ x, (#{b | β b = some x} : ℝ) ≤ n := by
        have disjoint : ∑ x, #{b | β b = some x} ≤ n := by
          rw [← Finset.card_biUnion fun x _ y _ ne => Finset.disjoint_left.mpr fun b hb hb' => ne
            (Option.some.inj ((Finset.mem_filter.mp hb).2.symm.trans (Finset.mem_filter.mp hb').2))]
          exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        exact_mod_cast disjoint
      have each (x : Plan q l) := units_lower (N := n * M) (Q := q (l + 1)) N0 Q0
        (Nat.cast_nonneg #{b | β b = some x}) (places x) (lose x)
      have sum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => each x
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at sum
      have goal : (n * M * q (l + 1) : ℝ) ≤ ∑ x, min (min (n * M : ℝ)
          (∑ b with β b = some x, ((unitsOf (n * M) (k h b)).value : ℝ)) * q (l + 1))
          (#{j | a.place j = x} * (n * M)) + 2 * n * q (l + 1) := by
        have one := mul_le_mul_of_nonneg_left cover (mul_nonneg N0 Q0.le)
        have two := mul_le_mul_of_nonneg_left tokens Q0.le
        have three : (n * M * q (l + 1) : ℝ) * (1 - 1 / M) = n * M * q (l + 1) - n * q (l + 1) := by
          field_simp
        linarith [mul_comm (q (l + 1) : ℝ) n]
      simp only [min_comm (n * M : ℝ)] at goal
      exact_mod_cast goal
    · rintro ⟨β, accepted, cover⟩
      refine ⟨β, fun b x hx => (ih _ x).2 (accepted b x hx), ?_⟩
      have cover' : (n * M * q (l + 1) : ℝ) ≤ ∑ x, min (min (n * M : ℝ)
          (∑ b with β b = some x, ((unitsOf (n * M) (k h b)).value : ℝ)) * q (l + 1))
          (#{j | a.place j = x} * (n * M)) + 2 * n * q (l + 1) := by
        simp only [min_comm (n * M : ℝ)]
        exact_mod_cast cover
      have below (x : Plan q l) : ∑ b with β b = some x, ((unitsOf (n * M) (k h b)).value : ℝ) ≤
          n * M * ∑ b with β b = some x, (k h b : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun b _ => (units b).1
      have each (x : Plan q l) := units_upper (N := n * M) (Q := q (l + 1))
        (c := #{j | a.place j = x}) N0 Q0 (below x)
      have sum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => each x
      rw [← Finset.mul_sum] at sum
      have pos : (0 : ℝ) < n * M * q (l + 1) := by positivity
      refine le_of_mul_le_mul_left ?_ pos
      have three : (n * M * q (l + 1) : ℝ) * (1 - 2 / M) =
          n * M * q (l + 1) - 2 * n * q (l + 1) := by
        field_simp
      rw [three]
      linarith

end Accepted

/-! ### The two ends -/

section Ends

variable {q : ℕ → ℕ}

/-- One more step multiplies the number of ways to draw the places by the number of places. -/
theorem planPaths_succ (q : ℕ → ℕ) (l : ℕ) : planPaths q (l + 1) = planPaths q l * q (l + 1) :=
  Finset.prod_range_succ ..

/-- There is at least one way to draw the places. -/
theorem planPaths_pos (hq : ∀ l, 0 < q (l + 1)) (l : ℕ) : 0 < planPaths q l :=
  Finset.prod_pos fun i _ => hq i

/-- The number of ways to draw the places for which the first plan fails and the second succeeds is
the cost of the two plans times the number of all ways. -/
theorem planHits_value (hq : ∀ l, 0 < q (l + 1)) (l : ℕ) (a b : Plan q l) :
    ((planHits q l a b).value : ℝ) = planCost q l a b * planPaths q l := by
  induction l with
  | zero =>
    have value : (planHits q 0 a b).value = if a.outcome = false ∧ b.outcome = true then 1 else 0 :=
      rfl
    rw [value, planCost]
    split <;> simp [planPaths]
  | succ l ih =>
    have value : (planHits q (l + 1) a b).value =
        ∑ j, (planHits q l (a.place j) (b.place j)).value := rfl
    have Q0 : (q (l + 1) : ℝ) ≠ 0 := by exact_mod_cast (hq l).ne'
    rw [value, Nat.cast_sum]
    simp only [ih]
    rw [← Finset.sum_mul, planCost, planPaths_succ, Nat.cast_mul]
    field_simp

/-- The number of ways that count is at most the number of all ways. -/
theorem planHits_le (hq : ∀ l, 0 < q (l + 1)) (l : ℕ) (a b : Plan q l) :
    (planHits q l a b).value ≤ planPaths q l := by
  have key := planHits_value hq l a b
  have : planCost q l a b * planPaths q l ≤ 1 * planPaths q l :=
    mul_le_mul_of_nonneg_right (planCost_mem_Icc l a b).2 (Nat.cast_nonneg _)
  rw [← key, one_mul] at this
  exact_mod_cast this

/-- The two numbers that the program returns, written with the two tables of accepted plans. -/
theorem rescueEnds_value (m M : ℕ) {n : ℕ} (t t' : HistoryTree n m) :
    (rescueEnds m M t t').value =
      (Finset.univ.fold min (planPaths (draws m M) m)
        fun p : Plan (draws m M) m × Plan (draws m M) m =>
        if (acceptedPlans (draws m M) M m t).value p.1 &&
          (acceptedPlans (draws m M) M m t').value p.2 then
        (planHits (draws m M) m p.1 p.2).value else planPaths (draws m M) m,
      Finset.univ.sup fun p : Plan (draws m M) m × Plan (draws m M) m =>
        if (acceptedPlans (draws m M) M m t).value p.1 &&
          (acceptedPlans (draws m M) M m t').value p.2 then
        (planHits (draws m M) m p.1 p.2).value else 0) := rfl

/-- The least number over all pairs, with the number of all ways in place of a pair that is not
accepted, belongs to the least cost of two accepted plans. -/
theorem isLeast_fold_planHits (hq : ∀ l, 0 < q (l + 1)) {m : ℕ} {A A' : Plan q m → Bool}
    (nonempty : (image2 (planCost q m) {a | A a = true} {a | A' a = true}).Nonempty) :
    IsLeast (image2 (planCost q m) {a | A a = true} {a | A' a = true})
      (((Finset.univ.fold min (planPaths q m) fun p : Plan q m × Plan q m =>
        if A p.1 && A' p.2 then (planHits q m p.1 p.2).value else planPaths q m : ℕ) : ℝ) /
        planPaths q m) := by
  set f : Plan q m × Plan q m → ℕ := fun p =>
    if A p.1 && A' p.2 then (planHits q m p.1 p.2).value else planPaths q m with hf
  have D0 : (0 : ℝ) < planPaths q m := by exact_mod_cast planPaths_pos hq m
  have cost (a b : Plan q m) :
      planCost q m a b = ((planHits q m a b).value : ℝ) / planPaths q m := by
    rw [planHits_value hq, mul_div_cancel_right₀ _ D0.ne']
  have value {a b : Plan q m} (ha : A a = true) (hb : A' b = true) :
      f (a, b) = (planHits q m a b).value := by simp [hf, ha, hb]
  have below {a b : Plan q m} (ha : A a = true) (hb : A' b = true) :
      Finset.univ.fold min (planPaths q m) f ≤ (planHits q m a b).value :=
    Finset.fold_min_le _ |>.mpr (Or.inr ⟨(a, b), Finset.mem_univ _, (value ha hb).le⟩)
  obtain ⟨_, a₀, ha₀, b₀, hb₀, -⟩ := nonempty
  have attained : ∃ a b, A a = true ∧ A' b = true ∧
      (planHits q m a b).value ≤ Finset.univ.fold min (planPaths q m) f := by
    by_cases top : planPaths q m ≤ Finset.univ.fold min (planPaths q m) f
    · exact ⟨a₀, b₀, ha₀, hb₀, (planHits_le hq m a₀ b₀).trans top⟩
    · rcases (Finset.fold_min_le _).mp (le_refl (Finset.univ.fold min (planPaths q m) f)) with
        h | ⟨⟨a, b⟩, -, h⟩
      · exact absurd h top
      · by_cases both : (A a && A' b) = true
        · rw [Bool.and_eq_true] at both
          exact ⟨a, b, both.1, both.2, (value both.1 both.2).symm.trans_le h⟩
        · rw [show f (a, b) = planPaths q m from ite_eq_right both] at h
          exact absurd h top
  constructor
  · obtain ⟨a, b, ha, hb, le⟩ := attained
    exact ⟨a, ha, b, hb, by rw [cost, le_antisymm le (below ha hb)]⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [cost]
    have := below ha hb
    gcongr

/-- The greatest number over all pairs, with `0` in place of a pair that is not accepted, belongs to
the greatest cost of two accepted plans. -/
theorem isGreatest_sup_planHits (hq : ∀ l, 0 < q (l + 1)) {m : ℕ} {A A' : Plan q m → Bool}
    (nonempty : (image2 (planCost q m) {a | A a = true} {a | A' a = true}).Nonempty) :
    IsGreatest (image2 (planCost q m) {a | A a = true} {a | A' a = true})
      (((Finset.univ.sup fun p : Plan q m × Plan q m =>
        if A p.1 && A' p.2 then (planHits q m p.1 p.2).value else 0 : ℕ) : ℝ) /
        planPaths q m) := by
  set f : Plan q m × Plan q m → ℕ := fun p =>
    if A p.1 && A' p.2 then (planHits q m p.1 p.2).value else 0 with hf
  have D0 : (0 : ℝ) < planPaths q m := by exact_mod_cast planPaths_pos hq m
  have cost (a b : Plan q m) :
      planCost q m a b = ((planHits q m a b).value : ℝ) / planPaths q m := by
    rw [planHits_value hq, mul_div_cancel_right₀ _ D0.ne']
  have value {a b : Plan q m} (ha : A a = true) (hb : A' b = true) :
      f (a, b) = (planHits q m a b).value := by simp [hf, ha, hb]
  have above {a b : Plan q m} (ha : A a = true) (hb : A' b = true) :
      (planHits q m a b).value ≤ Finset.univ.sup f :=
    (value ha hb).symm.trans_le (Finset.le_sup (Finset.mem_univ _))
  obtain ⟨_, a₀, ha₀, b₀, hb₀, -⟩ := nonempty
  have attained : ∃ a b, A a = true ∧ A' b = true ∧
      Finset.univ.sup f ≤ (planHits q m a b).value := by
    obtain ⟨⟨a, b⟩, -, h⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨(a₀, b₀), Finset.mem_univ _⟩ f
    by_cases both : (A a && A' b) = true
    · rw [Bool.and_eq_true] at both
      exact ⟨a, b, both.1, both.2, h.trans_le (value both.1 both.2).le⟩
    · refine ⟨a₀, b₀, ha₀, hb₀, ?_⟩
      rw [h, show f (a, b) = 0 from ite_eq_right both]
      exact Nat.zero_le _
  constructor
  · obtain ⟨a, b, ha, hb, le⟩ := attained
    exact ⟨a, ha, b, hb, by rw [cost, le_antisymm le (above ha hb)]⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [cost]
    have := above ha hb
    gcongr

/-- **The program finds both ends of the range** up to `4 * m / M`. -/
theorem rescueEndsCorrect : RescueEndsCorrect := by
  intro m M hM n K hK g h h' len ne
  have n0 : 0 < n := Fin.pos_iff_nonempty.mpr (hK []).nonempty
  have places := draws_succ_pos m (by omega : 0 < M)
  have bounds (h : List (Fin n)) (b : Fin n) : K h b ∈ Icc (0 : ℚ) 1 := by
    have low : (0 : ℝ) ≤ (K h b : ℝ) := (hK h).nonneg b
    have high : (K h b : ℝ) ≤ 1 := (hK h).le_one b
    exact ⟨by exact_mod_cast low, by exact_mod_cast high⟩
  have accepted (h : List (Fin n)) (a : Plan (draws m M) m) :=
    acceptedPlansCorrect places (by omega : 0 < M) n0 bounds g m h a
  obtain ⟨low, high, least, greatest, isLow, isHigh, isLeast, isGreatest, close, close'⟩ :=
    plansGiveTheRange m M hM hK (g := fun h => if g h then 1 else 0)
      (fun h => by cases g h <;> simp) len ne
      {a | (acceptedPlans (draws m M) M m (historyTree K g m h)).value a = true}
      {a | (acceptedPlans (draws m M) M m (historyTree K g m h')).value a = true}
      (fun a ha => (accepted h a).1 ha) (fun a ha => (accepted h a).2 ha)
      (fun a ha => (accepted h' a).1 ha) (fun a ha => (accepted h' a).2 ha)
  have nonempty := (⟨least, isLeast.1⟩ : Set.Nonempty _)
  refine ⟨low, high, isLow, isHigh, ?_, ?_⟩
  · rw [rescueEnds_value, (isLeast_fold_planHits places nonempty).unique isLeast]
    exact close
  · rw [rescueEnds_value, (isGreatest_sup_planHits places nonempty).unique isGreatest]
    exact close'

end Ends

end WhichStep.Replay
