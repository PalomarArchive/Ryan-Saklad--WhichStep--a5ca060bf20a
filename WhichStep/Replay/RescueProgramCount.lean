module

public import WhichStep.Replay.RescueProgram

/-! # The number of steps of the program for the range of the rescue probability

For a fixed number `m` of steps and a fixed `M` the program `rescueEnds` takes a number of steps
that is at most a constant times a fixed power of the number `n` of tokens. Most of the work is to
mark lists of units. With `P` plans of the next depth there are `(n * M + 1) ^ P` such lists.

* `acceptedPlans_succ_steps_le`, `acceptedPlans_steps_le`: the steps for the plans of one history.
* `acceptedPlans_largest_le`: the numbers that are written down on the way.
* `rescueEndsCount`: the bounds for the whole program.
* `rescueEndsCountByLength`: the same bounds in terms of the length of the input.
-/

@[expose] public section

namespace WhichStep.Replay

open Set
open scoped Finset

/-! ### Steps and numbers of the single operations -/

namespace Counted

variable {α β ι κ : Type}

@[simp] theorem pure_steps (a : α) : (pure a : Counted α).steps = 0 := rfl

@[simp] theorem bind_steps (x : Counted α) (f : α → Counted β) :
    (x >>= f).steps = x.steps + (f x.value).steps := rfl

@[simp] theorem number_steps (a : ℕ) : (number a).steps = 1 := rfl

@[simp] theorem look_steps (a : α) : (look a).steps = 1 := rfl

@[simp] theorem table_steps [Fintype ι] (f : ι → Counted α) :
    (table f).steps = ∑ i, ((f i).steps + 1) := rfl

@[simp] theorem total_steps [Fintype ι] (f : ι → Counted ℕ) :
    (total f).steps = ∑ i, ((f i).steps + 1) := rfl

@[simp] theorem search_steps [Fintype ι] (f : ι → Counted Bool) :
    (search f).steps = ∑ i, ((f i).steps + 1) := rfl

@[simp] theorem least_steps [Fintype ι] (start : ℕ) (f : ι → Counted ℕ) :
    (least start f).steps = ∑ i, ((f i).steps + 1) := rfl

@[simp] theorem greatest_steps [Fintype ι] (f : ι → Counted ℕ) :
    (greatest f).steps = ∑ i, ((f i).steps + 1) := rfl

@[simp] theorem mark_steps [Fintype ι] [Fintype κ] [DecidableEq κ] (T : κ → Bool)
    (f : ι → Counted (Option κ)) :
    (mark T f).steps = Fintype.card κ + ∑ i, ((f i).steps + 1) := rfl

/-- If every round takes at most `B` steps, then a loop over a list takes at most `B + 1` steps for
each entry. -/
theorem rounds_steps_le {f : ι → α → Counted α} {B : ℕ} (h : ∀ i a, (f i a).steps ≤ B)
    (L : List ι) (a : α) : (rounds f L a).steps ≤ L.length * (B + 1) := by
  induction L generalizing a with
  | nil => simp [rounds]
  | cons i L ih =>
    have here := h i a
    have rest := ih (f i a).value
    simp only [rounds, List.length_cons, add_mul, one_mul]
    omega

/-- A table writes down at most `B`, if it has at most `B` cells and no cell needs more. -/
theorem table_largest_le [Fintype ι] {f : ι → Counted α} {B : ℕ} (card : Fintype.card ι ≤ B)
    (h : ∀ i, (f i).largest ≤ B) : (table f).largest ≤ B :=
  max_le card (Finset.sup_le fun i _ => h i)

/-- A sum writes down at most `B`, if it has at most `B` terms, its value is at most `B` and no term
needs more. -/
theorem total_largest_le [Fintype ι] {f : ι → Counted ℕ} {B : ℕ} (sum : ∑ i, (f i).value ≤ B)
    (card : Fintype.card ι ≤ B) (h : ∀ i, (f i).largest ≤ B) : (total f).largest ≤ B :=
  max_le sum (max_le card (Finset.sup_le fun i _ => h i))

/-- A search writes down at most `B`, if it asks at most `B` questions and no question needs
more. -/
theorem search_largest_le [Fintype ι] {f : ι → Counted Bool} {B : ℕ} (card : Fintype.card ι ≤ B)
    (h : ∀ i, (f i).largest ≤ B) : (search f).largest ≤ B :=
  max_le card (Finset.sup_le fun i _ => h i)

/-- A loop over a list writes down at most `B`, if no round needs more. -/
theorem rounds_largest_le {f : ι → α → Counted α} {B : ℕ} (h : ∀ i a, (f i a).largest ≤ B)
    (L : List ι) (a : α) : (rounds f L a).largest ≤ B := by
  induction L generalizing a with
  | nil => exact Nat.zero_le _
  | cons i L ih => exact max_le (h i a) (ih _)

end Counted

open Counted

/-! ### Lists of units -/

section Lists

variable {X : Type} [Fintype X] [DecidableEq X] {N : ℕ}

theorem give_steps (s : ℕ) (y : X → Fin (N + 1)) (a : X) :
    (give s y a).steps = 2 * Fintype.card X + 2 := by
  simp only [give, bind_steps, number_steps, table_steps, look_steps, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  ring

/-- One token takes a number of steps that depends only on the number `P` of plans and on the number
`C` of lists of units. -/
theorem addToken_steps (s : ℕ) (ok : X → Bool) (T : (X → Fin (N + 1)) → Bool) :
    (addToken s ok T).steps = Fintype.card (X → Fin (N + 1)) +
      Fintype.card (X → Fin (N + 1)) * Fintype.card X * (2 * Fintype.card X + 6) := by
  simp only [addToken, mark_steps, bind_steps, look_steps, give_steps, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Fintype.card_prod]
  ring

/-- The steps for the test whether a plan with `Q` places is covered. -/
theorem covers_steps {Q : ℕ} (n : ℕ) (T : (X → Fin (N + 1)) → Bool) (a : Fin Q → X) :
    (covers n T a).steps = Fintype.card X * (2 * Q + 1) + 3 +
      Fintype.card (X → Fin (N + 1)) * (4 * Fintype.card X + 4) := by
  simp only [covers, table_steps, total_steps, search_steps, bind_steps, look_steps, number_steps,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fin]
  ring

variable {B : ℕ}

theorem addToken_largest_le {s : ℕ} (hs : s ≤ N) (ok : X → Bool) (T : (X → Fin (N + 1)) → Bool)
    (cells : Fintype.card (X → Fin (N + 1)) * Fintype.card X ≤ B) (plans : Fintype.card X ≤ B)
    (lists : Fintype.card (X → Fin (N + 1)) ≤ B) (double : 2 * N ≤ B) :
    (addToken s ok T).largest ≤ B := by
  refine max_le lists
    (max_le ((Fintype.card_prod _ _).trans_le cells) (Finset.sup_le fun p _ => ?_))
  have y := (p.1 p.2).2
  refine max_le (Nat.zero_le _) (max_le (Nat.zero_le _) (max_le ?_ (Nat.zero_le _)))
  refine max_le (show (p.1 p.2 : ℕ) + s ≤ B by omega) (max_le ?_ ?_)
  · exact (min_le_right _ _).trans (by omega : N ≤ B)
  · exact table_largest_le plans fun _ => Nat.zero_le _

theorem covers_largest_le {Q : ℕ} (n : ℕ) (T : (X → Fin (N + 1)) → Bool) (a : Fin Q → X)
    (plans : Fintype.card X ≤ B) (lists : Fintype.card (X → Fin (N + 1)) ≤ B) (places : Q ≤ B)
    (one : N * Q ≤ B) (all : Fintype.card X * (N * Q) + 2 * n * Q ≤ B) (double : 2 * n ≤ B) :
    (covers n T a).largest ≤ B := by
  have count (x : X) : ∑ j, (look (if a j = x then 1 else 0) : Counted ℕ).value ≤ Q := by
    calc _ ≤ ∑ _j : Fin Q, 1 := Finset.sum_le_sum fun j _ => by
          simp only [look_value]
          split <;> simp
      _ = Q := by simp
  refine max_le (table_largest_le plans fun x => total_largest_le ((count x).trans places)
    ((Fintype.card_fin Q).trans_le places) fun j => Nat.zero_le _) ?_
  refine max_le one (max_le double (max_le (show 2 * n * Q ≤ B by omega) ?_))
  refine search_largest_le lists fun y => max_le (Nat.zero_le _) ?_
  have units (x : X) : (y x : ℕ) * Q ≤ N * Q := Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (y x).2)
  have sum : ∑ x, min ((y x : ℕ) * Q)
      ((∑ j, (look (if a j = x then 1 else 0) : Counted ℕ).value) * N) ≤
        Fintype.card X * (N * Q) := by
    calc _ ≤ ∑ _x : X, N * Q := Finset.sum_le_sum fun x _ => (min_le_left _ _).trans (units x)
      _ = _ := by simp
  refine max_le (total_largest_le (sum.trans (by omega)) plans fun x => ?_)
    (max_le ((Nat.add_le_add_right sum _).trans all) (Nat.zero_le _))
  refine max_le ((units x).trans one) (max_le ?_ ((min_le_left _ _).trans ((units x).trans one)))
  calc _ ≤ Q * N := Nat.mul_le_mul_right _ (count x)
    _ ≤ B := (Nat.mul_comm _ _).trans_le one

end Lists

/-! ### The plans of one history -/

section Accepted

variable {q : ℕ → ℕ} {M n : ℕ}

/-- The number of lists of units is a power whose exponent is the number of plans. -/
theorem card_lists (q : ℕ → ℕ) (l N : ℕ) :
    Fintype.card (Plan q l → Fin (N + 1)) = (N + 1) ^ planCount q l := by
  rw [Fintype.card_fun, Fintype.card_fin, card_plan]

/-- There are at least two plans of each depth. -/
theorem two_le_planCount (hq : ∀ l, 0 < q (l + 1)) (l : ℕ) : 2 ≤ planCount q l := by
  induction l with
  | zero => exact le_rfl
  | succ l ih => exact ih.trans (Nat.le_self_pow (hq l).ne' _)

/-- A plan with one more step to go has at least as many values. -/
theorem planCount_pred_le (hq : ∀ l, 0 < q (l + 1)) (l : ℕ) :
    planCount q (l - 1) ≤ planCount q l := by
  rcases l with _ | l
  · exact le_rfl
  · exact Nat.le_self_pow (hq l).ne' _

/-- The parts of `acceptedPlans` with a token left. -/
theorem acceptedPlans_succ_steps (l : ℕ) (t : HistoryTree n (l + 1)) :
    ∃ (empty : (Plan q l → Fin (n * M + 1)) → Bool) (marked : (Plan q l → Fin (n * M + 1)) → Bool),
      (acceptedPlans q M (l + 1) t).steps =
        1 + (∑ b : Fin n, ((unitsOf (n * M) (t b).1).steps + 1) +
        (∑ b : Fin n, ((acceptedPlans q M l (t b).2).steps + 1) +
        (∑ _y : Plan q l → Fin (n * M + 1), ((∑ _x : Plan q l, (1 + 1)) + 1 + 1) +
        ((rounds (fun b T => addToken (unitsOf (n * M) (t b).1).value
          (acceptedPlans q M l (t b).2).value T) (List.finRange n) empty).steps +
        ∑ a : Plan q (l + 1), ((covers n marked a.place).steps + 1))))) :=
  ⟨_, _, rfl⟩

/-- The sum of the steps of all parts, for `P` plans of depth `l`, `P'` plans of depth `l + 1`, `Q`
places and `C` lists of units. -/
theorem steps_arith {n S P P' Q C : ℕ} (hP : 2 ≤ P) (hP' : 0 < P') (hQ : 0 < Q) (hC : 0 < C) :
    1 + (n * (4 + 1) + (n * (S + 1) + (C * (P * (1 + 1) + 1 + 1) +
      (n * (C + C * P * (2 * P + 6) + 1) +
        P' * (P * (2 * Q + 1) + 3 + C * (4 * P + 4) + 1))))) ≤
      n * S + 20 * P ^ 2 * P' * Q * ((n + 1) * C) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hP
  obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le' hP'
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hQ
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hC
  ring_nf
  omega

/-- **The steps for one history.** Let every history with one more token take at most `S` steps.
With `P` plans of depth `l`, `P'` plans of depth `l + 1`, `Q` places and `C` lists of units, the
steps are at most `n * S + 20 * P ^ 2 * P' * Q * ((n + 1) * C)`. -/
theorem acceptedPlans_succ_steps_le (hq : ∀ l, 0 < q (l + 1)) (l : ℕ) (t : HistoryTree n (l + 1))
    {S : ℕ} (hS : ∀ b, (acceptedPlans q M l (t b).2).steps ≤ S) :
    (acceptedPlans q M (l + 1) t).steps ≤ n * S + 20 * planCount q l ^ 2 * planCount q (l + 1) *
      q (l + 1) * ((n + 1) * (n * M + 1) ^ planCount q l) := by
  obtain ⟨empty, marked, eq⟩ := acceptedPlans_succ_steps (q := q) (M := M) l t
  have units (b : Fin n) : (unitsOf (n * M) (t b).1).steps = 4 := rfl
  have later : ∑ b : Fin n, ((acceptedPlans q M l (t b).2).steps + 1) ≤ n * (S + 1) := by
    calc _ ≤ ∑ _b : Fin n, (S + 1) := Finset.sum_le_sum fun b _ => Nat.add_le_add_right (hS b) 1
      _ = _ := by simp
  have loop := rounds_steps_le (fun (b : Fin n) T => (addToken_steps (unitsOf (n * M) (t b).1).value
    (acceptedPlans q M l (t b).2).value T).le) (List.finRange n) empty
  rw [List.length_finRange] at loop
  simp only [units, covers_steps, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Fintype.card_fin, card_plan, card_lists] at eq loop
  rw [eq]
  refine le_trans ?_ (steps_arith (S := S) (two_le_planCount hq l) (planCount_pos q (l + 1)) (hq l)
    (pow_pos (Nat.succ_pos (n * M)) (planCount q l)))
  exact add_le_add le_rfl (add_le_add le_rfl
    (add_le_add later (add_le_add le_rfl (add_le_add loop le_rfl))))

/-- **The steps for one history, closed form.** They are at most a factor that does not depend on
the number `n` of tokens times a power of `n + 1`. -/
theorem acceptedPlans_steps_le (hq : ∀ l, 0 < q (l + 1)) (hM : 0 < M) (l : ℕ)
    (t : HistoryTree n l) : (acceptedPlans q M l t).steps ≤
      acceptFactor q M l * (n + 1) ^ (l + planCount q (l - 1)) := by
  induction l with
  | zero =>
    have steps : (acceptedPlans q M 0 t).steps = 4 := rfl
    rw [steps]
    exact Nat.le_mul_of_pos_right 4 (pow_pos (Nat.succ_pos n) _)
  | succ l ih =>
    refine (acceptedPlans_succ_steps_le hq l t fun b => ih (t b).2).trans ?_
    set P := planCount q l
    set F := 20 * P ^ 2 * planCount q (l + 1) * q (l + 1)
    have lists : (n * M + 1) ^ P ≤ M ^ P * (n + 1) ^ P := by
      rw [← mul_pow]
      refine Nat.pow_le_pow_left ?_ P
      calc n * M + 1 ≤ n * M + M := by omega
        _ = M * (n + 1) := by ring
    have one : n * (acceptFactor q M l * (n + 1) ^ (l + planCount q (l - 1))) ≤
        acceptFactor q M l * (n + 1) ^ (l + 1 + P) := by
      calc _ ≤ (n + 1) * (acceptFactor q M l * (n + 1) ^ (l + planCount q (l - 1))) :=
            Nat.mul_le_mul_right _ (Nat.le_succ n)
        _ = acceptFactor q M l * (n + 1) ^ (l + 1 + planCount q (l - 1)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n)
            (Nat.add_le_add_left (planCount_pred_le hq l) _))
    have two : F * ((n + 1) * (n * M + 1) ^ P) ≤ F * M ^ P * (n + 1) ^ (l + 1 + P) := by
      calc _ ≤ F * ((n + 1) * (M ^ P * (n + 1) ^ P)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lists)
        _ = F * M ^ P * (n + 1) ^ (1 + P) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega))
    calc _ ≤ acceptFactor q M l * (n + 1) ^ (l + 1 + P) + F * M ^ P * (n + 1) ^ (l + 1 + P) :=
          Nat.add_le_add one two
      _ = _ := by
        rw [← add_mul]
        rfl

/-- The numbers for one history, one after the other. The number `B` is a common bound. -/
theorem acceptedPlans_succ_largest_le (l : ℕ) (t : HistoryTree n (l + 1)) {B : ℕ}
    (units : ∀ b, (unitsOf (n * M) (t b).1).largest ≤ B)
    (later : ∀ b, (acceptedPlans q M l (t b).2).largest ≤ B)
    (cells : (n * M + 1) ^ planCount q l * planCount q l ≤ B) (tokens : 2 * n ≤ B)
    (double : 2 * (n * M) ≤ B)
    (cover : planCount q l * (n * M * q (l + 1)) + 2 * n * q (l + 1) ≤ B)
    (plans : planCount q (l + 1) ≤ B) (places : q (l + 1) ≤ B) :
    (acceptedPlans q M (l + 1) t).largest ≤ B := by
  have lists : Fintype.card (Plan q l → Fin (n * M + 1)) ≤ B := by
    rw [card_lists]
    exact (Nat.le_mul_of_pos_right _ (planCount_pos q l)).trans cells
  have next : Fintype.card (Plan q l) ≤ B := by
    rw [card_plan]
    exact (Nat.le_mul_of_pos_left _ (pow_pos (Nat.succ_pos _) _)).trans cells
  have pairs : Fintype.card (Plan q l → Fin (n * M + 1)) * Fintype.card (Plan q l) ≤ B := by
    rwa [card_lists, card_plan]
  have one : n * M * q (l + 1) ≤ B :=
    (Nat.le_mul_of_pos_left _ (planCount_pos q l)).trans ((Nat.le_add_right _ _).trans cover)
  have few : Fintype.card (Fin n) ≤ B := by
    rw [Fintype.card_fin]
    omega
  rw [acceptedPlans]
  refine max_le (show n * M ≤ B by omega) (max_le (table_largest_le few units)
    (max_le (table_largest_le few later) (max_le ?_ (max_le ?_ ?_))))
  · exact table_largest_le lists fun y =>
      max_le (search_largest_le next fun _ => Nat.zero_le _) (Nat.zero_le _)
  · exact rounds_largest_le (fun b T => addToken_largest_le (min_le_right _ _) _ T pairs next lists
      double) _ _
  · exact table_largest_le ((card_plan q (l + 1)).trans_le plans) fun a =>
      covers_largest_le n _ a.place next lists places one (by rwa [card_plan]) tokens

/-- All numbers for one history are small multiples of one product. -/
theorem numbers_arith {n N P P' Q C : ℕ} (hP : 2 ≤ P) (hP' : 0 < P') (hQ : 0 < Q) (hn : n ≤ N)
    (hC : N + 1 ≤ C) :
    C * P ≤ P ^ 2 * P' * Q * C ∧ 2 * n ≤ P ^ 2 * P' * Q * C ∧ 2 * N ≤ P ^ 2 * P' * Q * C ∧
      P * (N * Q) + 2 * n * Q ≤ P ^ 2 * P' * Q * C ∧ P' ≤ P ^ 2 * P' * Q * C ∧
      Q ≤ P ^ 2 * P' * Q * C ∧ N ≤ P ^ 2 * P' * Q * C := by
  have small : 2 * n * Q ≤ 2 * N * Q := by gcongr
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hP
  obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le' hP'
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hQ
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hC
  have two : 2 * n ≤ 2 * N := by omega
  refine ⟨?_, two.trans ?_, ?_, (Nat.add_le_add_left small _).trans ?_, ?_, ?_, ?_⟩ <;>
    ring_nf <;> omega

/-- **The numbers for one history, closed form.** If the numerators and denominators in the tables
are at most `D`, then no number is larger than `D` times a factor that does not depend on `n` times
a power of `n + 1`. -/
theorem acceptedPlans_largest_le (hq : ∀ l, 0 < q (l + 1)) (hM : 0 < M) {D : ℕ} (hD : 0 < D) (l : ℕ)
    (t : HistoryTree n l) (numbers : HistoryTree.NumbersAtMost D l t) :
    (acceptedPlans q M l t).largest ≤
      D * (acceptFactor q M l * (n + 1) ^ planCount q (l - 1)) := by
  induction l with
  | zero =>
    have value : (acceptedPlans q M 0 t).largest ≤ 2 :=
      table_largest_le (ι := Bool) le_rfl fun _ => Nat.zero_le _
    have pos : 0 < D * (n + 1) ^ planCount q (0 - 1) := Nat.mul_pos hD (pow_pos (Nat.succ_pos n) _)
    calc _ ≤ 4 * (D * (n + 1) ^ planCount q (0 - 1)) := by omega
      _ = _ := by
        rw [acceptFactor]
        ring
  | succ l ih =>
    set P := planCount q l with hPdef
    set P' := planCount q (l + 1) with hP'def
    set Q := q (l + 1) with hQdef
    set B := D * (acceptFactor q M (l + 1) * (n + 1) ^ planCount q (l + 1 - 1)) with hB
    have lists : (n * M + 1) ^ P ≤ M ^ P * (n + 1) ^ P := by
      rw [← mul_pow]
      refine Nat.pow_le_pow_left ?_ P
      calc n * M + 1 ≤ n * M + M := by omega
        _ = M * (n + 1) := by ring
    have split : B = D * (acceptFactor q M l * (n + 1) ^ P) +
        D * (20 * P ^ 2 * P' * Q * (M ^ P * (n + 1) ^ P)) := by
      simp only [hB, acceptFactor, Nat.add_sub_cancel, ← hPdef, ← hP'def, ← hQdef]
      ring
    have product : D * (P ^ 2 * P' * Q * (n * M + 1) ^ P) ≤ B := by
      calc _ ≤ D * (P ^ 2 * P' * Q * (M ^ P * (n + 1) ^ P)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lists)
        _ ≤ 20 * (D * (P ^ 2 * P' * Q * (M ^ P * (n + 1) ^ P))) :=
            Nat.le_mul_of_pos_left _ (by simp)
        _ = D * (20 * P ^ 2 * P' * Q * (M ^ P * (n + 1) ^ P)) := by ring
        _ ≤ B := by rw [split]; exact Nat.le_add_left _ _
    have base : n * M + 1 ≤ (n * M + 1) ^ P := Nat.le_self_pow (planCount_pos q l).ne' _
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := numbers_arith (two_le_planCount hq l)
      (planCount_pos q (l + 1)) (hq l) (Nat.le_mul_of_pos_right n hM) base
    have up {x : ℕ} (h : x ≤ P ^ 2 * P' * Q * (n * M + 1) ^ P) : x ≤ B :=
      h.trans ((Nat.le_mul_of_pos_left _ hD).trans product)
    refine acceptedPlans_succ_largest_le l t (fun b => ?_) (fun b => ?_) (up h1) (up h2) (up h3)
      (up h4) (up h5) (up h6)
    · have num : (t b).1.num.toNat * (n * M) ≤ B :=
        (Nat.mul_le_mul (numbers b).1 h7).trans product
      exact max_le (Nat.zero_le _) (max_le num (max_le ((Nat.div_le_self _ _).trans num)
        ((min_le_right _ _).trans (up h7))))
    · refine (ih (t b).2 (numbers b).2.2).trans ?_
      rw [split]
      refine le_trans ?_ (Nat.le_add_right _ _)
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n)
        (planCount_pred_le hq l)))

end Accepted

/-! ### The whole program -/

section Program

variable {q : ℕ → ℕ}

/-- The steps to count the ways to draw the places of two plans. -/
theorem planHits_steps (l : ℕ) (a b : Plan q l) : (planHits q l a b).steps = hitSteps q l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have steps : (planHits q (l + 1) a b).steps =
        ∑ j, (1 + (1 + (planHits q l (a.place j) (b.place j)).steps) + 1) := rfl
    rw [steps]
    simp only [ih, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hitSteps]
    ring

/-- No number on the way is larger than the number of all ways. -/
theorem planHits_largest_le (hq : ∀ l, 0 < q (l + 1)) (l : ℕ) (a b : Plan q l) :
    (planHits q l a b).largest ≤ planPaths q l := by
  induction l with
  | zero => exact Nat.zero_le _
  | succ l ih =>
    have value := planHits_le hq (l + 1) a b
    rw [planHits]
    rw [planHits] at value
    refine total_largest_le value ?_ fun j =>
      max_le (Nat.zero_le _) (max_le (Nat.zero_le _) ((ih _ _).trans ?_))
    · rw [Fintype.card_fin, planPaths_succ]
      exact Nat.le_mul_of_pos_left _ (planPaths_pos hq l)
    · rw [planPaths_succ]
      exact Nat.le_mul_of_pos_right _ (hq l)

/-- It takes at least as many steps to count as there are ways. -/
theorem planPaths_le_hitSteps (q : ℕ → ℕ) (l : ℕ) : planPaths q l ≤ hitSteps q l := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    rw [planPaths_succ, hitSteps, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (ih.trans (Nat.le_add_right _ _))

/-- **The steps of the whole program.** -/
theorem rescueEnds_steps_le (m : ℕ) {M n : ℕ} (hM : 0 < M) (t t' : HistoryTree n m) :
    (rescueEnds m M t t').steps ≤
      stepFactor m M * (n + 1) ^ (m + planCount (draws m M) (m - 1)) := by
  have places := draws_succ_pos m hM
  have steps : (rescueEnds m M t t').steps = (acceptedPlans (draws m M) M m t).steps +
      ((acceptedPlans (draws m M) M m t').steps +
        (∑ p : Plan (draws m M) m × Plan (draws m M) m,
          (1 + (1 + ((planHits (draws m M) m p.1 p.2).steps + 1)) + 1) +
        (∑ p : Plan (draws m M) m × Plan (draws m M) m,
          (1 + (1 + ((planHits (draws m M) m p.1 p.2).steps + 1)) + 1) + 0))) := rfl
  rw [steps]
  simp only [planHits_steps, Finset.sum_const, Finset.card_univ, Fintype.card_prod, card_plan,
    smul_eq_mul]
  have one := acceptedPlans_steps_le places hM m t
  have two := acceptedPlans_steps_le places hM m t'
  have pos : 1 ≤ (n + 1) ^ (m + planCount (draws m M) (m - 1)) :=
    Nat.one_le_iff_ne_zero.mpr (pow_pos (Nat.succ_pos n) _).ne'
  have three := Nat.le_mul_of_pos_right
    (2 * planCount (draws m M) m ^ 2 * (hitSteps (draws m M) m + 4)) pos
  rw [stepFactor, add_mul]
  calc _ = (acceptedPlans (draws m M) M m t).steps + (acceptedPlans (draws m M) M m t').steps +
        2 * planCount (draws m M) m ^ 2 * (hitSteps (draws m M) m + 4) := by ring
    _ ≤ acceptFactor (draws m M) M m * (n + 1) ^ (m + planCount (draws m M) (m - 1)) +
          acceptFactor (draws m M) M m * (n + 1) ^ (m + planCount (draws m M) (m - 1)) +
        2 * planCount (draws m M) m ^ 2 * (hitSteps (draws m M) m + 4) *
          (n + 1) ^ (m + planCount (draws m M) (m - 1)) := by gcongr
    _ = _ := by ring

/-- **The numbers of the whole program.** -/
theorem rescueEnds_largest_le (m : ℕ) {M n D : ℕ} (hM : 0 < M) (hD : 0 < D)
    (t t' : HistoryTree n m) (ht : HistoryTree.NumbersAtMost D m t)
    (ht' : HistoryTree.NumbersAtMost D m t') :
    (rescueEnds m M t t').largest ≤
      D * (stepFactor m M * (n + 1) ^ planCount (draws m M) (m - 1)) := by
  have places := draws_succ_pos m hM
  set B := D * (stepFactor m M * (n + 1) ^ planCount (draws m M) (m - 1)) with hB
  have pos : 0 < D * (n + 1) ^ planCount (draws m M) (m - 1) :=
    Nat.mul_pos hD (pow_pos (Nat.succ_pos n) _)
  have fixed {x : ℕ} (h : x ≤ stepFactor m M) : x ≤ B := by
    calc x ≤ stepFactor m M * (D * (n + 1) ^ planCount (draws m M) (m - 1)) :=
          h.trans (Nat.le_mul_of_pos_right _ pos)
      _ = B := by
        rw [hB]
        ring
  have accept : acceptFactor (draws m M) M m ≤ stepFactor m M := by
    rw [stepFactor]
    omega
  have square : planCount (draws m M) m ^ 2 ≤ stepFactor m M := by
    rw [stepFactor]
    nlinarith [Nat.zero_le (planCount (draws m M) m ^ 2 * hitSteps (draws m M) m),
      Nat.zero_le (acceptFactor (draws m M) M m)]
  have paths : planPaths (draws m M) m ≤ stepFactor m M := by
    refine (planPaths_le_hitSteps (draws m M) m).trans ?_
    have one : 1 ≤ planCount (draws m M) m ^ 2 :=
      Nat.one_le_iff_ne_zero.mpr (pow_pos (planCount_pos _ _) _).ne'
    rw [stepFactor]
    nlinarith [Nat.mul_le_mul_right (hitSteps (draws m M) m) one,
      Nat.zero_le (acceptFactor (draws m M) M m)]
  have table (t : HistoryTree n m) (ht : HistoryTree.NumbersAtMost D m t) :
      (acceptedPlans (draws m M) M m t).largest ≤ B :=
    (acceptedPlans_largest_le places hM hD m t ht).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ accept))
  have pairs : Fintype.card (Plan (draws m M) m × Plan (draws m M) m) ≤ B := by
    rw [Fintype.card_prod, card_plan, ← sq]
    exact fixed square
  have hits (p : Plan (draws m M) m × Plan (draws m M) m) :
      (planHits (draws m M) m p.1 p.2).largest ≤ B :=
    (planHits_largest_le places m p.1 p.2).trans (fixed paths)
  refine max_le (table t ht) (max_le (table t' ht') (max_le ?_ (max_le ?_ (Nat.zero_le _))))
  · exact max_le (fixed paths) (max_le pairs (Finset.sup_le fun p _ =>
      max_le (Nat.zero_le _) (max_le (Nat.zero_le _) (max_le (hits p) (Nat.zero_le _)))))
  · exact max_le pairs (Finset.sup_le fun p _ =>
      max_le (Nat.zero_le _) (max_le (Nat.zero_le _) (max_le (hits p) (Nat.zero_le _))))

/-- **The program takes a number of steps that is polynomial in the input for fixed `m` and `M`**,
and so is the length of its numbers. -/
theorem rescueEndsCount : RescueEndsCount := by
  intro m M hM n D hD t t' ht ht'
  refine ⟨rescueEnds_steps_le m hM t t', ?_⟩
  refine (Nat.size_le_size (rescueEnds_largest_le m hM hD t t' ht ht')).trans ?_
  rw [Nat.size_le]
  have one := Nat.lt_size_self D
  have two := Nat.lt_size_self (stepFactor m M)
  have three : (n + 1) ^ planCount (draws m M) (m - 1) <
      2 ^ (planCount (draws m M) (m - 1) * (n + 1).size) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_size_self _) (planCount_pos _ _).ne'
  calc _ < 2 ^ D.size * (2 ^ (stepFactor m M).size *
        2 ^ (planCount (draws m M) (m - 1) * (n + 1).size)) :=
        Nat.mul_lt_mul'' one (Nat.mul_lt_mul'' two three)
    _ = _ := by
      rw [← pow_add, ← pow_add]
      congr 1
      ring

/-- If the tables are not longer than `L` digits, then all numbers in them are at most `2 ^ L`. -/
theorem HistoryTree.numbersAtMost_of_length_le {n L : ℕ} : ∀ (l : ℕ) (t : HistoryTree n l),
    HistoryTree.length l t ≤ L → HistoryTree.NumbersAtMost (2 ^ L) l t
  | 0, _, _ => trivial
  | l + 1, t, le => fun b => by
    have part : (t b).1.num.toNat.size + (t b).1.den.size + HistoryTree.length l (t b).2 ≤ L :=
      (Finset.single_le_sum (f := fun b => (t b).1.num.toNat.size + (t b).1.den.size +
        HistoryTree.length l (t b).2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans le
    exact ⟨(Nat.size_le.mp (by omega)).le, (Nat.size_le.mp (by omega)).le,
      HistoryTree.numbersAtMost_of_length_le l _ (by omega)⟩

/-- With at least one step left the tables have at least one digit for every token. -/
theorem HistoryTree.card_le_length {n : ℕ} (l : ℕ) (t : HistoryTree n (l + 1)) :
    n ≤ HistoryTree.length (l + 1) t := by
  calc n = ∑ _b : Fin n, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun b _ => by
      have := Nat.size_pos.mpr (t b).1.den_pos
      omega

/-- **The program takes a number of steps that is at most a polynomial in the length of its input**,
for fixed `m` and `M`, and so is the length of its numbers. -/
theorem rescueEndsCountByLength : RescueEndsCountByLength := by
  intro m M hM n t t'
  set L := HistoryTree.length m t + HistoryTree.length m t' with hL
  have key (k : ℕ) (r r' : HistoryTree k m) (same : rescueEnds m M r r' = rescueEnds m M t t')
      (hr : HistoryTree.NumbersAtMost (2 ^ L) m r) (hr' : HistoryTree.NumbersAtMost (2 ^ L) m r')
      (hk : k ≤ L) : (rescueEnds m M t t').steps ≤
        stepFactor m M * (L + 1) ^ (m + planCount (draws m M) (m - 1)) ∧
      (rescueEnds m M t t').largest.size ≤
        (planCount (draws m M) (m - 1) + 1) * (L + 1) + (stepFactor m M).size := by
    obtain ⟨steps, digits⟩ := rescueEndsCount m M hM (by positivity) r r' hr hr'
    rw [same] at steps digits
    have short : (k + 1).size ≤ L + 1 := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
    refine ⟨steps.trans (by gcongr), digits.trans ?_⟩
    rw [Nat.size_pow]
    calc _ ≤ L + 1 + planCount (draws m M) (m - 1) * (L + 1) + (stepFactor m M).size := by gcongr
      _ = _ := by ring
  have small := HistoryTree.numbersAtMost_of_length_le m t (Nat.le_add_right _ _ : _ ≤ L)
  have small' := HistoryTree.numbersAtMost_of_length_le m t' (Nat.le_add_left _ _ : _ ≤ L)
  rcases m with _ | m
  · exact key 0 t t' rfl trivial trivial (Nat.zero_le _)
  · exact key n t t' rfl small small'
      ((HistoryTree.card_le_length m t).trans (Nat.le_add_right _ _))

end Program

end WhichStep.Replay
