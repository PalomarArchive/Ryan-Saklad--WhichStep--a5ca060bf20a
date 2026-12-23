module

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Tactic
public import WhichStep.Structural.CorollariesExample

/-! # An average score for the influence of a variable

A score for `x` as a cause of `y` can average over what is held. Draw how many of the variables
other than `x` and `y` are held, each number with the same chance, and then draw which ones.
Hold them at their actual values, and give `x` another value. The score of `x` is the chance
that `y` changes (`averageScore`).

This score depends on the added variables. Take the lamp with a third switch that is connected
to nothing. Add `k` variables that are on if this switch is off, and let the lamp also need this
switch or all of the added variables. The new model refines the old one. The third switch has the
score `k / (k + 1)` in it, and the two other switches have the score `0` (`copies_scores`). With
one added variable the score of the third switch is `1 / 2` (`one_copy_scores`).

The reason is a fact about random sets. If the number of members is uniform and then the set is
uniform, then the set misses `k` given elements with probability `1 / (k + 1)`
(`chanceOfSet_disjoint`).
-/

@[expose] public section

namespace WhichStep.Joint

open Finset Structural

/-! ## Random sets with a random number of members -/

section Sets

variable {α : Type*} {A T : Finset α} {p q : Finset α → Prop}

open Classical in
/-- Let `n` be the number of members of `A`. Draw a number from `0` to `n`, each with the same
chance, and then a subset of `A` with this number of members, each with the same chance. This is
the **chance that the drawn set has the property** `p`. -/
noncomputable def chanceOfSet (A : Finset α) (p : Finset α → Prop) : ℝ :=
  (∑ m ∈ range (#A + 1), (#{S ∈ powersetCard m A | p S} : ℝ) / (#A).choose m) / (#A + 1)

/-- It does not matter how the property is decided. -/
theorem chanceOfSet_eq [DecidablePred p] : chanceOfSet A p =
    (∑ m ∈ range (#A + 1), (#{S ∈ powersetCard m A | p S} : ℝ) / (#A).choose m) / (#A + 1) := by
  unfold chanceOfSet
  congr!

/-- Only the subsets of `A` matter. -/
theorem chanceOfSet_congr (h : ∀ S ⊆ A, (p S ↔ q S)) : chanceOfSet A p = chanceOfSet A q := by
  classical
  unfold chanceOfSet
  congr 1
  refine sum_congr rfl fun m _ => ?_
  rw [filter_congr fun S hS => h S (mem_powersetCard.mp hS).1]

/-- New names for the elements do not change the chance. -/
theorem chanceOfSet_map {β : Type*} (g : α ↪ β) (A : Finset α) (p : Finset β → Prop) :
    chanceOfSet (A.map g) p = chanceOfSet A fun S => p (S.map g) := by
  classical
  unfold chanceOfSet
  simp only [card_map, powersetCard_map, filter_map]
  congr!

/-- A property that no subset of `A` has gets the chance `0`. -/
theorem chanceOfSet_never (h : ∀ S ⊆ A, ¬ p S) : chanceOfSet A p = 0 := by
  classical
  unfold chanceOfSet
  rw [sum_eq_zero, zero_div]
  intro m _
  rw [filter_eq_empty_iff.mpr fun S hS => h S (mem_powersetCard.mp hS).1, card_empty,
    Nat.cast_zero, zero_div]

/-- The chances of a property and of its negation add up to one. -/
theorem chanceOfSet_add_not : chanceOfSet A p + chanceOfSet A (fun S => ¬ p S) = 1 := by
  classical
  rw [chanceOfSet_eq, chanceOfSet_eq, ← add_div, ← sum_add_distrib,
    div_eq_one_iff_eq (by positivity)]
  have one : ∀ m ∈ range (#A + 1), (#{S ∈ powersetCard m A | p S} : ℝ) / (#A).choose m +
      (#{S ∈ powersetCard m A | ¬ p S} : ℝ) / (#A).choose m = 1 := by
    intro m hm
    have pos : ((#A).choose m : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp (mem_range.mp hm))).ne'
    rw [← add_div, ← Nat.cast_add, card_filter_add_card_filter_not, card_powersetCard,
      div_self pos]
  rw [sum_congr rfl one, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]

/-- A sum along a column of Pascal's triangle. -/
theorem sum_choose_column (n k : ℕ) :
    ∑ j ∈ range (n + 1), j.choose k = (n + 1).choose (k + 1) := by
  induction n with
  | zero => rw [sum_range_one, Nat.choose_succ_succ, Nat.choose_zero_succ, add_zero]
  | succ n ih => rw [sum_range_succ, ih, Nat.choose_succ_succ (n + 1) k, add_comm]

/-- The number of ways to choose `m` elements and then `k` of the others does not depend on
which of the two sets is chosen first. -/
theorem choose_two_sets (n m k : ℕ) :
    n.choose m * (n - m).choose k = n.choose k * (n - k).choose m := by
  have first := Nat.choose_mul (n := n) (Nat.le_add_right m k)
  have second := Nat.choose_mul (n := n) (Nat.le_add_left k m)
  rw [Nat.add_sub_cancel_left] at first
  rw [Nat.add_sub_cancel] at second
  rw [← first, ← second, Nat.choose_symm_add]

/-- **A random set of random size misses `k` given elements with probability `1 / (k + 1)`.** -/
theorem chanceOfSet_disjoint (hT : T ⊆ A) :
    chanceOfSet A (fun S => Disjoint S T) = 1 / (#T + 1) := by
  classical
  have le := card_le_card hT
  have pos : ((#A).choose #T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos le).ne'
  have term : ∀ m ∈ range (#A + 1),
      (#{S ∈ powersetCard m A | Disjoint S T} : ℝ) / (#A).choose m =
        ((#A - m).choose #T : ℝ) / (#A).choose #T := by
    intro m hm
    have posm : ((#A).choose m : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp (mem_range.mp hm))).ne'
    have sets : ({S ∈ powersetCard m A | Disjoint S T}) = powersetCard m (A \ T) := by
      ext S
      simp only [mem_filter, mem_powersetCard, subset_sdiff]
      tauto
    rw [sets, card_powersetCard, card_sdiff_of_subset hT, div_eq_div_iff posm pos]
    exact_mod_cast (by rw [mul_comm, ← choose_two_sets, mul_comm] :
      (#A - #T).choose m * (#A).choose #T = (#A - m).choose #T * (#A).choose m)
  have column : ∑ m ∈ range (#A + 1), ((#A - m).choose #T : ℝ) = (#A + 1).choose (#T + 1) := by
    have flip := sum_range_reflect (fun j => (j.choose #T : ℝ)) (#A + 1)
    rw [Nat.add_sub_cancel] at flip
    rw [flip]
    exact_mod_cast sum_choose_column #A #T
  have step : ((#A : ℝ) + 1) * (#A).choose #T = (#A + 1).choose (#T + 1) * (#T + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq #A #T
  rw [chanceOfSet_eq, sum_congr rfl term, ← sum_div, column, div_div, mul_comm, step, ← div_div,
    div_self]
  exact Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.succ_le_succ le)).ne'

/-- A random set of random size meets `k` given elements with probability `k / (k + 1)`. -/
theorem chanceOfSet_meets (hT : T ⊆ A) :
    chanceOfSet A (fun S => ¬ Disjoint S T) = #T / (#T + 1) := by
  have sum := chanceOfSet_add_not (A := A) (p := fun S => Disjoint S T)
  rw [chanceOfSet_disjoint hT] at sum
  have pos : (#T : ℝ) + 1 ≠ 0 := by positivity
  rw [eq_sub_of_add_eq' sum]
  field_simp
  ring

end Sets

/-! ## The score -/

section Score

variable {U κ : Type} {W : κ → Type}

open Classical in
/-- The intervention that holds the variables in `S` at their actual values and gives `x` the
value `v`. -/
noncomputable def holdAndSet (N : Model U κ W) (u : U) (S : Finset κ) (x : κ) (v : W x) : Act W :=
  also (fun k => if k ∈ S then some (N.actual u k) else none) x v

open Classical in
/-- **The average score** of `x` for `y`, if `x` gets the value `v`. Draw how many of the
variables other than `x` and `y` are held, each number with the same chance, and then draw which
ones. Hold them at their actual values and give `x` the value `v`. The score is the chance that
`y` changes. -/
noncomputable def averageScore [Fintype κ] (N : Model U κ W) (u : U) (x y : κ) (v : W x) : ℝ :=
  chanceOfSet ((univ.erase x).erase y) fun S =>
    N.solve u (holdAndSet N u S x v) y ≠ N.actual u y

variable {N : Model U κ W} {u : U} {S : Finset κ} {x k : κ} {v : W x}

/-- The variable `x` has its new value. -/
theorem solve_holdAndSet_self : N.solve u (holdAndSet N u S x v) x = v :=
  N.solve_set (also_same _ _ _)

/-- A held variable has its actual value. -/
theorem solve_holdAndSet_held (ne : k ≠ x) (h : k ∈ S) :
    N.solve u (holdAndSet N u S x v) k = N.actual u k :=
  N.solve_set ((also_other _ _ ne).trans (ite_eq_left h))

/-- A variable that is neither changed nor held follows its equation. -/
theorem solve_holdAndSet_free (ne : k ≠ x) (h : k ∉ S) :
    N.solve u (holdAndSet N u S x v) k =
      N.eqn u k fun j _ => N.solve u (holdAndSet N u S x v) j :=
  N.solve_free ((also_other _ _ ne).trans (ite_eq_right h))

/-- **New names do not change the score.** -/
theorem averageScore_newNames {ι : Type} [Fintype ι] [Fintype κ] {f : ι → κ}
    {M : Model U ι (fun i => W (f i))} (h : NewNames f N M) (u : U) (x y : ι) (v : W (f x)) :
    averageScore N u (f x) (f y) v = averageScore M u x y v := by
  classical
  let g : ι ↪ κ := ⟨f, fun i j q => h.inj i j q⟩
  have sets : (univ.erase (f x)).erase (f y) = ((univ.erase x).erase y).map g := by
    rw [map_erase, map_erase, map_univ_of_surjective (f := g) h.onto]
    rfl
  unfold averageScore
  rw [sets, chanceOfSet_map]
  refine chanceOfSet_congr fun S _ => not_congr ?_
  have base : Lifts f (fun i => if i ∈ S then some (M.actual u i) else none)
      (fun k => if k ∈ S.map g then some (N.actual u k) else none) := by
    refine ⟨fun i => ?_, fun k n => (h.onto k).elim fun i q => absurd q (n i)⟩
    have : f i ∈ S.map g ↔ i ∈ S := mem_map' g
    simp only [this, h.refines.actual]
  have same : N.solve u (holdAndSet N u (S.map g) (f x) v) (f y) =
      M.solve u (holdAndSet M u S x v) y := by
    unfold holdAndSet
    convert h.refines u _ _ (base.also h.inj x v) y
  rw [same, h.refines.actual]

end Score

/-! ## The lamp with three switches and copies -/

section Copies

variable {U : Type} {k : ℕ}

/-- The variables of the lamp with three switches and `k` added variables. -/
inductive SwitchesCopies (k : ℕ) | a | b | idle | copy (i : Fin k) | lit

open Classical in
/-- There are finitely many variables. -/
noncomputable instance : Fintype (SwitchesCopies k) where
  elems := {.a, .b, .idle, .lit} ∪ univ.image .copy
  complete := by intro s; cases s <;> simp

/-- All three switches are on. Each added variable is on if the third switch is off. The lamp is
lit if `a` or `b` is on, and also the third switch or all added variables. -/
def threeSwitchesCopies (k : ℕ) : Model U (SwitchesCopies k) (fun _ => Bool) where
  rank | .a => 0 | .b => 0 | .idle => 0 | .copy _ => 1 | .lit => 2
  eqn _ i x := match i with
    | .a => true
    | .b => true
    | .idle => true
    | .copy _ => !(x .idle Nat.zero_lt_one)
    | .lit => (x .a Nat.zero_lt_two || x .b Nat.zero_lt_two) &&
        (x .idle Nat.zero_lt_two || decide (∀ i, x (.copy i) Nat.one_lt_two = true))

/-- Every variable keeps its name. -/
def _root_.WhichStep.Structural.Switches.inCopies (k : ℕ) : Switches → SwitchesCopies k
  | .a => .a | .b => .b | .idle => .idle | .lit => .lit

/-- The equation of the lamp. -/
theorem copies_lit (s : SwitchesCopies k → Bool) (u : U) :
    (threeSwitchesCopies (U := U) k).eqn u .lit (fun j _ => s j) =
      ((s .a || s .b) && (s .idle || decide (∀ i, s (.copy i) = true))) := rfl

/-- **The added variables change nothing.** The third switch is on, or all added variables are.
So the model with the added variables refines the lamp with three switches. -/
theorem copies_refine (k : ℕ) : Refines (W := fun _ => Bool) (Switches.inCopies k)
    (threeSwitchesCopies (U := U) k) threeSwitches := by
  refine refines_of_equations fun u D new i free => (Model.solve_free _ free).trans ?_
  cases i with
  | lit =>
    have on : ((threeSwitchesCopies (U := U) k).solve u D .idle ||
        decide (∀ i, (threeSwitchesCopies (U := U) k).solve u D (.copy i) = true)) = true := by
      cases h : (threeSwitchesCopies (U := U) k).solve u D .idle with
      | true => rfl
      | false =>
        refine decide_eq_true fun i => ?_
        rw [Model.solve_free _ (new _ (by intro j; cases j <;> exact nofun))]
        show (!(threeSwitchesCopies (U := U) k).solve u D .idle) = true
        rw [h]
        rfl
    exact (copies_lit _ u).trans (by rw [on, Bool.and_true]; rfl)
  | _ => rfl

/-- The actual values: the switches and the lamp are on, and the added variables are off. -/
theorem copies_actual (u : U) : (threeSwitchesCopies (U := U) k).actual u .a = true ∧
    (threeSwitchesCopies (U := U) k).actual u .b = true ∧
    (threeSwitchesCopies (U := U) k).actual u .idle = true ∧
    (∀ i, (threeSwitchesCopies (U := U) k).actual u (.copy i) = false) ∧
    (threeSwitchesCopies (U := U) k).actual u .lit = true := by
  have eqn := fun i => Model.solve_free (threeSwitchesCopies (U := U) k) (u := u)
    (d := fun _ => none) (i := i) rfl
  have a : (threeSwitchesCopies (U := U) k).actual u .a = true := eqn .a
  have idle : (threeSwitchesCopies (U := U) k).actual u .idle = true := eqn .idle
  refine ⟨a, eqn .b, idle, fun i => (eqn (.copy i)).trans ?_, (eqn .lit).trans ?_⟩
  · show (!(threeSwitchesCopies (U := U) k).actual u .idle) = false
    rw [idle]
    rfl
  · refine (copies_lit (fun j => (threeSwitchesCopies (U := U) k).actual u j) u).trans ?_
    rw [a, idle]
    rfl

/-- **The scores with `k` added variables.** The model refines the lamp with three switches, in
which the third switch is connected to nothing. The third switch has the average score
`k / (k + 1)` for the light, and the two other switches have the score `0`. Each switch is on, so
its only other value is `false`. -/
theorem copies_scores (k : ℕ) (u : U) :
    Refines (W := fun _ => Bool) (Switches.inCopies k) (threeSwitchesCopies (U := U) k)
      threeSwitches ∧
    averageScore (threeSwitchesCopies k) u .idle .lit false = k / (k + 1) ∧
    averageScore (threeSwitchesCopies k) u .a .lit false = 0 ∧
    averageScore (threeSwitchesCopies k) u .b .lit false = 0 := by
  classical
  obtain ⟨a, b, idle, copy, lit⟩ := copies_actual (k := k) u
  let N : Model U (SwitchesCopies k) (fun _ => Bool) := threeSwitchesCopies k
  let s (S : Finset (SwitchesCopies k)) (x : SwitchesCopies k) : SwitchesCopies k → Bool :=
    N.solve u (holdAndSet N u S x false)
  -- the lamp is not held, so it follows its equation
  have lamp : ∀ (S : Finset (SwitchesCopies k)) (x : SwitchesCopies k), x ≠ .lit →
      S ⊆ (univ.erase x).erase .lit → s S x .lit =
        ((s S x .a || s S x .b) && (s S x .idle || decide (∀ i, s S x (.copy i) = true))) := by
    intro S x ne hS
    have free : SwitchesCopies.lit ∉ S := fun mem => (mem_erase.mp (hS mem)).1 rfl
    exact (solve_holdAndSet_free (N := N) ne.symm free).trans (copies_lit (s S x) u)
  -- a switch that is not turned off is on
  have on : ∀ (S : Finset (SwitchesCopies k)) {x i : SwitchesCopies k}, i ≠ x →
      i = .a ∨ i = .b ∨ i = .idle → s S x i = true := by
    intro S x i ne hi
    by_cases mem : i ∈ S
    · refine (solve_holdAndSet_held (N := N) ne mem).trans ?_
      rcases hi with rfl | rfl | rfl <;> assumption
    · refine (solve_holdAndSet_free (N := N) ne mem).trans ?_
      rcases hi with rfl | rfl | rfl <;> rfl
  -- the added variables after the third switch is turned off
  have off : ∀ S : Finset (SwitchesCopies k), s S .idle .idle = false :=
    fun S => solve_holdAndSet_self (N := N)
  have added : ∀ (S : Finset (SwitchesCopies k)) (i : Fin k),
      s S .idle (.copy i) = true ↔ SwitchesCopies.copy i ∉ S := by
    intro S i
    by_cases mem : SwitchesCopies.copy i ∈ S
    · have held : s S .idle (.copy i) = false :=
        (solve_holdAndSet_held (N := N) (by exact nofun) mem).trans (copy i)
      rw [held]
      exact iff_of_false Bool.false_ne_true (not_not.mpr mem)
    · have free : s S .idle (.copy i) = !(s S .idle .idle) :=
        solve_holdAndSet_free (N := N) (by exact nofun) mem
      rw [free, off]
      exact iff_of_true rfl mem
  refine ⟨copies_refine k, ?_, ?_, ?_⟩
  · -- the light goes out if and only if some added variable is held
    let T : Finset (SwitchesCopies k) := univ.image .copy
    have dark : ∀ S ⊆ (univ.erase SwitchesCopies.idle).erase .lit,
        (s S .idle .lit ≠ N.actual u .lit ↔ ¬ Disjoint S T) := by
      intro S hS
      refine not_congr ?_
      rw [lamp S .idle (by exact nofun) hS, on S (by exact nofun) (.inl rfl), off, lit,
        Bool.true_or, Bool.true_and, Bool.false_or, decide_eq_true_iff, disjoint_right]
      constructor
      · intro all i hi
        obtain ⟨i, _, rfl⟩ := mem_image.mp hi
        exact (added S i).mp (all i)
      · exact fun none i => (added S i).mpr (none (mem_image_of_mem _ (mem_univ i)))
    have sub : T ⊆ (univ.erase SwitchesCopies.idle).erase .lit := by
      intro i hi
      obtain ⟨i, _, rfl⟩ := mem_image.mp hi
      simp
    have card : #T = k := by
      rw [card_image_of_injective _ fun _ _ => SwitchesCopies.copy.inj, card_univ,
        Fintype.card_fin]
    exact (chanceOfSet_congr dark).trans ((chanceOfSet_meets sub).trans (by rw [card]))
  · refine chanceOfSet_never fun S hS => not_not.mpr ?_
    refine (lamp S .a (by exact nofun) hS).trans ?_
    rw [on S (i := .b) (by exact nofun) (.inr (.inl rfl)),
      on S (i := .idle) (by exact nofun) (.inr (.inr rfl)), lit, Bool.or_true, Bool.true_or]
    rfl
  · refine chanceOfSet_never fun S hS => not_not.mpr ?_
    refine (lamp S .b (by exact nofun) hS).trans ?_
    rw [on S (i := .a) (by exact nofun) (.inl rfl),
      on S (i := .idle) (by exact nofun) (.inr (.inr rfl)), lit, Bool.true_or, Bool.true_or]
    rfl

/-- There are finitely many variables in the lamp with three switches and one added variable. -/
instance : Fintype SwitchesHeld where
  elems := {.a, .b, .idle, .held, .lit}
  complete := by intro s; cases s <;> decide

/-- Every variable of the lamp with one added variable has its place in the model with copies. -/
def _root_.WhichStep.Structural.SwitchesHeld.inCopies : SwitchesHeld → SwitchesCopies 1
  | .a => .a | .b => .b | .idle => .idle | .held => .copy 0 | .lit => .lit

/-- With one added variable, the model with copies is the lamp with three switches and one added
variable, with other names. -/
theorem one_copy_names : NewNames (W := fun _ => Bool) SwitchesHeld.inCopies
    (threeSwitchesCopies (U := U) 1) threeSwitchesHeld where
  inj := by intro i j; cases i <;> cases j <;> first | exact fun _ => rfl | exact nofun
  onto := by
    intro s
    cases s with
    | a => exact ⟨.a, rfl⟩
    | b => exact ⟨.b, rfl⟩
    | idle => exact ⟨.idle, rfl⟩
    | copy i => exact ⟨.held, congrArg SwitchesCopies.copy (Subsingleton.elim 0 i)⟩
    | lit => exact ⟨.lit, rfl⟩
  rank := by intro i; cases i <;> rfl
  eqn := by
    intro u i s
    cases i with
    | lit =>
      show ((s .a || s .b) && (s .idle || s (.copy 0))) =
        ((s .a || s .b) && (s .idle || decide (∀ i, s (.copy i) = true)))
      rw [show decide (∀ i, s (.copy i) = true) = s (.copy 0) by simp [Fin.forall_fin_one]]
    | _ => rfl

/-- **The scores with one added variable.** Take the lamp with three switches and one added
variable, which is on if the third switch is off. The third switch has the average score `1 / 2`,
because the added variable is held in half of the cases. The two other switches have the
score `0`. -/
theorem one_copy_scores (u : U) :
    averageScore threeSwitchesHeld u .idle .lit false = 1 / 2 ∧
    averageScore threeSwitchesHeld u .a .lit false = 0 ∧
    averageScore threeSwitchesHeld u .b .lit false = 0 := by
  have names := fun x : SwitchesHeld =>
    (averageScore_newNames (one_copy_names (U := U)) u x .lit false).symm
  obtain ⟨_, idle, a, b⟩ := copies_scores (U := U) 1 u
  refine ⟨(names .idle).trans (idle.trans ?_), (names .a).trans a, (names .b).trans b⟩
  norm_num

end Copies

end WhichStep.Joint
