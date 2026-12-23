module

public import WhichStep.Replay.ColourAgent
public import WhichStep.Replay.LongRunsNPHardStatement
public import WhichStep.Replay.RenamedTokens
public import WhichStep.Replay.RescueFewStates
public import WhichStep.Replay.RoleColouring

/-! # The agent of a graph for long runs: its tables

`roleTable n E` is an agent given by states that makes claims about a colouring of a graph and then
checks them (`LongRunsNPHardStatement.lean`). This file reads its tables.

* `Stores`: what the agent stores after a history.
* `roleRow`: the rows of the table, as a function of the step and of the two stored numbers. The
  theorems `row_bit` to `row_rest` give the law in every row.
* `hasRoleSteps_roleTable`: the steps after the change are the claims of `RoleColouring.lean`.
* `Stores.coins`: the later steps toss a coin at the numbers of the claims.
-/

@[expose] public section

namespace WhichStep.Replay

open scoped Finset
open Basic.Probability (pushMass pushMass_integral pushMass_uniformVec_apply uniformVec
  uniformVec_apply)

variable {n : ℕ} {E : List (ℕ × ℕ)}

/-! ### The names of the tokens -/

/-- The number that stands for a token of the claims. -/
def roleNumber {k : ℕ} : RoleToken n 3 (Fin k) → ℕ
  | .blank => 0
  | .bit b => b.toNat
  | .vertex v => v
  | .test i => 2 * i.1 + i.2.toNat
  | .colour x => x
  | .colours y => 3 * y.1 + y.2

/-- The token of `roleTable` that stands for a token of the claims. -/
def roleName (n : ℕ) (E : List (ℕ × ℕ)) (a : RoleToken n 3 (Fin E.length)) :
    Fin (roleTable n E).tokens :=
  ⟨roleNumber a + 1, by
    change roleNumber a + 1 < n + 2 * E.length + 10
    rcases a with _ | (_ | _) | v | ⟨e, _ | _⟩ | x | ⟨x, y⟩ <;>
      simp only [roleNumber, Bool.toNat_true, Bool.toNat_false] <;> omega⟩

/-- A coin. The token `1` is heads, and the token `0` is tails. -/
def roleCoin (n : ℕ) (E : List (ℕ × ℕ)) (heads : Bool) : Fin (roleTable n E).tokens :=
  ⟨heads.toNat, by
    change heads.toNat < n + 2 * E.length + 10
    have := heads.toNat_le
    omega⟩

/-! ### What the agent stores -/

/-- After the history `h` the agent stores the numbers `u` and `w`, and `failed` says whether a coin
has shown tails. -/
structure Stores (h : List (Fin (roleTable n E).tokens)) (u w : ℕ) (failed : Bool) : Prop where
  first : ((roleTable n E).agent.state h : ℕ) / 2 / roleSize n E = u
  second : ((roleTable n E).agent.state h : ℕ) / 2 % roleSize n E = w
  mark : ((roleTable n E).agent.state h : ℕ) % 2 = failed.toNat

theorem roleSize_pos : 0 < roleSize n E := Nat.succ_pos _

/-- Every history leaves two numbers and a mark. -/
theorem exists_stores (h : List (Fin (roleTable n E).tokens)) :
    ∃ u w failed, Stores h u w failed := by
  refine ⟨_, _, decide (((roleTable n E).agent.state h : ℕ) % 2 = 1), rfl, rfl, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one ((roleTable n E).agent.state h : ℕ) with eq | eq <;> simp [eq]

variable {h : List (Fin (roleTable n E).tokens)} {r u w u' w' : ℕ} {failed : Bool}

/-- The stored numbers are below `roleSize n E`. -/
theorem Stores.lt (st : Stores h u w failed) : u < roleSize n E ∧ w < roleSize n E := by
  have lt : ((roleTable n E).agent.state h : ℕ) < 2 * (roleSize n E * roleSize n E) :=
    ((roleTable n E).agent.state h).isLt
  rw [← st.first, ← st.second]
  exact ⟨Nat.div_lt_of_lt_mul (by omega), Nat.mod_lt _ roleSize_pos⟩

theorem stores_nil : Stores (n := n) (E := E) [] 0 0 false :=
  ⟨by change 0 / 2 / _ = 0; simp, by change 0 / 2 % _ = 0; simp, rfl⟩

/-- One more token changes the stored numbers by the rule `roleMemory`, and the token `0` sets the
mark. -/
theorem Stores.append_mod (st : Stores h u w failed) (a : Fin (roleTable n E).tokens)
    (memory : roleMemory E h.length u w (a - 1) = (u', w')) :
    Stores (h ++ [a]) (u' % roleSize n E) (w' % roleSize n E)
      (failed || decide ((a : ℕ) = 0)) := by
  obtain ⟨p, hp⟩ : ∃ p, u' % roleSize n E = p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, w' % roleSize n E = q := ⟨_, rfl⟩
  have lt_p : p < roleSize n E := hp ▸ Nat.mod_lt _ roleSize_pos
  have lt_q : q < roleSize n E := hq ▸ Nat.mod_lt _ roleSize_pos
  have small := (failed || decide ((a : ℕ) = 0)).toNat_le
  have value : ((roleTable n E).agent.state (h ++ [a]) : ℕ) =
      2 * (roleSize n E * p + q) + (failed || decide ((a : ℕ) = 0)).toNat := by
    rw [StateAgent.state_append]
    change (2 * (roleSize n E * ((roleMemory E h.length
        (((roleTable n E).agent.state h : ℕ) / 2 / roleSize n E)
        (((roleTable n E).agent.state h : ℕ) / 2 % roleSize n E) (a - 1)).1 % roleSize n E) +
      (roleMemory E h.length (((roleTable n E).agent.state h : ℕ) / 2 / roleSize n E)
        (((roleTable n E).agent.state h : ℕ) / 2 % roleSize n E) (a - 1)).2 % roleSize n E) +
      if ((roleTable n E).agent.state h : ℕ) % 2 = 1 ∨ (a : ℕ) = 0 then 1 else 0) %
        (2 * (roleSize n E * roleSize n E)) = _
    have mark : (if failed.toNat = 1 ∨ (a : ℕ) = 0 then 1 else 0) =
        (failed || decide ((a : ℕ) = 0)).toNat := by
      by_cases ha : (a : ℕ) = 0 <;> cases failed <;> simp [ha]
    have bound := Nat.mul_le_mul_left (roleSize n E) (Nat.succ_le_of_lt lt_p)
    rw [Nat.mul_succ] at bound
    rw [st.first, st.second, st.mark, memory, hp, hq, mark]
    exact Nat.mod_eq_of_lt (by omega)
  have half : (2 * (roleSize n E * p + q) + (failed || decide ((a : ℕ) = 0)).toNat) / 2 =
      roleSize n E * p + q := by omega
  rw [hp, hq]
  refine ⟨?_, ?_, ?_⟩
  · rw [value, half, Nat.mul_add_div roleSize_pos, Nat.div_eq_of_lt lt_q, Nat.add_zero]
  · rw [value, half, Nat.mul_add_mod, Nat.mod_eq_of_lt lt_q]
  · rw [value]
    omega

/-- One token of the claims changes the stored numbers and keeps the mark. -/
theorem Stores.append_name (st : Stores h u w failed) (a : RoleToken n 3 (Fin E.length))
    (memory : roleMemory E h.length u w (roleNumber a) = (u', w')) (hu : u' < roleSize n E)
    (hw : w' < roleSize n E) : Stores (h ++ [roleName n E a]) u' w' failed := by
  have key := st.append_mod (roleName n E a) (u' := u') (w' := w') memory
  have positive : ((roleName n E a : Fin _) : ℕ) ≠ 0 := Nat.succ_ne_zero _
  rwa [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hw, decide_eq_false positive, Bool.or_false] at key

/-- From step `4` on the stored numbers do not change. -/
theorem Stores.append_late (st : Stores h u w failed) (late : 4 ≤ h.length)
    (t : List (Fin (roleTable n E).tokens)) : ∃ failed', Stores (h ++ t) u w failed' := by
  induction t using List.reverseRecOn with
  | nil => exact ⟨failed, by rwa [List.append_nil]⟩
  | append_singleton t a ih =>
    obtain ⟨failed', st'⟩ := ih
    have long : 4 ≤ (h ++ t).length := by
      rw [List.length_append]
      omega
    have key := st'.append_mod a (u' := u) (w' := w) (by
      rw [roleMemory, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)])
    rw [Nat.mod_eq_of_lt st.lt.1, Nat.mod_eq_of_lt st.lt.2, List.append_assoc] at key
    exact ⟨_, key⟩

theorem Stores.outcome_eq (st : Stores h u w failed) :
    (roleTable n E).agent.outcome h = if failed = true then 0 else 1 := by
  change (if decide (((roleTable n E).agent.state h : ℕ) % 2 = 0) = true then (1 : ℝ) else 0) = _
  rw [st.mark]
  cases failed <;> simp

/-- The factor of a token in the outcome: `0` for a coin that shows tails, and `1` otherwise. -/
noncomputable def roleFactor (a : Fin (roleTable n E).tokens) : ℝ := if (a : ℕ) = 0 then 0 else 1

theorem roleFactor_name (a : RoleToken n 3 (Fin E.length)) : roleFactor (roleName n E a) = 1 :=
  ite_eq_right (Nat.succ_ne_zero (roleNumber a))

theorem roleFactor_coin (heads : Bool) :
    roleFactor (roleCoin n E heads) = if heads = true then 1 else 0 := by
  cases heads
  · exact ite_eq_left rfl
  · exact ite_eq_right Nat.one_ne_zero

/-- A coin that shows tails turns the outcome into `0`, and no other token changes it. -/
theorem outcome_append (h : List (Fin (roleTable n E).tokens)) (a : Fin (roleTable n E).tokens) :
    (roleTable n E).agent.outcome (h ++ [a]) =
      (roleTable n E).agent.outcome h * roleFactor a := by
  obtain ⟨u, w, failed, st⟩ := exists_stores h
  rw [st.outcome_eq, (st.append_mod a rfl).outcome_eq, roleFactor]
  by_cases ha : (a : ℕ) = 0 <;> cases failed <;> simp [ha]

/-! ### The laws in the rows -/

/-- The row of the table at step `r` after the two stored numbers `u` and `w`. -/
noncomputable def roleRow (n : ℕ) (E : List (ℕ × ℕ)) (r u w : ℕ) :
    Fin (roleTable n E).tokens → ℝ :=
  fun a => (roleParts E r u w a : ℝ) / (6 * E.length : ℕ)

theorem Stores.kernel_eq (st : Stores h u w failed) :
    (roleTable n E).agent.kernel h = roleRow n E h.length u w := by
  funext a
  change (roleParts E h.length (((roleTable n E).agent.state h : ℕ) / 2 / roleSize n E)
    (((roleTable n E).agent.state h : ℕ) / 2 % roleSize n E) a : ℝ) / (6 * E.length : ℕ) = _
  rw [st.first, st.second, roleRow]

/-- To count edges in a list is to count their places in the list. -/
theorem countP_eq_card_places (E : List (ℕ × ℕ)) (P : ℕ × ℕ → Prop) [DecidablePred P] :
    E.countP (fun e => P e) = #{e : Fin E.length | P E[e]} := by
  rw [Finset.card_filter]
  refine Eq.trans ?_ (Fin.sum_univ_fun_getElem E fun e => if P e then 1 else 0).symm
  induction E with
  | nil => rfl
  | cons e E ih =>
    rw [List.countP_cons, ih, List.map_cons, List.sum_cons, add_comm]
    simp

section Rows

variable (pos : 0 < E.length)
include pos

/-- A row that gives the same numerator to all tokens `f x` is the uniform law on these tokens. -/
private theorem row_eq_pushMass {X : Type} [Fintype X] {f : X → Fin (roleTable n E).tokens}
    {g : X → ℕ} (name : ∀ x, (f x : ℕ) = g x + 1) (inj : Function.Injective g) {P : ℕ → Prop}
    [DecidablePred P] (range : ∀ j, P j ↔ ∃ x, g x = j) {c : ℕ}
    (total : c * Fintype.card X = 6 * E.length) (zero : roleParts E r u w 0 = 0)
    (succ : ∀ j, roleParts E r u w (j + 1) = if P j then c else 0) :
    roleRow n E r u w = pushMass f (uniformVec X) := by
  funext a
  have inj' : Function.Injective f := fun x y eq => inj (by
    have := congrArg Fin.val eq
    rw [name, name] at this
    omega)
  have value : roleParts E r u w a = if (a : ℕ) ≠ 0 ∧ P (a - 1) then c else 0 := by
    rcases Nat.eq_zero_or_pos (a : ℕ) with ha | ha
    · rw [ha, zero]
      simp
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
      rw [hj, Nat.succ_eq_add_one, succ]
      simp
  rw [roleRow, value]
  refine ite_div_eq_pushMass_uniformVec inj' (by omega) total ?_
  constructor
  · rintro ⟨ne, hP⟩
    obtain ⟨x, hx⟩ := (range _).mp hP
    exact ⟨x, Fin.ext (by rw [name, hx]; omega)⟩
  · rintro ⟨x, rfl⟩
    rw [name]
    exact ⟨Nat.succ_ne_zero _, (range _).mpr ⟨x, rfl⟩⟩

/-- A fair bit. -/
theorem row_bit (at_bit : r = 0 ∨ r = 1 ∧ u = 0) :
    roleRow n E r u w = pushMass (fun s => roleName n E (.bit s)) (uniformVec Bool) := by
  refine row_eq_pushMass pos (g := Bool.toNat) (P := fun j => j < 2) (c := 3 * E.length)
    (fun _ => rfl) (by decide) (fun j => ⟨fun lt => ?_, ?_⟩)
    (by rw [Fintype.card_bool]; omega) ?_ fun j => ?_
  · interval_cases j
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  · rintro ⟨b, rfl⟩
    cases b <;> decide
  · rw [roleParts, ite_eq_right (by omega)]
  · rw [roleParts, ite_eq_left at_bit]

/-- The blank token of the replay. -/
theorem row_blank (hu : u ≠ 0) :
    roleRow n E 1 u w = Pi.single (roleName n E .blank) 1 := by
  funext a
  have value : roleParts E 1 u w a = if (a : ℕ) = 1 then 6 * E.length else 0 := by
    rcases a with ⟨_ | j, ha⟩
    · change roleParts E 1 u w 0 = _
      rw [roleParts, ite_eq_right (by omega), ite_eq_right (by simp)]
    · change roleParts E 1 u w (j + 1) = _
      rw [roleParts, ite_eq_right (by omega), ite_eq_left rfl]
      simp
  rw [roleRow, value]
  exact ite_div_eq_single (by omega) ⟨fun eq => Fin.ext eq, fun eq => congrArg Fin.val eq⟩

/-- The vertex at the place `s` of a uniform test. -/
theorem row_vertex (ends : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (w : ℕ) :
    roleRow n E 2 0 w = pushMass (fun i => roleName n E
      (.vertex (placeVertex (firstEnd ends) (secondEnd ends) i (decide (w ≠ 0)))))
        (uniformVec (Fin E.length × Bool)) := by
  funext a
  have both (Q : Fin E.length × Bool → Prop) [DecidablePred Q] :
      #{i | Q i} = #{e | Q (e, false)} + #{e | Q (e, true)} := by
    simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool,
      Finset.sum_add_distrib]
    exact add_comm _ _
  have value : roleParts E 2 0 w a = 3 * #{i | roleName n E (.vertex
      (placeVertex (firstEnd ends) (secondEnd ends) i (decide (w ≠ 0)))) = a} := by
    rcases a with ⟨_ | j, ha⟩
    · change roleParts E 2 0 w 0 = _
      rw [roleParts, ite_eq_right (by omega), Finset.card_eq_zero.mpr, Nat.mul_zero]
      exact Finset.filter_eq_empty_iff.mpr fun i _ eq =>
        Nat.succ_ne_zero _ (congrArg Fin.val eq)
    · change roleParts E 2 0 w (j + 1) = _
      have same (i : Fin E.length × Bool) : roleName n E (.vertex
          (placeVertex (firstEnd ends) (secondEnd ends) i (decide (w ≠ 0)))) = ⟨j + 1, ha⟩ ↔
            (placeVertex (firstEnd ends) (secondEnd ends) i (decide (w ≠ 0)) : ℕ) = j := by
        rw [Fin.ext_iff]
        exact Nat.succ_inj
      rw [roleParts, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
        ite_eq_left rfl, both, countP_eq_card_places, countP_eq_card_places]
      simp only [same]
      congr 3
      · ext e
        by_cases hw : w = 0 <;> simp [placeVertex, firstEnd, secondEnd, hw]
  have card : (Fintype.card (Fin E.length × Bool) : ℝ) = 2 * E.length := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.cast_mul, mul_comm,
      Nat.cast_ofNat]
  have ne : (E.length : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [roleRow, value, pushMass_uniformVec_apply, card]
  push_cast
  field_simp
  ring

/-- A uniform test. -/
theorem row_test (hu : u ≠ 0) :
    roleRow n E 2 u w =
      pushMass (fun i => roleName n E (.test i)) (uniformVec (Fin E.length × Bool)) := by
  refine row_eq_pushMass pos (g := fun i : Fin E.length × Bool => 2 * (i.1 : ℕ) + i.2.toNat)
    (P := fun j => j < 2 * E.length) (c := 3) (fun _ => rfl) ?_ (fun j => ⟨fun lt => ?_, ?_⟩)
    (by rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; omega) ?_ fun j => ?_
  · rintro ⟨e, _ | _⟩ ⟨e', _ | _⟩ eq <;>
      simp only [Bool.toNat_true, Bool.toNat_false] at eq
    · have : (e : ℕ) = e' := by omega
      exact Prod.ext (Fin.ext this) rfl
    · omega
    · omega
    · have : (e : ℕ) = e' := by omega
      exact Prod.ext (Fin.ext this) rfl
  · rcases Nat.mod_two_eq_zero_or_one j with eq | eq
    · exact ⟨(⟨j / 2, by omega⟩, false), by simp only [Bool.toNat_false]; omega⟩
    · exact ⟨(⟨j / 2, by omega⟩, true), by simp only [Bool.toNat_true]; omega⟩
  · rintro ⟨⟨e, _ | _⟩, rfl⟩ <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega
  · rw [roleParts, ite_eq_right (by omega)]
  · rw [roleParts, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
      ite_eq_right hu]

/-- A uniform colour. -/
theorem row_colour (w : ℕ) :
    roleRow n E 3 0 w = pushMass (fun x => roleName n E (.colour x)) (uniformVec (Fin 3)) := by
  refine row_eq_pushMass pos (g := fun x : Fin 3 => (x : ℕ)) (P := fun j => j < 3)
    (c := 2 * E.length) (fun _ => rfl) Fin.val_injective
    (fun j => ⟨fun lt => ⟨⟨j, lt⟩, rfl⟩, ?_⟩) (by rw [Fintype.card_fin]; omega) ?_ fun j => ?_
  · rintro ⟨x, rfl⟩
    exact x.isLt
  · rw [roleParts, ite_eq_right (by omega)]
  · rw [roleParts, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left rfl, ite_eq_left rfl]

/-- A uniform pair of colours that a test allows. -/
theorem row_colours (hu : u ≠ 0) (same : Bool) (hw : w % 2 = 1 ↔ same = true) :
    roleRow n E 3 u w = pushMass (fun y => roleName n E (.colours y.1))
      (uniformVec (AllowedColours 3 same)) := by
  have card : (if w % 2 = 1 then 2 * E.length else E.length) *
      Fintype.card (AllowedColours 3 same) = 6 * E.length := by
    cases same with
    | true =>
      have three : Fintype.card (AllowedColours 3 true) = 3 := by decide
      rw [three, ite_eq_left (hw.mpr rfl)]
      omega
    | false =>
      have six : Fintype.card (AllowedColours 3 false) = 6 := by decide
      rw [six, ite_eq_right fun eq => by simpa using hw.mp eq]
      omega
  refine row_eq_pushMass pos (g := fun y : AllowedColours 3 same => 3 * (y.1.1 : ℕ) + y.1.2)
    (P := fun j => j < 9 ∧ (j / 3 = j % 3 ↔ w % 2 = 1)) (fun _ => rfl) ?_
    (fun j => ⟨fun both => ?_, ?_⟩) card ?_ fun j => ?_
  · rintro ⟨⟨a, b⟩, hy⟩ ⟨⟨a', b'⟩, hy'⟩ eq
    simp only at eq
    exact Subtype.ext (Prod.ext (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega)))
  · refine ⟨⟨(⟨j / 3, by omega⟩, ⟨j % 3, by omega⟩), ?_⟩, by simp only; omega⟩
    rw [← hw, ← both.2]
    exact Fin.ext_iff
  · rintro ⟨⟨⟨a, b⟩, hy⟩, rfl⟩
    have div : (3 * (a : ℕ) + b) / 3 = a := by omega
    have mod : (3 * (a : ℕ) + b) % 3 = b := by omega
    refine ⟨by simp only; omega, ?_⟩
    simp only [div, mod]
    rw [hw, ← hy]
    exact Fin.ext_iff.symm
  · rw [roleParts, ite_eq_right (by omega)]
  · rw [roleParts, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left rfl, ite_eq_right hu]

/-- A fair coin. -/
theorem row_coin (coin : r = u + 4 ∨ r = w + 4) :
    roleRow n E r u w = pushMass (roleCoin n E) (uniformVec Bool) := by
  funext a
  have value : roleParts E r u w a = if (a : ℕ) < 2 then 3 * E.length else 0 := by
    rcases a with ⟨_ | _ | j, ha⟩
    · change roleParts E r u w 0 = _
      rw [roleParts, ite_eq_left coin]
      simp
    · change roleParts E r u w (0 + 1) = _
      rw [roleParts, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left coin]
      simp
    · change roleParts E r u w (j + 1 + 1) = _
      rw [roleParts, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (Nat.succ_ne_zero _)]
      simp
  have inj : Function.Injective (roleCoin n E) := fun b b' eq => by
    have := congrArg Fin.val eq
    cases b <;> cases b' <;> simp_all [roleCoin]
  rw [roleRow, value]
  refine ite_div_eq_pushMass_uniformVec inj (by omega) (by rw [Fintype.card_bool]; omega)
    ⟨fun lt => ?_, ?_⟩
  · rcases a with ⟨_ | _ | j, ha⟩
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
    · simp only at lt
      omega
  · rintro ⟨b, rfl⟩
    exact Nat.lt_succ_of_le b.toNat_le

/-- A later step without a coin. -/
theorem row_rest (late : 4 ≤ r) (none : ¬(r = u + 4 ∨ r = w + 4)) :
    roleRow n E r u w = Pi.single (roleName n E .blank) 1 := by
  funext a
  have value : roleParts E r u w a = if (a : ℕ) = 1 then 6 * E.length else 0 := by
    rcases a with ⟨_ | j, ha⟩
    · change roleParts E r u w 0 = _
      rw [roleParts, ite_eq_right none, ite_eq_right (by simp)]
    · change roleParts E r u w (j + 1) = _
      rw [roleParts, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right none]
      simp
  rw [roleRow, value]
  exact ite_div_eq_single (by omega) ⟨fun eq => Fin.ext eq, fun eq => congrArg Fin.val eq⟩

/-! ### The claims -/

omit pos in
/-- The number of the claim that the vertex `v` has the colour `x` at the place `s`. -/
def claimNumber (s : Bool) (v : Fin n) (x : Fin 3) : ℕ := 3 * (2 * v + s.toNat) + x

omit pos in
theorem claimNumber_lt (s : Bool) (v : Fin n) (x : Fin 3) : claimNumber s v x < 6 * n := by
  have := s.toNat_le
  rw [claimNumber]
  omega

omit pos in
theorem claimNumber_inj {s s' : Bool} {v v' : Fin n} {x x' : Fin 3} :
    claimNumber s v x = claimNumber s' v' x' ↔ s = s' ∧ v = v' ∧ x = x' := by
  refine ⟨fun eq => ?_, fun ⟨hs, hv, hx⟩ => by rw [hs, hv, hx]⟩
  have hs := s.toNat_le
  have hs' := s'.toNat_le
  rw [claimNumber, claimNumber] at eq
  have place : s.toNat = s'.toNat := by omega
  refine ⟨?_, Fin.ext (by omega), Fin.ext (by omega)⟩
  cases s <;> cases s' <;> first | rfl | exact absurd place (by decide)

omit pos in
theorem stores_run (s : Bool) (v : Fin n) (x : Fin 3) :
    Stores [roleName n E (.bit false)] 0 0 false ∧
    Stores ([roleName n E (.bit false)] ++ [roleName n E (.bit s)]) 0 s.toNat false ∧
    Stores ([roleName n E (.bit false)] ++ [roleName n E (.bit s)] ++ [roleName n E (.vertex v)])
      0 (2 * v + s.toNat) false ∧
    Stores ([roleName n E (.bit false)] ++ [roleName n E (.bit s)] ++ [roleName n E (.vertex v)] ++
      [roleName n E (.colour x)]) (claimNumber s v x) (claimNumber s v x) false := by
  have size : 6 * n < roleSize n E := by
    rw [roleSize]
    omega
  have := s.toNat_le
  have claim := claimNumber_lt s v x
  have h₁ : Stores [roleName n E (.bit false)] 0 0 false :=
    stores_nil.append_name (.bit false) rfl roleSize_pos roleSize_pos
  have h₂ := h₁.append_name (.bit s) (u' := 0) (w' := s.toNat) rfl roleSize_pos (by omega)
  have h₃ := h₂.append_name (.vertex v) (u' := 0) (w' := 2 * v + s.toNat) rfl roleSize_pos
    (by omega)
  exact ⟨h₁, h₂, h₃, h₃.append_name (.colour x) rfl (by omega) (by omega)⟩

omit pos in
theorem stores_replay (ends : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (i : Fin E.length × Bool)
    (y : Fin 3 × Fin 3) :
    Stores [roleName n E (.bit true)] 1 0 false ∧
    Stores ([roleName n E (.bit true)] ++ [roleName n E .blank]) 1 0 false ∧
    Stores ([roleName n E (.bit true)] ++ [roleName n E .blank] ++ [roleName n E (.test i)])
      1 (2 * i.1 + i.2.toNat) false ∧
    Stores ([roleName n E (.bit true)] ++ [roleName n E .blank] ++ [roleName n E (.test i)] ++
      [roleName n E (.colours y)])
        (claimNumber false (placeVertex (firstEnd ends) (secondEnd ends) i false) y.1)
        (claimNumber true (placeVertex (firstEnd ends) (secondEnd ends) i true) y.2) false := by
  have hi := i.1.isLt
  have := i.2.toNat_le
  have one : 1 < roleSize n E := by
    rw [roleSize]
    omega
  have size : 6 * n < roleSize n E ∧ 2 * E.length < roleSize n E := by
    rw [roleSize]
    omega
  have claim := claimNumber_lt false (placeVertex (firstEnd ends) (secondEnd ends) i false) y.1
  have claim' := claimNumber_lt true (placeVertex (firstEnd ends) (secondEnd ends) i true) y.2
  have h₁ : Stores [roleName n E (.bit true)] 1 0 false :=
    stores_nil.append_name (.bit true) rfl one roleSize_pos
  have h₂ := h₁.append_name .blank (u' := 1) (w' := 0) rfl one roleSize_pos
  have h₃ := h₂.append_name (.test i) (u' := 1) (w' := 2 * i.1 + i.2.toNat) rfl one (by omega)
  refine ⟨h₁, h₂, h₃, h₃.append_name (.colours y) ?_ (by omega) (by omega)⟩
  obtain ⟨e, t⟩ := i
  obtain ⟨a, b⟩ := y
  have ht := t.toNat_le
  have edge : E.getD ((2 * (e : ℕ) + t.toNat) / 2) (0, 0) = E[e] := by
    rw [show (2 * (e : ℕ) + t.toNat) / 2 = e by omega, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem e.isLt]
    rfl
  have div : (3 * (a : ℕ) + b) / 3 = a := by omega
  have mod : (3 * (a : ℕ) + b) % 3 = b := by omega
  change (6 * (if (2 * (e : ℕ) + t.toNat) % 2 = 0 then
      (E.getD ((2 * (e : ℕ) + t.toNat) / 2) (0, 0)).1
    else (E.getD ((2 * (e : ℕ) + t.toNat) / 2) (0, 0)).2) + (3 * (a : ℕ) + b) / 3,
    6 * (E.getD ((2 * (e : ℕ) + t.toNat) / 2) (0, 0)).2 + 3 + (3 * (a : ℕ) + b) % 3) = _
  rw [edge, div, mod, claimNumber, claimNumber]
  cases t with
  | false =>
    rw [ite_eq_left (by simp)]
    refine Prod.ext ?_ ?_
    · change 6 * E[e].1 + (a : ℕ) = 3 * (2 * E[e].1 + 0) + a
      omega
    · change 6 * E[e].2 + 3 + (b : ℕ) = 3 * (2 * E[e].2 + 1) + b
      omega
  | true =>
    rw [ite_eq_right (by simp [Nat.add_mod])]
    refine Prod.ext ?_ ?_
    · change 6 * E[e].2 + (a : ℕ) = 3 * (2 * E[e].2 + 0) + a
      omega
    · change 6 * E[e].2 + 3 + (b : ℕ) = 3 * (2 * E[e].2 + 1) + b
      omega

/-- **The first steps are the claims.** -/
theorem hasRoleSteps_roleTable (ends : ∀ e ∈ E, e.1 < n ∧ e.2 < n) :
    HasRoleSteps (roleTable n E).agent.kernel (firstEnd ends) (secondEnd ends) (roleName n E)
      [roleName n E (.bit false)] [roleName n E (.bit true)] where
  place := by
    have hn : 0 < n := (firstEnd ends ⟨0, pos⟩).pos
    rw [(stores_run false ⟨0, hn⟩ 0).1.kernel_eq]
    exact row_bit pos (.inr ⟨rfl, rfl⟩)
  still := by
    rw [(stores_replay ends (⟨0, pos⟩, false) (0, 0)).1.kernel_eq]
    exact row_blank pos one_ne_zero
  vertex s := by
    have hn : 0 < n := (firstEnd ends ⟨0, pos⟩).pos
    rw [(stores_run s ⟨0, hn⟩ 0).2.1.kernel_eq]
    refine (row_vertex pos ends s.toNat).trans ?_
    cases s <;> rfl
  test := by
    rw [(stores_replay ends (⟨0, pos⟩, false) (0, 0)).2.1.kernel_eq]
    exact row_test pos one_ne_zero
  colour s v := by
    rw [(stores_run s v 0).2.2.1.kernel_eq]
    exact row_colour pos _
  colours i := by
    rw [(stores_replay ends i (0, 0)).2.2.1.kernel_eq]
    exact row_colours pos one_ne_zero i.2 (by
      obtain ⟨e, _ | _⟩ := i <;> simp [Nat.add_mod])

/-- **The later steps toss the coins.** After step `3` the mean factor of the next token is `1 / 2`
at the steps with the stored numbers, and `1` at all other steps. -/
theorem Stores.coins (st : Stores h u w failed) (four : h.length = 4)
    (t : List (Fin (roleTable n E).tokens)) :
    ∑ b, (roleTable n E).agent.kernel (h ++ t) b * roleFactor b =
      if t.length ∈ ({u, w} : Finset ℕ) then 1 / 2 else 1 := by
  obtain ⟨failed', st'⟩ := st.append_late four.ge t
  have len : (h ++ t).length = t.length + 4 := by
    rw [List.length_append, four, add_comm]
  rw [st'.kernel_eq, len]
  by_cases mem : t.length ∈ ({u, w} : Finset ℕ)
  · have coin : t.length + 4 = u + 4 ∨ t.length + 4 = w + 4 := by
      simpa using mem
    rw [ite_eq_left mem, row_coin pos coin, pushMass_integral, Fintype.sum_bool]
    simp [uniformVec_apply, roleFactor, roleCoin]
  · have none : ¬(t.length + 4 = u + 4 ∨ t.length + 4 = w + 4) := by
      simpa using mem
    rw [ite_eq_right mem, row_rest pos (by omega) none]
    refine (Finset.sum_eq_single (roleName n E .blank)
      (fun b _ ne => by rw [Pi.single_eq_of_ne ne, zero_mul])
      fun no => absurd (Finset.mem_univ _) no).trans ?_
    rw [Pi.single_eq_same, one_mul, roleFactor_name]

end Rows

end WhichStep.Replay
