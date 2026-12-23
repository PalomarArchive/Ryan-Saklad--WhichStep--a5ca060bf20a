module

public import WhichStep.Basic.Sensitivity
public import WhichStep.Parents.ParentDiscoveryStatement

/-! # Locating a functional parent after a disagreement

The two endpoints are evaluated on the same unit. Only the first answer has to be kept.
At every split it agrees with one endpoint and differs from the other. There is no
monotonicity hypothesis and the response alphabet need not be ordered.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset Basic.Sequence
open Basic.Sensitivity.Pivotality

variable {I Y : Type*} [DecidableEq I]

/-- A switch is pivotal if and only if it is essential: for some setting of all switches, another
value of this one gives another answer. -/
theorem pivotal_iff_essential (f : (I → Bool) → Y) (i : I) :
    Pivotal f i ↔ Essential.essential (A := fun _ : I => Bool) f i := by
  constructor
  · intro h
    by_contra hn
    apply h
    intro x y agree
    have change : Function.update x i (y i) = y := by
      funext j
      by_cases eq : j = i
      · subst j
        simp
      · rw [Function.update_of_ne eq]
        exact agree j eq
    by_contra ne
    exact hn ⟨x, y i, by rw [change]; exact fun he => ne he.symm⟩
  · rintro ⟨x, a, ne⟩ dep
    exact ne (dep fun j hj => Function.update_of_ne (show j ≠ i from hj) a x)

/-- A unit's pivotal coordinates are exactly those that every sufficient set must contain. -/
theorem dependsOn_iff_pivotal [Fintype I] (f : (I → Bool) → Y) (S : Finset I) :
    DependsOn f (S : Set I) ↔ ∀ i, Pivotal f i → i ∈ S := by
  simp_rw [pivotal_iff_essential]
  exact Essential.sufficient_iff (A := fun _ : I => Bool) f S

/-- A part with at most the given power-of-two capacity. -/
noncomputable def leftBlock (M : Finset I) (b : ℕ) : Finset I :=
  (exists_subset_card_eq (s := M) (min_le_right (2 ^ b) #M)).choose

omit [DecidableEq I] in
private theorem block_spec (M : Finset I) (b : ℕ) :
    leftBlock M b ⊆ M ∧ #(leftBlock M b) = min (2 ^ b) #M :=
  (exists_subset_card_eq (s := M) (min_le_right (2 ^ b) #M)).choose_spec

variable [DecidableEq Y]

/-- A decision tree that returns the previously certified inputs together with one
more. The set `M` contains the differing positions and has size at most `2^b`. -/
noncomputable def locate (R : Finset I) (a : Y) :
    ℕ → Finset I → (I → Bool) → (I → Bool) → QueryTree (I → Bool) Y (Finset I)
  | 0, M, _, _ => .done (R ∪ M)
  | b + 1, M, x, y =>
    let L := leftBlock M b
    let z := L.piecewise y x
    .ask z fun c =>
      if c = a then locate R a b (M \ L) z y else locate R a b L x z

theorem locate_depth (R : Finset I) (a : Y) (b : ℕ) (M : Finset I)
    (x y : I → Bool) (f : (I → Bool) → Y) : QueryTree.depth f (locate R a b M x y) ≤ b := by
  induction b generalizing M x y with
  | zero => simp [locate, QueryTree.depth]
  | succ b ih =>
    rw [locate]
    simp only [QueryTree.depth, QueryTree.queries_ask, List.length_cons]
    split <;> exact Nat.succ_le_succ (ih ..)

/-- The output of bisection certifies an actual single-coordinate change on this unit. -/
theorem locate_correct (R : Finset I) {a : Y} {b : ℕ} {M : Finset I}
    {x y : I → Bool} {f : (I → Bool) → Y} (size : #M ≤ 2 ^ b)
    (diff : ∀ i, i ∉ M → x i = y i) (left : f x = a) (right : f y ≠ a) :
    ∃ i ∈ M, Pivotal f i ∧ QueryTree.run f (locate R a b M x y) = insert i R := by
  induction b generalizing M x y with
  | zero =>
    have ne : M.Nonempty := by
      by_contra hn
      exact right ((congrArg f (funext fun i => diff i (fun h => hn ⟨i, h⟩))).symm.trans left)
    have one : #M = 1 := le_antisymm size (card_pos.mpr ne)
    obtain ⟨i, rfl⟩ := card_eq_one.mp one
    refine ⟨i, mem_singleton_self i, ?_, by simp [locate]⟩
    intro dep
    have eq : f x = f y := dep fun j hj => diff j (by simpa using hj)
    exact right (eq.symm.trans left)
  | succ b ih =>
    obtain ⟨sub, count⟩ := block_spec M b
    rw [locate]
    simp only [QueryTree.run_ask]
    split
    · next hz =>
      have small : #(M \ leftBlock M b) ≤ 2 ^ b := by
        rw [card_sdiff_of_subset sub, count]
        rw [pow_succ] at size
        omega
      obtain ⟨i, hi, pivot, out⟩ := ih small (fun j hj => by
        by_cases mem : j ∈ leftBlock M b
        · simp [mem]
        · rw [piecewise_eq_of_notMem _ _ _ mem]
          exact diff j fun h => hj (mem_sdiff.mpr ⟨h, mem⟩)) hz right
      exact ⟨i, (mem_sdiff.mp hi).1, pivot, out⟩
    · next hz =>
      have small : #(leftBlock M b) ≤ 2 ^ b := count.trans_le (min_le_left _ _)
      obtain ⟨i, hi, pivot, out⟩ := ih small (fun j hj => by simp [hj]) left hz
      exact ⟨i, sub hi, pivot, out⟩

variable [Fintype I]

/-- Use the first setting on the unknown coordinates and the second setting elsewhere.
The two queried inputs therefore agree on the certified set. -/
noncomputable def pairedPolicy (b : ℕ) : Policy I Y :=
  fun R x y =>
    let z := R.piecewise y x
    .ask z fun a => .ask y fun c =>
      if c = a then .done R else locate R a b Rᶜ z y

/-- A trial with no disagreement makes exactly two reads and keeps its certificates. -/
theorem pairedPolicy_same (b : ℕ) (R : Finset I) (x y : I → Bool) (f : (I → Bool) → Y)
    (agree : f y = f (R.piecewise y x)) :
    QueryTree.run f (pairedPolicy b R x y) = R ∧
    QueryTree.depth f (pairedPolicy b R x y) = 2 := by
  simp [pairedPolicy, QueryTree.depth, agree]

/-- A trial with a disagreement adds a new pivotal input and makes at most `b` extra reads. -/
theorem pairedPolicy_diff {b : ℕ} (bits : Fintype.card I ≤ 2 ^ b) (R : Finset I)
    (x y : I → Bool) (f : (I → Bool) → Y) (hit : f y ≠ f (R.piecewise y x)) :
    (∃ i ∉ R, Pivotal f i ∧ QueryTree.run f (pairedPolicy b R x y) = insert i R) ∧
    QueryTree.depth f (pairedPolicy b R x y) ≤ 2 + b := by
  obtain ⟨i, hi, pivot, found⟩ := locate_correct R (M := Rᶜ) ((card_le_univ _).trans bits)
    (x := R.piecewise y x) (y := y) (fun j hj => by simp [show j ∈ R by simpa using hj]) rfl hit
  constructor
  · exact ⟨i, mem_compl.mp hi, pivot, by simpa [pairedPolicy, hit] using found⟩
  · simp only [pairedPolicy, QueryTree.depth, QueryTree.queries_ask, ite_eq_right hit, List.length_cons]
    rw [add_comm 2]
    exact Nat.succ_le_succ (Nat.succ_le_succ (locate_depth ..))

end WhichStep.Parents
