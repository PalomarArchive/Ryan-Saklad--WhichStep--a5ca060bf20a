module

public import WhichStep.Parents.GroupedConstruction
public import WhichStep.Parents.GroupedRate

/-! # Read cost of adaptive recovery starting from the constructed covering list

The count of patterns bounds the number of inputs, and any feasible tree must
distinguish all supports of size exactly `r`. These two comparisons control the
cost of bisection and the number of rows, respectively.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset

private theorem inputs_le_patterns {d r : ℕ} (hr : 1 ≤ r) (hd : r ≤ d) :
    d ≤ d.choose r * 2 ^ r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  calc
    _ ≤ (n + 1) * n.choose k := Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))
    _ = _ := Nat.add_one_mul_choose_eq n k
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := k + 1)).le

/-- The deterministic covering construction gives the existence bound with
the same length and multiplicity, for any finite type of columns. -/
theorem CoveringList.exists_of_build : AdaptiveReadList := by
  intro I _ _ r e b size
  obtain ⟨len, _, covered, _⟩ := groupedConstruction I (univ : Finset I).toList
    (nodup_toList _) (toList_toFinset _) r e b size
  exact ⟨_, len, covered⟩

theorem groupedConstructionRate : GroupedConstructionRate := by
  intro I _ _ Y _ _ r e hr hd d b N L
  have size : d.choose r * 2 ^ r ≤ 2 ^ b := Nat.le_pow_clog Nat.one_lt_two _
  obtain ⟨xs, len, cover⟩ := CoveringList.exists_of_build I r e b size
  have works := sparseAdaptiveReads I Y r e (Nat.clog 2 d) xs hd
    (Nat.le_pow_clog Nat.one_lt_two _) cover
  rw [len] at works
  have twice : (e + 1) * (2 * r) ≤ (e + 1) * 2 ^ r :=
    Nat.mul_le_mul_left _ (Nat.mul_le_pow (by decide : 2 ≠ 1) r)
  refine ⟨⟨xs, len, cover⟩, works, ?_, ?_⟩
  · intro T ok
    have count : b ≤ T + r := Nat.clog_le_of_le_pow (by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ ok.choose_le_pow)
    have low := ok.lower hr hd
    have bis : r * Nat.clog 2 d ≤ 3 * T := ok.bisection_lower hr hd
    have spare : e + 1 + r ≤ T := by
      have := Nat.lt_two_pow_self (n := r)
      nlinarith
    have rows : N ≤ 2 ^ (r + 2) * T := by
      refine (Nat.mul_le_mul_left (2 ^ (r + 1))
        (show e + 1 + b ≤ 2 * T by omega)).trans_eq ?_
      rw [pow_succ _ (r + 1), mul_assoc]
    unfold L
    rw [pow_succ _ (r + 2)]
    nlinarith
  · intro many
    have rows : N ≤ 4 * ((e + 1) * 2 ^ r) := by
      refine (Nat.mul_le_mul_left (2 ^ (r + 1))
        (show e + 1 + b ≤ 2 * (e + 1) by omega)).trans_eq ?_
      rw [pow_succ]
      ring
    refine ⟨fun C hc => rows.trans (Nat.mul_le_mul_left 4 (coveringLength_lower hd hc)), ?_⟩
    intro T ok
    have low := ok.lower hr hd
    have name : Nat.clog 2 d ≤ e + 1 :=
      (Nat.clog_le_of_le_pow ((inputs_le_patterns hr hd).trans size)).trans many
    have overhead := Nat.mul_le_mul_left r name
    unfold L
    nlinarith

open Basic.Transformer Basic.Sequence

open Classical in
/-- With an explicit order of switches the deterministic covering construction gives
a single tree working for every fixed decoder tape with at most r pivotal switches.
The error count is along the actual path of the tree. -/
theorem switches_of_constructed_list {I : Type*} [Fintype I] [DecidableEq I]
    (Y : Type*) [DecidableEq Y] [Nonempty Y] (order : List I)
    (nd : order.Nodup) (all : order.toFinset = univ)
    (r e : ℕ) (hd : r ≤ Fintype.card I) :
    let b := Nat.clog 2 ((Fintype.card I).choose r * 2 ^ r)
    let C := 2 ^ (r + 1) * (e + 1 + b)
    ∃ tree : QueryTree (I → Bool) Y (Finset I),
      ∀ {V : Type*} [Fintype V] [DecidableEq V] {d h q f l : ℕ} {U B Q Ω : Type*}
      [MeasurableSpace Ω] (R : DecoderRun V d h q f l U B Q Ω)
      (s : U) (E : SwitchedLoop V I Y) (tape : Fin E.length → Ω),
      let S := univ.filter fun i => Pivotal (E.decision R s tape) i
      #S ≤ r → ReadGuarantee (E.decision R s tape) S tree e
        (2 * C + 3 * r * (Nat.clog 2 (Fintype.card I) + 3 * e + 1)) := by
  intro b C
  obtain ⟨len, _, cover, _⟩ := groupedConstruction I order nd all r e b
    (Nat.le_pow_clog Nat.one_lt_two _)
  exact switches_of_sparse_reads Y hd ⟨_, len, cover⟩

end WhichStep.Parents
