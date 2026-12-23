module

public import WhichStep.Parents.GroupedBacktrack
public import WhichStep.Parents.GroupedRateStatement
public import WhichStep.Parents.GroupedWitnessCost

/-! # Covering and bisection give the order of the noisy adaptive cost

A list that covers the patterns `e+1` times absorbs the per-input overhead from
backtracking. The opposite bound counts the distinguishable supports and extracts
a covering list along one path of any successful decision tree.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset

variable {I : Type*} [Fintype I] {r e C : ℕ}

/-- Counting the patterns on any single set of columns bounds the list length. -/
theorem coveringLength_lower (hd : r ≤ Fintype.card I) (hc : C ∈ coveringLengths I r e) :
    (e + 1) * 2 ^ r ≤ C := by
  classical
  obtain ⟨xs, rfl, cover⟩ := hc
  obtain ⟨A, _, ha⟩ := exists_subset_card_eq (s := (univ : Finset I)) (by simpa using hd)
  let ys := xs.map (view A)
  have size : (∑ p, ys.count p) = xs.length := by
    simpa [ys] using (Multiset.sum_count_eq_card (m := (ys : Multiset (A → Bool)))
      (fun p _ => mem_univ p))
  have hits : (∑ _ : A → Bool, (e + 1)) ≤ ∑ p, ys.count p :=
    sum_le_sum fun p _ => cover A ha p
  simpa [Fintype.card_fun, ha, mul_comm] using hits.trans_eq size

theorem sparseAdaptiveRate : SparseAdaptiveRate := by
  intro I _ _ Y _ _ r e hr hd
  let b := Nat.clog 2 (Fintype.card I)
  let C := sInf (coveringLengths I r e)
  have leastC : IsLeast (coveringLengths I r e) C := by
    obtain ⟨xs, _, cover⟩ := adaptiveReadList I r e _ (Nat.le_pow_clog Nat.one_lt_two _)
    exact ⟨Nat.sInf_mem ⟨xs.length, xs, rfl, cover⟩, fun _ h => Nat.sInf_le h⟩
  obtain ⟨xs, len, cover⟩ := leastC.1
  have upper := sparseAdaptiveReads I Y r e b xs hd (Nat.le_pow_clog Nat.one_lt_two _) cover
  rw [len] at upper
  let costs := {t | AdaptiveReadCorrects I Y r e t}
  let T := sInf costs
  have leastT : IsLeast costs T :=
    ⟨Nat.sInf_mem ⟨_, upper⟩, fun _ h => Nat.sInf_le h⟩
  have ok : AdaptiveReadCorrects I Y r e T := leastT.1
  obtain ⟨ys, low, covers⟩ := ok.cover_bisection_lower hr hd
  have minLen : C ≤ ys.length := leastC.2 ⟨ys, rfl, covers⟩
  refine ⟨C, T, leastC, leastT, ?_, ?_⟩
  · exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right minLen _) _) low
  · have room : (e + 1) * (2 * r) ≤ C :=
      (Nat.mul_le_mul_left _ (Nat.mul_le_pow (by decide : 2 ≠ 1) r)).trans
        (coveringLength_lower hd leastC.1)
    have cost : T ≤ 2 * C + 3 * r * (b + 3 * e + 1) := leastT.2 upper
    change 2 * T ≤ 13 * C + 6 * (r * b)
    nlinarith

open Basic.Transformer Basic.Sequence

open Classical in
/-- A single tree works for every decoder and every fixed tape on which at most `r`
switches are pivotal. Each query reruns the switched loop on that tape. Up to `e`
reported decisions may be false, even at adaptively chosen settings. -/
theorem switches_of_sparse_reads [DecidableEq I] (Y : Type*) [DecidableEq Y] [Nonempty Y]
    (hd : r ≤ Fintype.card I) (hc : C ∈ coveringLengths I r e) :
    ∃ tree : QueryTree (I → Bool) Y (Finset I),
      ∀ {V : Type*} [Fintype V] [DecidableEq V] {d h q f l : ℕ} {U B Q Ω : Type*}
      [MeasurableSpace Ω] (R : DecoderRun V d h q f l U B Q Ω)
      (s : U) (E : SwitchedLoop V I Y) (tape : Fin E.length → Ω),
      let S := univ.filter fun i => Pivotal (E.decision R s tape) i
      #S ≤ r → ReadGuarantee (E.decision R s tape) S tree e
        (2 * C + 3 * r * (Nat.clog 2 (Fintype.card I) + 3 * e + 1)) := by
  obtain ⟨xs, rfl, cover⟩ := hc
  obtain ⟨tree, good⟩ := sparseAdaptiveReads I Y r e _ xs hd
    (Nat.le_pow_clog Nat.one_lt_two _) cover
  refine ⟨tree, ?_⟩
  intro V _ _ d h q f l U B Q Ω _ R s E tape S size
  exact good _ S size (fun i => by simp [S])

end WhichStep.Parents
