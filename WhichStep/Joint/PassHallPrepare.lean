module

public import WhichStep.Joint.PassHallSolve
public import WhichStep.Replay.RescueProgramCount

/-! # Preparing the projected right sides from the coverage table

Given the indexed history and answer rows and the table of which answers fit each
envelope, sum the available mass at each history and take the minimum. Membership
of a subset is read from its bit vector. The factual history and token are indices.
-/

@[expose] public section

namespace WhichStep.Joint

open Replay Basic.Sequence Replay.Counted Finset
open Basic.Coding (writeBinary)

variable {E : Type} [Fintype E] [DecidableEq E] {A : AgentTable}
  {s : Fin A.steps → Fin A.tokens} (r : Fin A.steps)
  (fits : (Fin r → Fin A.tokens) → Fin A.tokens → E → Prop)
  [∀ h b e, Decidable (fits h b e)]

/-- Look for a covering envelope in the subset, apply the factual pin, and contribute
either the input mass or zero. -/
def hallContribution (s : Fin A.steps → Fin A.tokens) (r : Fin A.steps)
    (fits : (Fin r → Fin A.tokens) → Fin A.tokens → E → Prop)
    [∀ h b e, Decidable (fits h b e)] (S : Finset E)
    (h : Fin r → Fin A.tokens) (b : Fin A.tokens) : Counted ℕ := do
  let ok ← search fun e : E => do
    let used ← look (decide (e ∈ S))
    let covers ← look (decide (fits h b e))
    look (used && covers)
  let other ← look (decide (h ≠ past s r))
  let hit ← look (decide (b = s r))
  let pin ← look (other || hit)
  let keep ← look (ok && pin)
  let mass ← look (A.parts (List.ofFn h) b)
  Counted.number (if keep then mass else 0)

/-- Compute the complete table of right sides for integer elimination. -/
def hallPrepare (s : Fin A.steps → Fin A.tokens) (r : Fin A.steps)
    (fits : (Fin r → Fin A.tokens) → Fin A.tokens → E → Prop)
    [∀ h b e, Decidable (fits h b e)] : Counted (Finset E → ℕ) :=
  table fun S => least A.denominator fun h => total (hallContribution (A := A) s r fits S h)

variable (run : IsFailedRun A s)

open Classical in
private theorem contribution_sum (S : Finset E) (h : Fin r → Fin A.tokens) :
    (∑ b, (hallContribution (A := A) s r fits S h b).value) =
      ∑ b with ∃ e ∈ S, hallAllowed s r fits h e b, A.parts (List.ofFn h) b := by
  rw [sum_filter]
  refine sum_congr rfl fun b _ => ?_
  simp only [hallContribution, bind_value, look_value, number_value, search_value,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hallAllowed, imp_iff_not_or]
  simp only [← and_assoc, exists_and_right]

include run

/-- Each set of envelopes demands a single pass over all history and answer pairs.
The number of arithmetic and table operations is linear in the binary input length
for a fixed number of envelopes. -/
theorem hallPrepare_spec (question : List ℕ) :
    let n := ((A.numbers ++ question).foldr writeBinary []).length
    let d := Fintype.card E
    let prepared := hallPrepare (A := A) s r fits
    prepared.value = hallParts A s r fits ∧
    prepared.steps ≤ 2 ^ d * (n * (4 * d + 8) + 1) ∧
    prepared.largest.size ≤ max n (d + 1) := by
  classical
  let n := ((A.numbers ++ question).foldr writeBinary []).length
  let d := Fintype.card E
  let H := Fin r → Fin A.tokens
  let f (S : Finset E) (h : H) := hallContribution (A := A) s r fits S h
  let B := max A.denominator (max n (2 ^ d))
  have den : A.denominator ≤ B := le_max_left _ _
  have hpos : 0 < A.tokens := Nat.zero_lt_of_lt (s r).isLt
  obtain ⟨hn, hd⟩ := PassGridBits.binary_input A question
  have size : Fintype.card H * A.tokens ≤ n := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_succ]
    exact (Nat.pow_le_pow_right hpos r.isLt).trans hn
  have histories : Fintype.card H ≤ n := (Nat.le_mul_of_pos_right _ hpos).trans size
  have tokens : A.tokens ≤ n :=
    (Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.mpr ⟨past s r⟩)).trans size
  have sum (S : Finset E) (h : H) : (∑ b, (f S h b).value) ≤ A.denominator := by
    rw [show f S h = hallContribution (A := A) s r fits S h from rfl, contribution_sum]
    exact PassGridBits.sum_le run (by rw [List.length_ofFn]; exact r.isLt) _
  refine ⟨?_, ?_, ?_⟩
  · funext S
    let mass (h : H) := ∑ b, (f S h b).value
    have eq : hallParts A s r fits S = univ.inf' ⟨past s r, mem_univ _⟩ mass := by
      unfold hallParts
      exact congrArg (univ.inf' ⟨past s r, mem_univ _⟩)
        (funext fun h => (contribution_sum (s := s) r fits S h).symm)
    rw [eq]
    change univ.fold min A.denominator mass = _
    apply le_antisymm
    · apply le_inf'
      exact fun h hh => (fold_min_le _).mpr (.inr ⟨h, hh, le_rfl⟩)
    · exact (le_fold_min _).mpr ⟨(inf'_le mass (mem_univ _)).trans (sum S (past s r)),
        fun h hh => inf'_le mass hh⟩
  · have steps (S : Finset E) (h : H) (b) : (f S h b).steps = 4 * d + 6 := by
      simp only [f, hallContribution, bind_steps, search_steps, look_steps, number_steps,
        sum_const, card_univ, smul_eq_mul, d]
      ring
    change (∑ S : Finset E, ((∑ h : H, ((∑ b, ((f S h b).steps + 1)) + 1)) + 1)) ≤ _
    simp only [steps, sum_const, card_univ, smul_eq_mul, Fintype.card_fin, Fintype.card_finset]
    apply Nat.mul_le_mul_left
    apply Nat.add_le_add_right
    calc
      _ = (Fintype.card H * A.tokens) * (4 * d + 7) + Fintype.card H := by ring
      _ ≤ n * (4 * d + 7) + n := Nat.add_le_add (Nat.mul_le_mul_right _ size) histories
      _ = n * (4 * d + 8) := by ring
  · have bound : B.size ≤ max n (d + 1) := by
      rw [Nat.size_le]
      refine max_lt_iff.mpr ⟨Nat.size_le.mp (hd.trans (le_max_left _ _)), ?_⟩
      exact max_lt_iff.mpr ⟨lt_of_le_of_lt (le_max_left _ _) Nat.lt_two_pow_self,
        Nat.size_le.mp (by rw [Nat.size_pow]; exact le_max_right _ _)⟩
    apply le_trans _ bound
    apply Nat.size_le_size
    have hN : n ≤ B := (le_max_left _ _).trans (le_max_right _ _)
    have sets : 2 ^ d ≤ B := (le_max_right _ _).trans (le_max_right _ _)
    refine table_largest_le (by rw [Fintype.card_finset]; exact sets) fun S => ?_
    refine max_le den (max_le (histories.trans hN) (Finset.sup_le fun h _ => ?_))
    refine total_largest_le ((sum S h).trans den) (by rw [Fintype.card_fin]; exact tokens.trans hN)
      fun b => ?_
    have read := (PassGridBits.parts_le run (h := List.ofFn h)
      (by rw [List.length_ofFn]; exact r.isLt) b).trans den
    have dB := (Nat.lt_two_pow_self (n := d)).le.trans sets
    change max (max (Fintype.card E) (univ.sup fun _ : E => (0 : ℕ)))
      (max 0 (max 0 (max 0 (max 0 (max 0 (if _ then A.parts (List.ofFn h) b else 0)))))) ≤ B
    refine max_le (max_le dB (Finset.sup_le fun _ _ => Nat.zero_le _)) ?_
    simp only [Nat.zero_max]
    split
    · exact read
    · exact Nat.zero_le _

/-- Prepare all subset capacities once, then reuse that table in every feasibility test. -/
noncomputable def hallPreparedSolve (A : AgentTable) (s : Fin A.steps → Fin A.tokens)
    (D : Finset (Fin A.steps)) (r u v : Fin A.steps) (n : ℕ) : Counted ℕ := by
  classical
  let fit := hallGridFits A s D r u v n
  let : ∀ h b e, Decidable (fit h b e) := fun h b e => by
    unfold fit hallGridFits
    infer_instance
  exact do
    let cap ← hallPrepare (A := A) s r fit
    hallScan (n ^ 2) (hallSolve (A.parts (before [] s r) (s r)) cap gridAreaNumerator)

/-- The full bound from the indexed coverage table to the returned integer. The work
is linear in binary input length at fixed resolution. It includes computing every
cut capacity, testing every threshold and selecting the least successful one. -/
theorem passHallPrepared [Inhabited (Fin A.tokens)] (c : Fin A.tokens)
    (D : Finset (Fin A.steps)) (r u v : Fin A.steps)
    (last : ∀ i, u < i → Varies (completed A.kernel A.steps c) s D i → i = v)
    (lt : r < u) (out : u ∉ D)
    (fixed : ∀ i < r, ¬ Varies (completed A.kernel A.steps c) s D i)
    (between : ∀ i : Fin A.steps, r < i → i < u → ¬ Varies (completed A.kernel A.steps c) s D i)
    (question : List ℕ) {m : ℕ} (hm : 0 < m) :
    let N := ((A.numbers ++ question).foldr writeBinary []).length
    let n := m + 1
    let d := Fintype.card (PassGrid.Grid n)
    let M := n ^ 2
    let result := hallPreparedSolve A s D r u v n
    let bits := ((max A.denominator M).size + 1) * 2 ^ d
    (∃ L : ℝ, IsLeast (attainable A.kernel s (Pass A.success D)) L ∧
      L ≤ (result.value : ℝ) / M ∧ (result.value : ℝ) / M ≤ L + 2 / (m : ℝ)) ∧
    result.steps ≤ 2 ^ d * (N * (4 * d + 8) + 1) +
      (M + 1) * (StateElimination.work d (3 + 2 ^ d + d) + 2) ∧
    result.largest.size ≤ max (max N (d + 1)) (max (M + 1).size bits) := by
  classical
  let n := m + 1
  let fit := hallGridFits A s D r u v n
  let : ∀ h b e, Decidable (fit h b e) := fun h b e => by
    unfold fit hallGridFits
    infer_instance
  let pre := hallPrepare (A := A) s r fit
  let scan := hallScan (n ^ 2) (hallGridTest A s D r u v n)
  obtain ⟨eq, cost, bits⟩ := hallPrepare_spec r fit run question
  obtain ⟨result, steps, size⟩ := passHallSolve run c D r u v last lt out fixed between hm
  have composed : hallPreparedSolve A s D r u v n =
      ⟨scan.value, pre.steps + scan.steps, max pre.largest scan.largest⟩ := by
    change pre.value = _ at eq
    change (pre >>= fun cap => hallScan (n ^ 2)
      (hallSolve (A.parts (before [] s r) (s r)) cap gridAreaNumerator)) = _
    let act := fun cap => hallScan (n ^ 2)
      (hallSolve (A.parts (before [] s r) (s r)) cap (gridAreaNumerator (m := n)))
    exact congrArg (fun z => (⟨(act z).value, pre.steps + (act z).steps,
      max pre.largest (act z).largest⟩ : Counted ℕ)) eq
  dsimp only
  rw [show m + 1 = n from rfl, composed]
  refine ⟨result, Nat.add_le_add cost steps, ?_⟩
  change (max pre.largest scan.largest).size ≤ _
  rcases max_choice pre.largest scan.largest with e | e
  · rw [e]
    exact bits.trans (le_max_left _ _)
  · rw [e]
    exact size.trans (le_max_right _ _)

end WhichStep.Joint
