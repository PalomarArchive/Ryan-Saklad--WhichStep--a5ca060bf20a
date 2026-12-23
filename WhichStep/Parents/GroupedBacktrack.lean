module

public import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
public import WhichStep.Parents.GroupedBacktrackStatement
public import WhichStep.Parents.GroupedBacktrackWalk
public import WhichStep.Parents.GroupedPrefix
public import WhichStep.Parents.GroupedWitness

/-! # Adaptive recovery on one unit from a covering list with errors

Read two copies of the list, storing the reports. For each remaining input, choose
disjoint pairs of reports disagreeing within a cell of the known inputs. Use a walk
with backtracking to certify one new input. Reports are reused across searches, so
each search must work even if all the wrong stored reports are among its pairs.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset Basic.Sequence

variable {I Y : Type*} [Fintype I] [DecidableEq I] [DecidableEq Y]

namespace Backtrack

/-- With the reports fixed, each search uses a plan depending only on the inputs
already certified. A successful walk calls the next search with one more input. -/
noncomputable def discover (b e : ℕ) (plan : Finset I → List (Pair I)) :
    ℕ → Finset I → QueryTree (I → Bool) Y (Finset I)
  | 0, R => .done R
  | m+1, R =>
    if (plan R).isEmpty then .done R
    else walk b e R (discover b e plan m) (b + 3 * e + 1) ((plan R).map fun z => (0, z))

/-- The plan can cost `a` bad pairs in each round even when only `a` errors were spent
before the searches started. The walk therefore credits at most `e-a` errors to new reads. -/
theorem discover_ok {b e a : ℕ} (cap : Fintype.card I ≤ 2 ^ b)
    {f : (I → Bool) → Y} {S : Finset I} (fs : ∀ i, i ∈ S ↔ Pivotal f i)
    (plan : Finset I → List (Pair I))
    (ok : ∀ R, R ⊆ S → (R = S ∧ plan R = []) ∨
      ((plan R).length = e + 1 ∧ (∀ z ∈ plan R, z.1 ≠ z.2 ∧ ∀ i ∈ R, z.1 i = z.2 i) ∧
        (plan R).countP (fun z => decide (f z.1 = f z.2)) ≤ a))
    (m k : ℕ) (R : Finset I) (sub : R ⊆ S) (room : #S ≤ #R + m) (errors : a + k ≤ e) :
    ReadGuarantee f S (discover b e plan m R) k (3 * m * (b + 3 * e + 1)) := by
  induction m generalizing R k with
  | zero =>
    simp only [discover, ReadGuarantee]
    exact eq_of_subset_of_card_le sub (by omega)
  | succ m ih =>
    rw [discover]
    rcases ok R sub with ⟨eq, nil⟩ | ⟨len, agr, bound⟩
    · rw [nil]; exact eq
    · have some : (plan R).isEmpty = false := by
        cases h : plan R <;> simp [h] at len ⊢
      rw [some, ite_eq_right (by decide : ¬ false = true),
        show 3 * (m + 1) * (b + 3 * e + 1) =
          3 * (b + 3 * e + 1) + 3 * m * (b + 3 * e + 1) by ring]
      refine walk_ok (Ready.initial cap _ len.le fun z hz => (agr z hz).2)
        (initial_credit _ _ len (le_trans (Nat.add_le_add_right bound _) errors)) ?_
      intro i hi pivot j le
      refine ih j (insert i R) (insert_subset ((fs i).mpr pivot) sub) ?_ (by omega)
      rw [card_insert_of_notMem hi]
      omega

end Backtrack

/-- An arbitrary list with at least twice the required multiplicity can supply the
initial reads. The witnesses need disjoint indices, even if the settings repeat. -/
theorem sparseAdaptiveReads_of_rows {J : Type*} [Fintype J] [DecidableEq J]
    (Y : Type*) [Nonempty Y] [DecidableEq Y] {r e b : ℕ}
    (hd : r ≤ Fintype.card I) (cap : Fintype.card I ≤ 2 ^ b) (rows : J → I → Bool)
    (cover : ∀ A : Finset I, #A = r → ∀ p : A → Bool, 2 * (e + 1) ≤ #{j | view A (rows j) = p}) :
    AdaptiveReadCorrects I Y r e (Fintype.card J + 3 * r * (b + 3 * e + 1)) := by
  obtain ⟨plan, ok⟩ := noisy_roots (Y := Y) rows hd cover
  refine ⟨noisyPrefix rows (fun y => Backtrack.discover b e (plan y) r ∅), ?_⟩
  intro f S size fs
  apply noisyPrefix_ok
  intro y k errors
  refine Backtrack.discover_ok cap fs (plan y)
    (fun R sub => ok f S size fs y R sub (by omega)) r k ∅ (empty_subset _) ?_ errors
  simpa using size

theorem sparseAdaptiveReads : SparseAdaptiveReads := by
  intro I _ _ Y _ _ r e b xs hd cap cover
  obtain ⟨rows, twice⟩ := duplicate_cover xs cover
  simpa only [Fintype.card_fin] using sparseAdaptiveReads_of_rows Y hd cap rows twice

end WhichStep.Parents
