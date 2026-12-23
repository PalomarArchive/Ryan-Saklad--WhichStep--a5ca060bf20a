module

public import WhichStep.Joint.EarlyDefaults
public import WhichStep.Joint.EarlyProfilesCostStatement
public import WhichStep.Joint.QuantilePass

/-! # Independence at the cut

Exchanging suffixes between independent tables is an involution. Its change of variables
separates the random incoming set from the law used to evaluate it.
-/

@[expose] public section

namespace WhichStep.Joint.EarlyProfiles

open Basic.Probability
open EarlyDefaults Quantile
open scoped Classical

variable {T : ℕ}

private theorem splice_atom {X : Fin T → Type} (r : Fin T) (q p : (i : Fin T) → X i → ℝ)
    (z y : ∀ i, X i) :
    tensor (splice r q p) (splice r z y) * tensor (splice r p q) (splice r y z) =
      tensor q z * tensor p y := by
  unfold tensor
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases lt : i < r <;> simp [splice, lt, mul_comm]

/-- Sampling two full tables independently and exchanging their suffixes realizes
the product of the first prefix law and the second suffix law. -/
theorem eventMass_splice {X : Fin T → Type} [∀ i, Fintype (X i)] (r : Fin T)
    {q p : (i : Fin T) → X i → ℝ} (hq : ∀ i, IsProbVec (q i)) (hp : ∀ i, IsProbVec (p i))
    (E : Set (∀ i, X i)) :
    eventMass (tensor (splice r q p)) E =
      ∑ z, tensor q z * eventMass (tensor p) {y | splice r z y ∈ E} := by
  let swap : ((∀ i, X i) × (∀ i, X i)) → ((∀ i, X i) × (∀ i, X i)) :=
    fun x => (splice r x.1 x.2, splice r x.2 x.1)
  have inv : Function.Involutive swap := by
    rintro ⟨z, y⟩
    apply Prod.ext <;> funext i <;> by_cases lt : i < r <;> simp [swap, splice, lt]
  have aux : ∀ i, IsProbVec (splice r p q i) := by
    intro i
    unfold splice
    split <;> [exact hp i; exact hq i]
  let f := fun x : (∀ i, X i) × (∀ i, X i) =>
    if x.1 ∈ E then tensor (splice r q p) x.1 * tensor (splice r p q) x.2 else 0
  calc
    _ = ∑ x, f x := by
      rw [Fintype.sum_prod_type, eventMass_def]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : z ∈ E
      · simp only [f, hz, ite_true, ← Finset.mul_sum, (isProbVec_tensor aux).sum_eq_one, mul_one]
      · simp [f, hz]
    _ = ∑ x, f (swap x) := (Equiv.sum_comp (Equiv.ofBijective swap inv.bijective) f).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [eventMass_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [f, swap, splice_atom, Set.mem_ofPred_eq, mul_ite, mul_zero]

variable {V : Type} [Fintype V] {s : Fin T → V} {g : List V → Bool} {D : Finset (Fin T)}
  {A : (i : Fin T) → Finset (Fin i → V)} {d : (i : Fin T) → StepRow V i} {I : Finset (Fin T)}
  {z y : (i : Fin T) → StepRow V i} {r : Fin T} {n : ℕ}

theorem incoming_nonempty (le : n ≤ T) : (incoming s D z n).Nonempty := by
  induction n with
  | zero => exact ⟨Fin.elim0, by simp [incoming]⟩
  | succ n ih =>
    rw [incoming, dite_eq_left (show n < T from le)]
    exact nextStarts_nonempty _ (ih (Nat.le_of_succ_le le))

theorem incoming_congr (le : n ≤ T) (eq : ∀ i : Fin T, i.val < n → z i = y i) :
    incoming s D z n = incoming s D y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : n < T := le
    rw [incoming, incoming, dite_eq_left hn, dite_eq_left hn, eq ⟨n, hn⟩ (Nat.lt_succ_self _),
      ih hn.le (fun i lt => eq i (Nat.lt_succ_of_lt lt))]

theorem succeeds_incoming (le : n ≤ T) :
    Succeeds s g D z 0 {Fin.elim0} ↔ Succeeds s g D z n (incoming s D z n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : n < T := le
    rw [incoming, dite_eq_left hn, ih hn.le]
    exact succeeds_step ⟨n, hn⟩ _

/-- Once the incoming histories are fixed, testing for a success reads only the suffix. -/
theorem wins_splice (before : ∀ i ∈ I, i < r) :
    splice r z y ∈ wins s g D A d I ↔
      Succeeds s g D y r (incoming s D (earlyRows A d I z) r) := by
  have eq : incoming s D (earlyRows A d I (splice r z y)) r =
      incoming s D (earlyRows A d I z) r := by
    apply incoming_congr r.isLt.le
    intro i lt
    simp [earlyRows, splice, show i < r from lt]
  have initial : splice r z y ∈ wins s g D A d I ↔
      Succeeds s g D (earlyRows A d I (splice r z y)) 0 {Fin.elim0} := by
    exact wins_iff _
  rw [initial, succeeds_incoming r.isLt.le, eq]
  apply succeeds_congr
  intro i le
  have late : ¬ i < r := not_lt.mpr le
  have omitI : i ∉ I := fun hi => late (before i hi)
  simp [earlyRows, omitI, splice, late]

/-- Evaluate each realized incoming set under the same independent suffix law. -/
theorem wins_mean (before : ∀ i ∈ I, i < r)
    {q p : (i : Fin T) → StepRow V i → ℝ} (hq : ∀ i, IsProbVec (q i)) (hp : ∀ i, IsProbVec (p i)) :
    eventMass (tensor (splice r q p)) (wins s g D A d I) =
      ∑ z, tensor q z * successVector s g D p r (incoming s D (earlyRows A d I z) r) := by
  rw [eventMass_splice r hq hp]
  simp only [wins_splice before, successVector]

end WhichStep.Joint.EarlyProfiles
