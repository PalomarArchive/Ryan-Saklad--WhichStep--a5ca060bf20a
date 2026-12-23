module

public import WhichStep.Joint.BackwardPassStatement
public import WhichStep.Joint.NessGroupMaximum
public import WhichStep.Joint.RowLaws

/-! # Rules for probabilities under independent rows

`rowMean q P` is the probability of a table property `P` if the complete rows of the steps are
independent with the laws `q`.

* A property of one row has the probability that the law of this row gives it (`rowMean_row`).
* Properties of two different rows are independent (`rowMean_and`).
* If the recorded token of a step was certain, then the run tells nothing about this step, and each
  answer keeps its law (`rowMean_answer`, `rowMean_or`).
* `seededRow` is the law of a row that is read off a random seed.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability

variable {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V} {s : Fin T → V}
  {q : (r : Fin T) → StepRow V r → ℝ}

/-- Properties that agree on all legal tables have the same probabilities. -/
theorem attainable_congr {P Q : (List V → V) → Prop} (same : ∀ u, Legal K s u → (P u ↔ Q u)) :
    attainable K s P = attainable K s Q := by
  ext p
  constructor <;> rintro ⟨Ω, _, μ, f, _, sampler, rfl⟩ <;>
    refine ⟨Ω, _, μ, f, inferInstance, sampler, le_antisymm ?_ ?_⟩ <;>
    exact onRun_mono sampler fun u legal => by simp [same u legal]

open Classical in
/-- The product formula is the mass of an event under independent rows. -/
theorem rowMean_eq_eventMass (q : (r : Fin T) → StepRow V r → ℝ) (P : (List V → V) → Prop) :
    rowMean q P = eventMass (tensor q) {z | P (assembled z)} := by
  rw [rowMean, eventMass_def]
  rfl

open Classical in
/-- A weaker property is at least as likely. -/
theorem rowMean_mono (law : ∀ r, IsProbVec (q r)) {P Q : (List V → V) → Prop}
    (weaker : ∀ u, P u → Q u) : rowMean q P ≤ rowMean q Q := by
  rw [rowMean_eq_eventMass, rowMean_eq_eventMass]
  exact eventMass_mono (isProbVec_tensor law).nonneg fun z h => weaker (assembled z) h

open Classical in
/-- The probability of the opposite. -/
theorem rowMean_not (law : ∀ r, IsProbVec (q r)) (P : (List V → V) → Prop) :
    rowMean q (fun u => ¬ P u) = 1 - rowMean q P := by
  rw [rowMean_eq_eventMass, rowMean_eq_eventMass]
  exact eventMass_compl_eq (isProbVec_tensor law) {z | P (assembled z)}

open Classical in
/-- A condition on the row of one step has the probability that the law of this row gives it. -/
theorem rowMean_row (law : ∀ r, IsProbVec (q r)) (r : Fin T) (E : StepRow V r → Prop) :
    rowMean q (fun u => E fun x => u (List.ofFn x)) = eventMass (q r) {z | E z} := by
  rw [rowMean_eq_eventMass]
  simp only [assembled_ofFn]
  exact (eventMass_pushMass (fun z => z r) (tensor q) {z | E z}).symm.trans
    (congrArg (eventMass · _)
      (pushMass_eval_tensor_of_normalized q r fun i _ => (law i).sum_eq_one))

open Classical in
/-- Conditions on the rows of two different steps are independent. -/
theorem rowMean_and (law : ∀ r, IsProbVec (q r)) {r r' : Fin T} (ne : r ≠ r')
    (E : StepRow V r → Prop) (E' : StepRow V r' → Prop) :
    rowMean q (fun u => (E fun x => u (List.ofFn x)) ∧ E' fun x => u (List.ofFn x)) =
      rowMean q (fun u => E fun x => u (List.ofFn x)) *
        rowMean q (fun u => E' fun x => u (List.ofFn x)) := by
  let S (i : Fin T) : Set (StepRow V i) :=
    {z | (∀ e : i = r, E (e ▸ z)) ∧ ∀ e : i = r', E' (e ▸ z)}
  have first : S r = {z | E z} := Set.ext fun z =>
    ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, fun e => (ne e).elim⟩⟩
  have second : S r' = {z | E' z} := Set.ext fun z =>
    ⟨fun h => h.2 rfl, fun h => ⟨fun e => (ne e.symm).elim, fun _ => h⟩⟩
  have other (i : Fin T) (away : i ≠ r ∧ i ≠ r') : eventMass (q i) (S i) = 1 := by
    rw [show S i = Set.univ from Set.eq_univ_of_forall fun z =>
      ⟨fun e => (away.1 e).elim, fun e => (away.2 e).elim⟩, eventMass_univ, (law i).sum_eq_one]
  have both : {z : (r : Fin T) → StepRow V r | E (z r) ∧ E' (z r')} = {z | ∀ i, z i ∈ S i} :=
    Set.ext fun z =>
      ⟨fun h i => ⟨fun e => by subst e; exact h.1, fun e => by subst e; exact h.2⟩,
        fun h => ⟨(h r).1 rfl, (h r').2 rfl⟩⟩
  rw [rowMean_row law, rowMean_row law, rowMean_eq_eventMass]
  simp only [assembled_ofFn]
  rw [both, eventMass_tensor_pi, Finset.prod_eq_mul r r' ne (fun i _ => other i) (by simp)
    (by simp), first, second]

/-! ### Steps whose recorded token was certain -/

open Classical in
/-- If the recorded token of a step was certain, then the run tells nothing about this step. Each
answer keeps its law. -/
theorem rowMean_answer (hK : IsRowStochastic K) (hq : ∀ r, PosteriorRow K s r (q r)) {r : Fin T}
    (certain : K (before [] s r) (s r) = 1) (x : Fin r → V) (a : V) :
    rowMean q (fun u => u (List.ofFn x) = a) = K (List.ofFn x) a := by
  have below (b : V) : pushMass (fun z : StepRow V r => z x) (q r) b ≤ K (List.ofFn x) b := by
    have := (hq r).cap x b
    rwa [certain, one_mul, Finset.sum_filter] at this
  have total : ∑ b, pushMass (fun z : StepRow V r => z x) (q r) b = ∑ b, K (List.ofFn x) b := by
    rw [pushMass_sum, (hq r).law.sum_eq_one, (hK _).sum_eq_one]
  rw [rowMean_row (fun i => (hq i).law) r fun z => z x = a,
    eventMass_fiber fun z : StepRow V r => z x]
  exact (Finset.sum_eq_sum_iff_of_le fun b _ => below b).mp total a (Finset.mem_univ a)

/-- Answers at two different steps are independent. So one of two trials succeeds with the usual
probability. -/
theorem rowMean_or (hK : IsRowStochastic K) (hq : ∀ r, PosteriorRow K s r (q r)) {r r' : Fin T}
    (ne : r ≠ r') (certain : K (before [] s r) (s r) = 1) (certain' : K (before [] s r') (s r') = 1)
    (x : Fin r → V) (x' : Fin r' → V) (a a' : V) :
    rowMean q (fun u => u (List.ofFn x) = a ∨ u (List.ofFn x') = a') =
      1 - (1 - K (List.ofFn x) a) * (1 - K (List.ofFn x') a') := by
  have law (r) := (hq r).law
  have neither := rowMean_not law fun u => u (List.ofFn x) = a ∨ u (List.ofFn x') = a'
  simp only [not_or] at neither
  rw [rowMean_and law ne (fun z => ¬ z x = a) fun z => ¬ z x' = a',
    rowMean_not law fun u => u (List.ofFn x) = a, rowMean_not law fun u => u (List.ofFn x') = a',
    rowMean_answer hK hq certain, rowMean_answer hK hq certain'] at neither
  linarith

/-! ### Means over one row -/

section Means

omit [Inhabited V]

open Classical in
/-- The mean of a function of a complete row with the law `p`. -/
noncomputable def rowExpect {V : Type} [Fintype V] {r : ℕ} (p w : StepRow V r → ℝ) : ℝ :=
  ∑ z, p z * w z

/-- The entries of an updated vector are means over the row of the step. -/
theorem stepBack_eq_rowExpect (D : Finset (Fin T)) (r : Fin T) (p : StepRow V r → ℝ)
    (v : StartVector V (r + 1)) (B : Finset (Fin r → V)) :
    stepBack s D r p v B = rowExpect p fun z => v (nextStarts s D r z B) := rfl

variable {r : Fin T} {p : StepRow V r → ℝ}

/-- A function that is larger at every row of positive probability has a larger mean. -/
theorem rowExpect_mono (hp : PosteriorRow K s r p) {w w' : StepRow V r → ℝ}
    (le : ∀ z, p z ≠ 0 → w z ≤ w' z) : rowExpect p w ≤ rowExpect p w' := by
  classical
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases pos : p z = 0
  · simp [pos]
  · exact mul_le_mul_of_nonneg_left (le z pos) (hp.law.nonneg z)

/-- Functions that agree at every row of positive probability have the same mean. -/
theorem rowExpect_congr (hp : PosteriorRow K s r p) {w w' : StepRow V r → ℝ}
    (same : ∀ z, p z ≠ 0 → w z = w' z) : rowExpect p w = rowExpect p w' :=
  le_antisymm (rowExpect_mono hp fun z pos => (same z pos).le)
    (rowExpect_mono hp fun z pos => (same z pos).ge)

/-- The mean of a sum. -/
theorem rowExpect_add (p w w' : StepRow V r → ℝ) :
    rowExpect p (fun z => w z + w' z) = rowExpect p w + rowExpect p w' := by
  simp [rowExpect, mul_add, Finset.sum_add_distrib]

open Classical in
/-- If the recorded token of a step was certain, then the mean of a function of one answer is the
mean under the law of this answer. -/
theorem rowExpect_answer (hK : IsRowStochastic K) (hp : PosteriorRow K s r p)
    (certain : K (before [] s r) (s r) = 1) (x : Fin r → V) (m : V → ℝ) :
    rowExpect p (fun z => m (z x)) = ∑ a, K (List.ofFn x) a * m a := by
  have below (b : V) : pushMass (fun z : StepRow V r => z x) p b ≤ K (List.ofFn x) b := by
    have := hp.cap x b
    rwa [certain, one_mul, Finset.sum_filter] at this
  have total : ∑ b, pushMass (fun z : StepRow V r => z x) p b = ∑ b, K (List.ofFn x) b := by
    rw [pushMass_sum, hp.law.sum_eq_one, (hK _).sum_eq_one]
  have same := (Finset.sum_eq_sum_iff_of_le fun b _ => below b).mp total
  rw [rowExpect, ← pushMass_integral fun z : StepRow V r => z x]
  exact Finset.sum_congr rfl fun a mem => by rw [same a mem]

/-- The mean of a constant. -/
theorem rowExpect_const (hp : PosteriorRow K s r p) (c : ℝ) : rowExpect p (fun _ => c) = c := by
  classical
  rw [rowExpect, ← Finset.sum_mul, hp.law.sum_eq_one, one_mul]

end Means

/-! ### Rows that are read off a random seed -/

section Seeds

variable {I : Type} [Fintype I]

open Classical in
/-- The law of the row `row i` for a random seed `i` with the law `p`. -/
noncomputable def seededRow {r : ℕ} (row : I → StepRow V r) (p : I → ℝ) : StepRow V r → ℝ :=
  pushMass row p

omit [Inhabited V] in
open Classical in
/-- A seeded row is possible if it has the recorded answer and each answer keeps its cap. -/
theorem posteriorRow_seeded {r : Fin T} {row : I → StepRow V r} {p : I → ℝ} (law : IsProbVec p)
    (recorded : ∀ i, row i (past s r) = s r)
    (cap : ∀ x a, K (before [] s r) (s r) * ∑ i with row i x = a, p i ≤ K (List.ofFn x) a) :
    PosteriorRow K s r (seededRow row p) := by
  refine ⟨isProbVec_pushMass row law, fun z ne => ?_, fun x a => ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ i, (if row i = z then p i else 0) ≠ 0 from ne)
    rw [← show row i = z from by_contra fun other => hi (ite_eq_right other)]
    exact recorded i
  · have mass := eventMass_pushMass row p {z | z x = a}
    rw [eventMass_eq_sum_filter, eventMass_eq_sum_filter] at mass
    exact (congrArg (K (before [] s r) (s r) * ·) mass).trans_le (cap x a)

omit [Inhabited V] in
/-- A mean over a seeded row is a mean over the seed. -/
theorem rowExpect_seeded {r : ℕ} (row : I → StepRow V r) (p : I → ℝ) (w : StepRow V r → ℝ) :
    rowExpect (seededRow row p) w = ∑ i, p i * w (row i) := by
  classical
  exact pushMass_integral row p w

open Classical in
/-- The probability of a condition on a seeded row is a probability for the seed. -/
theorem rowMean_seeded (law : ∀ r, IsProbVec (q r)) {r : Fin T} {row : I → StepRow V r}
    {p : I → ℝ} (seeded : q r = seededRow row p) (E : StepRow V r → Prop) :
    rowMean q (fun u => E fun x => u (List.ofFn x)) = ∑ i with E (row i), p i := by
  rw [rowMean_row law r E, seeded, seededRow, eventMass_pushMass, eventMass_eq_sum_filter]
  rfl

end Seeds

end WhichStep.Joint
