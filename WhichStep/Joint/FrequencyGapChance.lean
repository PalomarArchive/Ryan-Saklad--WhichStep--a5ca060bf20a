module

public import WhichStep.Joint.FrequencyGapRecursion

/-! # The probability that the first edit works in the example with many labels

Let the rows of the steps be independent with possible laws after the recorded run.

* `Gap.le_rowMean`: suppose that after an initial one every label bit is answered by a one. Then
  every label can be chosen, and the edit works if the trial of some label returns a one. The
  trials belong to different steps, so their answers are independent of each other and of the
  label bits.
* `Gap.rowMean_le`: without errors the edit works only if the trial of some label returns a one.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability

namespace Gap

open Frequency

variable {k : ℕ} {e : (Fin k → Bool) ≃ Fin (2 ^ k)} {p η : ℝ}

/-! ### The path to the trial of a label -/

/-- The step of the trial of the label `b`. -/
def trialStep (e : (Fin k → Bool) ≃ Fin (2 ^ k)) (b : Fin k → Bool) : Fin (labelSteps k) :=
  Fin.natAdd (k + 1) (e b)

/-- The run with an initial one and the label `b` that has a single one among the trials, at the
trial of `b`. -/
def trialPath (e : (Fin k → Bool) ≃ Fin (2 ^ k)) (b : Fin k → Bool) : Fin (labelSteps k) → Bool :=
  Fin.append (Fin.cons true b : Fin (k + 1) → Bool) fun j => decide (j = e b)

/-- The history before the trial of `b`, as a function. -/
def trialHistory (e : (Fin k → Bool) ≃ Fin (2 ^ k)) (b : Fin k → Bool) :
    Fin (trialStep e b) → Bool :=
  past (trialPath e b) (trialStep e b)

theorem trialPath_label (b : Fin k → Bool) (i : Fin (k + 1)) :
    trialPath e b (Fin.castAdd (2 ^ k) i) = (Fin.cons true b : Fin (k + 1) → Bool) i :=
  Fin.append_left _ _ i

theorem trialPath_trial (b : Fin k → Bool) (j : Fin (2 ^ k)) :
    trialPath e b (Fin.natAdd (k + 1) j) = decide (j = e b) :=
  Fin.append_right _ _ j

theorem ofFn_trialPath (b : Fin k → Bool) : List.ofFn (trialPath e b) =
    (true :: List.ofFn b) ++ List.ofFn fun j : Fin (2 ^ k) => decide (j = e b) := by
  rw [trialPath, List.ofFn_fin_append]
  simp

theorem ofFn_trialHistory (b : Fin k → Bool) :
    List.ofFn (trialHistory e b) = trialStart e b := by
  rw [trialHistory, ofFn_past, before, List.nil_append, ofFn_trialPath]
  have cut : (trialStep e b).val = (true :: List.ofFn b).length + e b := by
    simp [trialStep]
  rw [cut, List.take_length_add_append, trialStart, List.cons_append]
  congr 2
  refine List.eq_replicate_iff.mpr ⟨by simp, fun a mem => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp mem
  have lt : j < e b := (lt_min_iff.mp hj).1
  simp only [List.getElem_ofFn, decide_eq_false_iff_not]
  exact fun eq => lt.ne (congrArg Fin.val eq)

theorem trialStep_injective : Function.Injective (trialStep e) := fun _ _ eq =>
  e.injective (Fin.natAdd_injective _ _ eq)

/-- The recorded run fails. -/
theorem someTrial_zeroRun (k : ℕ) : someTrial k (List.ofFn (zeroRun k)) = false := by
  rw [Bool.eq_false_iff]
  intro win
  obtain ⟨a, mem, one⟩ := List.any_eq_true.mp win
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_drop mem)
  exact absurd one (by simp [zeroRun])

/-! ### When the edit works -/

/-- The rows that answer every history with an initial one by a one. -/
def labelRow (n : ℕ) : Set (StepRow Bool n) :=
  {row | ∀ y : Fin n → Bool, (List.ofFn y).head? = some true → row y = true}

/-- The rows of step `r` that keep every label available. This is a condition on the steps that
choose the label. -/
def openRows (r : Fin (labelSteps k)) : Set (StepRow Bool r) :=
  {row | r.val ≤ k → row ∈ labelRow r}

/-- The rows of step `r` whose trial fails, if `r` is the step of a trial. -/
def missedRows (e : (Fin k → Bool) ≃ Fin (2 ^ k)) (r : Fin (labelSteps k)) :
    Set (StepRow Bool r) :=
  {row | ∀ b, (eq : trialStep e b = r) → row (eq ▸ trialHistory e b) = false}

variable {z : (r : Fin (labelSteps k)) → StepRow Bool r}

/-- The edit works if every label is available and some trial returns a one. -/
theorem succeeds_of_hit (labels : ∀ r, z r ∈ openRows r) {b : Fin k → Bool}
    (hit : z (trialStep e b) (trialHistory e b) = true) :
    Succeeds (zeroRun k) (someTrial k) {firstStep k} z 0 {Fin.elim0} := by
  refine ⟨trialPath e b, ?_, ⟨_, Finset.mem_singleton_self _, fun i lt => by omega⟩,
    fun i _ => ?_⟩
  · have cut : (List.ofFn (trialPath e b)).drop (k + 1) =
        List.ofFn fun j : Fin (2 ^ k) => decide (j = e b) := by
      rw [ofFn_trialPath, List.drop_append]
      simp
    rw [someTrial, cut, List.any_eq_true]
    exact ⟨true, List.mem_ofFn.mpr ⟨e b, by simp⟩, rfl⟩
  · by_cases zero : trialPath e b i = false
    · exact .inr (.inl zero)
    have one : trialPath e b i = true := by simpa using zero
    induction i using Fin.addCases with
    | left i =>
      by_cases first : i.val = 0
      · exact .inl (Finset.mem_singleton.mpr (Fin.ext first))
      · refine .inr (.inr ?_)
        rw [one]
        refine (labels (Fin.castAdd (2 ^ k) i) (Nat.lt_succ_iff.mp i.isLt) _ ?_).symm
        have start : trialPath e b (Fin.castAdd (2 ^ k) 0) = true := trialPath_label b 0
        have pos : 0 < (Fin.castAdd (2 ^ k) i).val := Nat.pos_of_ne_zero first
        rw [List.head?_eq_getElem?, List.getElem?_ofFn]
        simp only [pos, dite_true]
        exact congrArg some start
    | right j =>
      rw [trialPath_trial] at one
      obtain rfl : j = e b := of_decide_eq_true one
      refine .inr (.inr ?_)
      rw [trialPath_trial, decide_eq_true rfl]
      exact hit.symm

/-- Without errors, the edit works on a legal table only if some trial returns a one. -/
theorem hit_of_succeeds (legal : Legal (labelKernel e p 0) (zeroRun k) (assembled z))
    (win : Succeeds (zeroRun k) (someTrial k) {firstStep k} z 0 {Fin.elim0}) :
    ∃ b, z (trialStep e b) (trialHistory e b) = true := by
  obtain ⟨x, win, -, path⟩ := win
  obtain ⟨j, one⟩ : ∃ j : Fin (2 ^ k), x (Fin.natAdd (k + 1) j) = true := by
    have cut : (List.ofFn x).drop (k + 1) =
        List.ofFn fun j : Fin (2 ^ k) => x (Fin.natAdd (k + 1) j) := by
      apply List.ext_getElem
      · simp
      · intro i _ _
        simp [Fin.natAdd]
    rw [someTrial, cut, List.any_eq_true] at win
    obtain ⟨a, mem, ha⟩ := win
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp mem
    exact ⟨j, ha⟩
  have natural : z (Fin.natAdd (k + 1) j) (past x (Fin.natAdd (k + 1) j)) = true := by
    rcases path (Fin.natAdd (k + 1) j) (Nat.zero_le _) with mem | hold | run
    · have := congrArg Fin.val (Finset.mem_singleton.mp mem)
      simp [firstStep] at this
    · rw [one] at hold
      exact absurd hold (by simp [zeroRun])
    · rw [← run, one]
  have len : (List.ofFn (past x (Fin.natAdd (k + 1) j))).length = k + 1 + j := by simp
  have pos := (legal.1 (List.ofFn (past x (Fin.natAdd (k + 1) j)))
    (by rw [List.length_ofFn]; exact (Fin.natAdd (k + 1) j).isLt)).1
  rw [assembled_ofFn, natural, labelKernel, bernoulliVec_apply_true] at pos
  have trial : ∃ b, List.ofFn (past x (Fin.natAdd (k + 1) j)) = trialStart e b := by
    by_contra no
    rw [chance_other no fun label => by omega] at pos
    exact pos.false
  obtain ⟨b, eq⟩ := trial
  obtain rfl : j = e b := by
    apply Fin.ext
    have := congrArg List.length eq
    rw [len, length_trialStart] at this
    omega
  refine ⟨b, ?_⟩
  have history : trialHistory e b = past x (trialStep e b) :=
    List.ofFn_injective ((ofFn_trialHistory b).trans eq.symm)
  rw [history]
  exact natural

/-! ### Probabilities of the parts -/

section Masses

variable {q : (r : Fin (labelSteps k)) → StepRow Bool r → ℝ}

/-- A product of factors in `[0, 1]` is at least one minus the sum of the losses. -/
theorem one_sub_sum_le_prod {ι : Type} (S : Finset ι) {a x : ι → ℝ} (h0 : ∀ i, 0 ≤ a i)
    (h1 : ∀ i, a i ≤ 1) (h : ∀ i, 1 - x i ≤ a i) : 1 - ∑ i ∈ S, x i ≤ ∏ i ∈ S, a i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have p0 : 0 ≤ ∏ j ∈ S, a j := Finset.prod_nonneg fun j _ => h0 j
    have p1 : ∏ j ∈ S, a j ≤ 1 := Finset.prod_le_one₀ (fun j _ => h0 j) fun j _ => h1 j
    nlinarith [h0 i, h1 i, h i]

/-- The trial of the label `b` fails with this probability. -/
noncomputable def missChance (e : (Fin k → Bool) ≃ Fin (2 ^ k))
    (q : (r : Fin (labelSteps k)) → StepRow Bool r → ℝ) (b : Fin k → Bool) : ℝ :=
  eventMass (q (trialStep e b)) {row | row (trialHistory e b) = false}

/-- The trials belong to different steps, so the probability that all of them fail is a product. -/
theorem prod_missedRows : ∏ j : Fin (2 ^ k), eventMass (q (Fin.natAdd (k + 1) j))
    (missedRows e (Fin.natAdd (k + 1) j)) = ∏ b, missChance e q b := by
  rw [← Equiv.prod_comp e]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [missChance]
  congr 1
  ext row
  constructor
  · exact fun all => all b rfl
  · intro miss b' eq
    obtain rfl := trialStep_injective eq
    exact miss

theorem missedRows_label (i : Fin (k + 1)) :
    missedRows e (Fin.castAdd (2 ^ k) i) = Set.univ := by
  refine Set.eq_univ_of_forall fun row b eq => ?_
  have := congrArg Fin.val eq
  simp only [trialStep, Fin.val_natAdd, Fin.val_castAdd] at this
  omega

theorem openRows_trial (j : Fin (2 ^ k)) : openRows (Fin.natAdd (k + 1) j) = Set.univ := by
  refine Set.eq_univ_of_forall fun row le => ?_
  simp only [Fin.val_natAdd] at le
  omega

variable (p1 : p ≤ 1) (ηp : η ≤ p) (η0 : 0 ≤ η) (η1 : η < 1)
  (hq : ∀ r, PosteriorRow (labelKernel e p η) (zeroRun k) r (q r))

include η1 hq

theorem missChance_le (b : Fin k → Bool) : missChance e q b ≤ (1 - p) / (1 - η) := by
  have cap := eventMass_answer_le (observed η1) (hq (trialStep e b)) (trialHistory e b) false
  rwa [factual_chance, ofFn_trialHistory, labelKernel, chance_trial,
    bernoulliVec_apply_false] at cap

theorem le_missChance (b : Fin k → Bool) : 1 - p / (1 - η) ≤ missChance e q b := by
  have cap := eventMass_answer_le (observed η1) (hq (trialStep e b)) (trialHistory e b) true
  rw [factual_chance, ofFn_trialHistory, labelKernel, chance_trial,
    bernoulliVec_apply_true] at cap
  have rest := eventMass_compl_eq (row_law (hq (trialStep e b)))
    {row | row (trialHistory e b) = true}
  have same : {row : StepRow Bool (trialStep e b) | row (trialHistory e b) = true}ᶜ =
      {row | row (trialHistory e b) = false} := by
    ext row
    simp
  rw [same] at rest
  rw [missChance, rest]
  linarith

include η0

/-- The step after `m + 1` tokens loses one of its `2 ^ m` required answers with at most this
probability. -/
theorem openRows_compl_le {r : Fin (labelSteps k)} {m : ℕ} (hr : r.val = m + 1) :
    eventMass (q r) (openRows r)ᶜ ≤ 2 ^ m * (η / (1 - η)) := by
  obtain ⟨n, lt⟩ := r
  dsimp only at hr
  subst hr
  let r : Fin (labelSteps k) := ⟨m + 1, lt⟩
  have nonneg := (row_law (hq r)).nonneg
  by_cases label : m + 1 ≤ k
  · have cover : (openRows r)ᶜ ⊆
        ⋃ b : Fin m → Bool, {row : StepRow Bool r | row (Fin.cons true b) = false} := by
      intro row bad
      simp only [openRows, labelRow, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at bad
      obtain ⟨_, y, head, no⟩ := bad
      have start : y 0 = true := by simpa using head
      refine Set.mem_iUnion.mpr ⟨Fin.tail y, ?_⟩
      have whole : (Fin.cons true (Fin.tail y) : Fin (m + 1) → Bool) = y := by
        rw [← start]
        exact Fin.cons_self_tail y
      simp only [Set.mem_ofPred_eq, whole]
      simpa using no
    refine (eventMass_mono nonneg cover).trans ((eventMass_iUnion_le nonneg _).trans ?_)
    have each (b : Fin m → Bool) :
        eventMass (q r) {row | row (Fin.cons true b) = false} ≤ η / (1 - η) := by
      have cap := eventMass_answer_le (observed η1) (hq r) (Fin.cons true b) false
      rwa [factual_chance, labelKernel, chance_label (by simp) (by simpa using label),
        bernoulliVec_apply_false, sub_sub_cancel] at cap
    refine (Finset.sum_le_sum fun b _ => each b).trans_eq ?_
    simp
  · have all : (openRows r)ᶜ = ∅ :=
      Set.compl_empty_iff.mpr (Set.eq_univ_of_forall fun row le => (label le).elim)
    rw [all, eventMass_empty]
    have : 0 ≤ η / (1 - η) := div_nonneg η0 (by linarith)
    positivity

/-- All labels are available with at least this probability. -/
theorem le_prod_openRows : 1 - (2 ^ k - 1) * η / (1 - η) ≤
    ∏ i : Fin (k + 1),
      eventMass (q (Fin.castAdd (2 ^ k) i)) (openRows (Fin.castAdd (2 ^ k) i)) := by
  have law (i : Fin (k + 1)) := row_law (hq (Fin.castAdd (2 ^ k) i))
  have first : eventMass (q (Fin.castAdd (2 ^ k) 0)) (openRows (Fin.castAdd (2 ^ k) 0)) = 1 := by
    have all : openRows (Fin.castAdd (2 ^ k) (0 : Fin (k + 1))) = Set.univ := by
      refine Set.eq_univ_of_forall fun row _ y head => ?_
      have none : List.ofFn y = [] := List.ofFn_zero
      rw [none] at head
      simp at head
    rw [all, eventMass_univ, (law 0).sum_eq_one]
  rw [Fin.prod_univ_succ, first, one_mul]
  have losses : ∑ i : Fin k, 2 ^ i.val * (η / (1 - η)) = (2 ^ k - 1) * η / (1 - η) := by
    rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i => (2 : ℝ) ^ i) k,
      geom_sum_eq (by norm_num)]
    ring
  rw [← losses]
  refine one_sub_sum_le_prod _ (fun i => eventMass_nonneg (law _).nonneg _)
    (fun i => eventMass_le_one (law _) _) fun i => ?_
  have loss := openRows_compl_le η0 η1 hq (r := Fin.castAdd (2 ^ k) i.succ) (m := i) (by simp)
  rw [eventMass_compl_eq (law _)] at loss
  linarith

include p1 ηp

/-- **A lower bound for every sampler.** -/
theorem le_rowMean : (1 - (2 ^ k - 1) * η / (1 - η)) * (1 - ((1 - p) / (1 - η)) ^ 2 ^ k) ≤
    rowMean q (Pass (someTrial k) {firstStep k}) := by
  classical
  have law (r : Fin (labelSteps k)) := row_law (hq r)
  rw [rowMean_pass_eq (observed η1) (someTrial_zeroRun k) hq]
  let A := ∏ i : Fin (k + 1),
    eventMass (q (Fin.castAdd (2 ^ k) i)) (openRows (Fin.castAdd (2 ^ k) i))
  have ready : eventMass (tensor q) {z | ∀ r, z r ∈ openRows r} = A := by
    rw [eventMass_tensor_pi, Fin.prod_univ_add]
    simp only [openRows_trial, eventMass_univ, (law _).sum_eq_one, Finset.prod_const_one, mul_one]
    rfl
  have lost : eventMass (tensor q) {z | ∀ r, z r ∈ openRows r ∩ missedRows e r} =
      A * ∏ b, missChance e q b := by
    rw [eventMass_tensor_pi, Fin.prod_univ_add]
    simp only [openRows_trial, missedRows_label, Set.inter_univ, Set.univ_inter, prod_missedRows]
    rfl
  have cover : {z | ∀ r, z r ∈ openRows r} ⊆
      {z | Succeeds (zeroRun k) (someTrial k) {firstStep k} z 0 {Fin.elim0}} ∪
        {z | ∀ r, z r ∈ openRows r ∩ missedRows e r} := by
    intro z labels
    by_cases hit : ∃ b, z (trialStep e b) (trialHistory e b) = true
    · obtain ⟨b, hit⟩ := hit
      exact .inl (succeeds_of_hit labels hit)
    · refine .inr fun r => ⟨labels r, fun b eq => ?_⟩
      subst eq
      simpa using fun h => hit ⟨b, h⟩
  have total := (eventMass_mono (isProbVec_tensor law).nonneg cover).trans
    (eventMass_union_le (isProbVec_tensor law).nonneg _ _)
  rw [ready, lost] at total
  have labels : 1 - (2 ^ k - 1) * η / (1 - η) ≤ A := le_prod_openRows η0 η1 hq
  have A0 : 0 ≤ A := Finset.prod_nonneg fun i _ => eventMass_nonneg (law _).nonneg _
  have top : (1 - p) / (1 - η) ≤ 1 := (div_le_one₀ (by linarith)).mpr (by linarith)
  have bottom : 0 ≤ (1 - p) / (1 - η) := div_nonneg (by linarith) (by linarith)
  have misses : ∏ b, missChance e q b ≤ ((1 - p) / (1 - η)) ^ 2 ^ k := by
    refine (Finset.prod_le_prod₀ (fun b _ => eventMass_nonneg (law _).nonneg _)
      fun b _ => missChance_le η1 hq b).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have unit : ((1 - p) / (1 - η)) ^ 2 ^ k ≤ 1 := pow_le_one₀ bottom top
  nlinarith [mul_le_mul_of_nonneg_left misses A0,
    mul_le_mul_of_nonneg_right labels (sub_nonneg.mpr unit)]

end Masses

/-- **Without errors every sampler has at most this probability.** -/
theorem rowMean_le (p1 : p ≤ 1) {q : (r : Fin (labelSteps k)) → StepRow Bool r → ℝ}
    (hq : ∀ r, PosteriorRow (labelKernel e p 0) (zeroRun k) r (q r)) :
    rowMean q (Pass (someTrial k) {firstStep k}) ≤ 1 - (1 - p) ^ 2 ^ k := by
  classical
  have law (r : Fin (labelSteps k)) := row_law (hq r)
  have hs : Observed (labelKernel e p 0) (zeroRun k) := observed one_pos
  rw [rowMean_pass_eq hs (someTrial_zeroRun k) hq]
  have cover : eventMass (tensor q)
      {z | Succeeds (zeroRun k) (someTrial k) {firstStep k} z 0 {Fin.elim0}} ≤
      eventMass (tensor q) {z | ∀ r, z r ∈ missedRows e r}ᶜ := by
    rw [eventMass_def, eventMass_def]
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases pos : ∀ r, q r (z r) ≠ 0
    · split_ifs with win all
      · exact le_rfl
      · obtain ⟨b, hit⟩ := hit_of_succeeds (legal_assembled hs hq pos) win
        have miss := not_not.mp all (trialStep e b) b rfl
        rw [hit] at miss
        exact absurd miss (by simp)
      · exact (isProbVec_tensor law).nonneg z
      · exact le_rfl
    · obtain ⟨r, zero⟩ := not_forall.mp pos
      have none : tensor q z = 0 := Finset.prod_eq_zero (Finset.mem_univ r) (not_not.mp zero)
      simp [none]
  refine cover.trans ?_
  have misses : eventMass (tensor q) {z | ∀ r, z r ∈ missedRows e r} = ∏ b, missChance e q b := by
    rw [eventMass_tensor_pi, Fin.prod_univ_add]
    simp only [missedRows_label, eventMass_univ, (law _).sum_eq_one, Finset.prod_const_one,
      one_mul, prod_missedRows]
  rw [eventMass_compl_eq (isProbVec_tensor law), misses]
  have least : (1 - p) ^ 2 ^ k ≤ ∏ b, missChance e q b := by
    have each (b : Fin k → Bool) : 1 - p ≤ missChance e q b := by
      simpa using le_missChance one_pos hq b
    refine le_of_eq_of_le ?_ (Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.mpr p1) fun b _ => each b)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  linarith

end Gap

end WhichStep.Joint
