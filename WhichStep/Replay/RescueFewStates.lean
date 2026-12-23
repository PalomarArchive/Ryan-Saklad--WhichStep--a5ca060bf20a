module

public import WhichStep.Replay.OrderedChances
public import WhichStep.Replay.RescueFewStatesStatement
public import WhichStep.Replay.UnlikelyTokensStatement

/-! # Agents with few states: the exact range

An agent is given by states, and its samplers read only the step, the state and the noise. The
values of the rescue probability under these samplers are the entries of tables with one number for
every pair of states, which a backward recursion gives (`stateRange`).

*Why.* At one step such a sampler answers all states with one noise, so the step is a law on the
maps from states to tokens. Going back by one step replaces every entry of the table by an average
of entries of the later table.

* `StateAgent.chanceTable`: the table that belongs to one law of the answers for every step.
* `StateAgent.exists_answerLaws_of_sampler`, `StateAgent.exists_sampler_of_answerLaws`: samplers
  that read the state and laws of the answers give the same tables.
* `StateAgent.orderedChances_of_card_le_two`, `StateAgent.pairValues_of_card_le_two`: with at most
  two states the chances are ordered. So for every number of steps the range over all samplers is
  the one of the recursion over pairs of histories.

`RescueFewStatesGrid` computes the two ends up to a small error.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open scoped Finset
open Basic.Decision (expectation_mem_Icc_of_mem_Icc)
open Basic.Probability (IsProbVec IsRowStochastic pushMass pushMass_comp pushMass_integral
  pushMass_nonneg pushMass_sum)
open Basic.Sampling (MeasurableFibres sharedNoiseTable)
open Basic.Compatibility (pairMass tablePolytope tablePolytope_compact tablePolytope_nonempty)

universe u v w

namespace StateAgent

/-! ### States of histories -/

section States

variable {V : Type u} {X : Type v} (A : StateAgent V X)

/-- Appending one token applies the transition at the next step to the state reached so far. -/
theorem stateFrom_append (r : ℕ) (x : X) (h : List V) (b : V) :
    A.stateFrom r x (h ++ [b]) = A.next (r + h.length) (A.stateFrom r x h) b := by
  induction h generalizing r x with
  | nil => rfl
  | cons a h ih =>
    rw [List.cons_append, stateFrom, ih, stateFrom, List.length_cons, show r + 1 + h.length =
      r + (h.length + 1) by omega]

/-- The state after one more token. -/
theorem state_append (h : List V) (b : V) :
    A.state (h ++ [b]) = A.next h.length (A.state h) b := by
  rw [state, stateFrom_append, Nat.zero_add, state]

/-- The outcome is `0` or `1`. -/
theorem outcome_eq_zero_or_one (h : List V) : A.outcome h = 0 ∨ A.outcome h = 1 := by
  unfold outcome
  split
  · exact .inr rfl
  · exact .inl rfl

/-- The run fails and the replay succeeds exactly when the last state of the run is bad and the
last state of the replay is good. -/
theorem rescues_outcome (h h' : List V) : rescues A.outcome h h' =
    if A.good (A.state h) = false ∧ A.good (A.state h') = true then 1 else 0 := by
  unfold rescues outcome
  cases A.good (A.state h) <;> cases A.good (A.state h') <;> simp

variable {A}

/-- The kernel of an agent whose laws are probability vectors is row-stochastic. -/
theorem isRowStochastic_kernel [Fintype V] (hA : ∀ r x, IsProbVec (A.law r x)) :
    IsRowStochastic A.kernel := fun h => hA h.length (A.state h)

end States

/-! ### One law of the answers for every step -/

section Tables

variable {V : Type u} {X : Type v} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
  {A : StateAgent V X}

/-- The laws of the answers of a step form the polytope of tables with the given marginals. -/
theorem mem_answerLaws {r : ℕ} {π : (X → V) → ℝ} :
    π ∈ A.answerLaws r ↔ π ∈ tablePolytope (A.law r) :=
  ⟨fun h => ⟨h.1.nonneg, h.1.sum_eq_one, fun x => congrFun (h.2 x)⟩,
    fun h => ⟨⟨h.1, h.2.1⟩, fun x => funext (h.2.2 x)⟩⟩

/-- The answers of every step have some law. -/
theorem answerLaws_nonempty (hA : ∀ r x, IsProbVec (A.law r x)) (r : ℕ) :
    (A.answerLaws r).Nonempty := by
  obtain ⟨π, hπ⟩ := tablePolytope_nonempty (A.law r) (hA r)
  exact ⟨π, mem_answerLaws.mpr hπ⟩

/-- A step back is an average over the two tokens, which are read from one map. -/
theorem stepBack_eq_sum (r : ℕ) (π : (X → V) → ℝ) (w : X → X → ℝ) (x x' : X) :
    A.stepBack r π w x x' =
      ∑ b, ∑ b', pairMass π x x' b b' * w (A.next r x b) (A.next r x' b') := by
  have key := pushMass_integral (fun φ : X → V => (φ x, φ x')) π
    fun b => w (A.next r x b.1) (A.next r x' b.2)
  rw [Fintype.sum_prod_type] at key
  exact key.symm

/-- Averages stay between the bounds for the table. -/
theorem stepBack_mem_Icc {r : ℕ} {π : (X → V) → ℝ} (hπ : π ∈ A.answerLaws r) {w : X → X → ℝ}
    {lo hi : ℝ} (hw : ∀ x x', w x x' ∈ Icc lo hi) (x x' : X) :
    A.stepBack r π w x x' ∈ Icc lo hi :=
  expectation_mem_Icc_of_mem_Icc hπ.1 fun _ => hw _ _

/-- An error in a table does not grow when one goes back by a step. -/
theorem abs_stepBack_sub_le {r : ℕ} {π : (X → V) → ℝ} (hπ : π ∈ A.answerLaws r)
    {w w' : X → X → ℝ} {δ : ℝ} (close : ∀ x x', |w x x' - w' x x'| ≤ δ) (x x' : X) :
    |A.stepBack r π w x x' - A.stepBack r π w' x x'| ≤ δ := by
  have eq : A.stepBack r π w x x' - A.stepBack r π w' x x' =
      A.stepBack r π (fun y y' => w y y' - w' y y') x x' := by
    simp only [stepBack, mul_sub, Finset.sum_sub_distrib]
  rw [eq, abs_le]
  exact stepBack_mem_Icc hπ (fun y y' => abs_le.mp (close y y')) x x'

/-- The table of the chances for all pairs of states when the answers of every step `s` have the
law `π s`. It is computed backward from the end, where `n` counts the tokens that are left. -/
def chanceTable (A : StateAgent V X) (π : ℕ → (X → V) → ℝ) : ℕ → ℕ → X → X → ℝ
  | 0, _ => fun x x' => if A.good x = false ∧ A.good x' = true then 1 else 0
  | n + 1, r => A.stepBack r (π r) (A.chanceTable π n (r + 1))

omit [DecidableEq V] in
/-- The table depends only on the laws of the steps from `r` on. -/
theorem chanceTable_congr {π π' : ℕ → (X → V) → ℝ} {r : ℕ} (same : ∀ s, r ≤ s → π s = π' s)
    (n : ℕ) : A.chanceTable π n r = A.chanceTable π' n r := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [chanceTable, chanceTable, same r le_rfl, ih fun s hs => same s (by omega)]

/-- The entries are probabilities. -/
theorem chanceTable_mem_Icc {π : ℕ → (X → V) → ℝ} (hπ : ∀ s, π s ∈ A.answerLaws s) (n r : ℕ)
    (x x' : X) : A.chanceTable π n r x x' ∈ Icc 0 1 := by
  induction n generalizing r x x' with
  | zero =>
    unfold chanceTable
    split
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
  | succ n ih => exact stepBack_mem_Icc (hπ r) (ih (r + 1)) x x'

/-- The tables of the backward recursion are the tables of all choices of one law for every
step. -/
theorem mem_rescueTables_iff (hA : ∀ r x, IsProbVec (A.law r x)) {n r : ℕ} {w : X → X → ℝ} :
    w ∈ A.rescueTables n r ↔
      ∃ π : ℕ → (X → V) → ℝ, (∀ s, π s ∈ A.answerLaws s) ∧ A.chanceTable π n r = w := by
  induction n generalizing r w with
  | zero =>
    choose π hπ using answerLaws_nonempty hA
    exact ⟨fun hw => ⟨π, hπ, (mem_singleton_iff.mp hw).symm⟩, fun ⟨_, _, hw⟩ => hw.symm⟩
  | succ n ih =>
    constructor
    · rintro ⟨w', hw', π₀, hπ₀, rfl⟩
      obtain ⟨π, hπ, rfl⟩ := ih.mp hw'
      refine ⟨Function.update π r π₀, fun s => ?_, ?_⟩
      · by_cases hs : s = r
        · subst hs
          rwa [Function.update_self]
        · rw [Function.update_of_ne hs]
          exact hπ s
      · rw [chanceTable, Function.update_self, chanceTable_congr fun s hs =>
          Function.update_of_ne (show s ≠ r by omega) _ _]
    · rintro ⟨π, hπ, rfl⟩
      exact ⟨_, ih.mpr ⟨π, hπ, rfl⟩, π r, hπ r, rfl⟩

/-! ### Samplers that read the state -/

/-- If the answers of a sampler after any two histories of one length have the joint law that the
laws `π` give to the two states, then the rescue probability is the entry of the table of `π`. -/
theorem pairMean_eq_chanceTable {U : Type w} [MeasurableSpace U] {μ : Measure U}
    [IsProbabilityMeasure μ] {f : List V → U → V} (fibres : ∀ g, MeasurableFibres (f g))
    {π : ℕ → (X → V) → ℝ} {T : ℕ}
    (pair : ∀ g g', g.length = g'.length → g.length < T →
      sharedNoiseTable μ (f g) (f g') = pairMass (π g.length) (A.state g) (A.state g'))
    (n : ℕ) {h h' : List V} (len : h.length = h'.length) (hT : h.length + n ≤ T) :
    pairMean μ f (rescues A.outcome) n h h' =
      A.chanceTable π n h.length (A.state h) (A.state h') := by
  induction n generalizing h h' with
  | zero => rw [pairMean_zero, rescues_outcome, chanceTable]
  | succ n ih =>
    rw [pairMean_succ_eq_sum fibres, pair h h' len (by omega), chanceTable, stepBack_eq_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [ih (by simp [len]) (by simp; omega), state_append, state_append, ← len,
      List.length_append, List.length_singleton]

/-- **A sampler that reads the state gives laws of the answers.** At every step its answers to all
states that occur have a joint law, and this law extends to the other states. -/
theorem exists_answerLaws_of_sampler (hA : ∀ r x, IsProbVec (A.law r x)) {U : Type w}
    [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ] {f : List V → U → V} {T : ℕ}
    (hf : IsSampler A.kernel T μ f) (reads : A.ReadsState f) :
    ∃ π : ℕ → (X → V) → ℝ, (∀ s, π s ∈ A.answerLaws s) ∧
      ∀ g g', g.length = g'.length → g.length < T →
        sharedNoiseTable μ (f g) (f g') = pairMass (π g.length) (A.state g) (A.state g') := by
  classical
  have each (s : ℕ) : ∃ π ∈ A.answerLaws s, s < T → ∀ g g', g.length = s → g'.length = s →
      sharedNoiseTable μ (f g) (f g') = pairMass π (A.state g) (A.state g') := by
    by_cases hs : s < T
    · let R := {x : X // ∃ g : List V, g.length = s ∧ A.state g = x}
      choose rep len reach using fun x : R => x.2
      obtain ⟨m, hm, pair⟩ := exists_table_of_answers μ (d := fun x : R => f (rep x))
        (fun x => hf.fibres _) (p := fun x : R => A.law s x.1) fun x => by
          have law := hf.law (rep x) (by rw [len]; exact hs)
          rwa [kernel, len, reach] at law
      obtain ⟨M, hM, read⟩ := exists_table_extension (p := A.law s) (hA s)
        (e := fun x : R => x.1) Subtype.val_injective hm
      refine ⟨M, mem_answerLaws.mpr hM, fun _ g g' hg hg' => ?_⟩
      let x : R := ⟨A.state g, g, hg, rfl⟩
      let x' : R := ⟨A.state g', g', hg', rfl⟩
      rw [reads g (rep x) (by rw [len, hg]) (reach x).symm,
        reads g' (rep x') (by rw [len, hg']) (reach x').symm, ← pair x x', ← read]
      funext b b'
      simp only [pairMass, pushMass_comp]
      rfl
    · obtain ⟨π, hπ⟩ := answerLaws_nonempty hA s
      exact ⟨π, hπ, fun h => absurd h hs⟩
  choose π hπ pair using each
  exact ⟨π, hπ, fun g g' len hT => pair _ hT g g' rfl len.symm⟩

/-- **Laws of the answers give a sampler that reads the state.** -/
theorem exists_sampler_of_answerLaws (hA : ∀ r x, IsProbVec (A.law r x))
    {π : ℕ → (X → V) → ℝ} (hπ : ∀ s, π s ∈ A.answerLaws s) (T : ℕ) :
    ∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
      IsProbabilityMeasure μ ∧ IsSampler A.kernel T μ f ∧ A.ReadsState f ∧
        ∀ g g', g.length = g'.length → g.length < T →
          sharedNoiseTable μ (f g) (f g') = pairMass (π g.length) (A.state g) (A.state g') := by
  classical
  -- a map from states to tokens answers every history through its state
  let fill (r : ℕ) (φ : X → V) (g : List.Vector V r) : V := φ (A.state g.1)
  have hm (r : Fin T) : pushMass (fill r) (π r) ∈
      tablePolytope fun g : List.Vector V r => A.kernel g.1 := by
    refine ⟨pushMass_nonneg _ (hπ r).1.nonneg, (pushMass_sum _ _).trans (hπ r).1.sum_eq_one,
      fun g b => ?_⟩
    rw [pushMass_comp]
    change _ = A.law g.1.length (A.state g.1) b
    rw [g.2]
    exact congrFun ((hπ r).2 (A.state g.1)) b
  obtain ⟨U, _, μ, f, prob, sampler, law⟩ := exists_sampler_of_tables (isRowStochastic_kernel hA)
    T (fun r => pushMass (fill r) (π r)) hm
  -- let every history be answered like one fixed history with the same state
  let rep (r : ℕ) (x : X) : List V :=
    if H : ∃ g : List V, g.length = r ∧ A.state g = x then H.choose else []
  have spec (g : List V) : (rep g.length (A.state g)).length = g.length ∧
      A.state (rep g.length (A.state g)) = A.state g := by
    have H : ∃ k : List V, k.length = g.length ∧ A.state k = A.state g := ⟨g, rfl, rfl⟩
    simp only [rep, dite_eq_left H]
    exact H.choose_spec
  refine ⟨U, _, μ, fun g => f (rep g.length (A.state g)), prob,
    ⟨fun g => sampler.fibres _, fun g hg => ?_⟩, fun g g' len same => by simp only [len, same],
    fun g g' len hT => ?_⟩
  · have key := sampler.law (rep g.length (A.state g)) (by rw [(spec g).1]; exact hg)
    rwa [kernel, (spec g).1, (spec g).2] at key
  · funext b b'
    let r : Fin T := ⟨g.length, hT⟩
    let k : List.Vector V r := ⟨rep g.length (A.state g), (spec g).1⟩
    let k' : List.Vector V r := ⟨rep g'.length (A.state g'), (spec g').1.trans len.symm⟩
    have both := law r fun w => (w k, w k') = (b, b')
    have push : pairMass (π g.length) (A.state g) (A.state g') b b' =
        pushMass (fun w : List.Vector V r → V => (w k, w k')) (pushMass (fill r) (π r))
          (b, b') := by
      rw [pushMass_comp]
      simp only [pairMass, r]
      congr 1
      funext φ
      simp only [Function.comp_apply, fill, k, k', (spec g).2, (spec g').2]
    rw [push, sharedNoiseTable]
    refine Eq.trans ?_ both
    simp only [Prod.mk.injEq, k, k']

/-- **The values are the entries of the tables of all choices of laws.** -/
theorem stateValues_eq_image (hA : ∀ r x, IsProbVec (A.law r x)) (m : ℕ) {h h' : List V}
    (len : h.length = h'.length) : A.stateValues m h h' =
      (fun π => A.chanceTable π m h.length (A.state h) (A.state h')) ''
        {π | ∀ s, π s ∈ A.answerLaws s} := by
  ext r
  constructor
  · rintro ⟨U, _, μ, f, _, sampler, reads, rfl⟩
    obtain ⟨π, hπ, pair⟩ := exists_answerLaws_of_sampler hA sampler reads
    exact ⟨π, hπ, (pairMean_eq_chanceTable sampler.fibres pair m len le_rfl).symm⟩
  · rintro ⟨π, hπ, rfl⟩
    obtain ⟨U, space, μ, f, prob, sampler, reads, pair⟩ :=
      exists_sampler_of_answerLaws hA hπ (h.length + m)
    exact ⟨U, space, μ, f, prob, sampler, reads,
      pairMean_eq_chanceTable sampler.fibres pair m len le_rfl⟩

omit [DecidableEq V] in
/-- An entry of the table depends continuously on the laws of the answers. -/
theorem continuous_chanceTable (A : StateAgent V X) (n r : ℕ) (x x' : X) :
    Continuous fun π : ℕ → (X → V) → ℝ => A.chanceTable π n r x x' := by
  induction n generalizing r x x' with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [chanceTable, stepBack]
    exact continuous_finsetSum _ fun φ _ => (continuous_apply_apply r φ).mul (ih _ _ _)

end Tables

/-! ### At most two states -/

section TwoStates

variable {V : Type u} {X : Type v} [Fintype V] {A : StateAgent V X}

/-- The chance of success in the state `x` at step `r`, with `n` tokens left. -/
def success (A : StateAgent V X) : ℕ → ℕ → X → ℝ
  | 0, _, x => if A.good x then 1 else 0
  | n + 1, r, x => ∑ b, A.law r x b * A.success n (r + 1) (A.next r x b)

/-- The chance of success after a history depends only on its length and its state. -/
theorem value_kernel (A : StateAgent V X) (n : ℕ) (h : List V) :
    value A.kernel A.outcome n h = A.success n h.length (A.state h) := by
  induction n generalizing h with
  | zero =>
    rw [value_at_end]
    rfl
  | succ n ih =>
    rw [value_one_step, success]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ih, state_append, List.length_append, List.length_singleton]
    rfl

/-- **With at most two states the chances are ordered.** After one more token there are only two
chances of success, so a better chance now means that the better of the two is more likely. -/
theorem orderedChances_of_card_le_two [Fintype X] (hA : ∀ r x, IsProbVec (A.law r x))
    (two : Fintype.card X ≤ 2) (N : ℕ) (W : Set (List V)) (q : ℕ) :
    OrderedChances A.kernel A.outcome N W q := by
  classical
  obtain ⟨y, other⟩ : ∃ y, ∀ x, x = A.start ∨ x = y := by
    by_cases one : ∀ x, x = A.start
    · exact ⟨A.start, fun x => .inl (one x)⟩
    · push Not at one
      obtain ⟨y, hy⟩ := one
      refine ⟨y, fun x => ?_⟩
      by_contra! h
      have three : #({A.start, y, x} : Finset X) = 3 :=
        Finset.card_eq_three.mpr ⟨_, _, _, hy.symm, h.1.symm, h.2.symm, rfl⟩
      have := Finset.card_le_univ ({A.start, y, x} : Finset X)
      omega
  refine orderedChances_of_two_values (isRowStochastic_kernel hA)
    (fun r => A.success (N - r - 1) (r + 1) A.start)
    (fun r => A.success (N - r - 1) (r + 1) y) fun w _ _ _ b _ => ?_
  rw [value_kernel, List.length_append, List.length_singleton]
  rcases other (A.state (w ++ [b])) with e | e <;> rw [e]
  · exact .inl rfl
  · exact .inr rfl

/-- **With at most two states the recursion over pairs of histories is exact.** For every number of
steps the values of the rescue probability under all samplers are the numbers between the two ends
of this recursion. The samplers may read the whole history. -/
theorem pairValues_of_card_le_two [DecidableEq V] [Fintype X] (hA : ∀ r x, IsProbVec (A.law r x))
    (two : Fintype.card X ≤ 2) (m : ℕ) {h h' : List V} (len : h.length = h'.length) (ne : h ≠ h') :
    pairValues A.kernel (rescues A.outcome) m h h' =
      Icc (pairLow (fun g => {A.kernel g}) (fun g => {A.kernel g}) (rescues A.outcome) m h h')
        (pairHigh (fun g => {A.kernel g}) (fun g => {A.kernel g}) (rescues A.outcome) m h h') := by
  have hK := isRowStochastic_kernel hA
  refine Subset.antisymm ?_ fun r hr => ?_
  · rintro _ ⟨U, _, μ, f, _, sampler, rfl⟩
    exact pairMean_mem_Icc hK _ len sampler
  · exact rescueRangeOfOrderedChances hK A.outcome_eq_zero_or_one len ne
      (orderedChances_of_card_le_two hA two _ _ _) (orderedChances_of_card_le_two hA two _ _ _) r hr

end TwoStates

end StateAgent

open StateAgent

/-- **Few states: the exact range.** The values of the rescue probability under the samplers that
read only the step, the state and the noise are the entries of the tables of the backward
recursion. They form a closed interval in `[0, 1]`. -/
theorem stateRange : StateRange.{u, v} := by
  intro V X _ _ _ _ A hA m h h' len
  have image := stateValues_eq_image hA m len
  refine ⟨?_, ?_⟩
  · rw [image]
    ext r
    constructor
    · rintro ⟨π, hπ, rfl⟩
      exact ⟨_, (mem_rescueTables_iff hA).mpr ⟨π, hπ, rfl⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨π, hπ, rfl⟩ := (mem_rescueTables_iff hA).mp hw
      exact ⟨π, hπ, rfl⟩
  · have hV : Nonempty V := (hA 0 A.start).nonempty
    have laws : {π : ℕ → (X → V) → ℝ | ∀ s, π s ∈ A.answerLaws s} =
        univ.pi fun s => tablePolytope (A.law s) := by
      ext π
      simp [mem_answerLaws]
    have cont := A.continuous_chanceTable m h.length (A.state h) (A.state h')
    have compact : IsCompact (A.stateValues m h h') := by
      rw [image, laws]
      exact (isCompact_univ_pi fun s => tablePolytope_compact (fun _ => Classical.arbitrary V) _
        fun x => (hA s x).sum_eq_one).image cont
    have connected : IsConnected (A.stateValues m h h') := by
      rw [image, laws]
      exact ((convex_pi fun s _ => convex_tablePolytope _).isConnected
        (univ_pi_nonempty_iff.mpr fun s => tablePolytope_nonempty _ (hA s))).image _
          cont.continuousOn
    obtain ⟨low, high, le, eq⟩ : ∃ low high, low ≤ high ∧ A.stateValues m h h' = Icc low high :=
      have eq := eq_Icc_of_connected_compact connected compact
      ⟨_, _, nonempty_Icc.mp (eq ▸ connected.nonempty), eq⟩
    have inside : A.stateValues m h h' ⊆ Icc 0 1 := by
      rw [image]
      rintro _ ⟨π, hπ, rfl⟩
      exact chanceTable_mem_Icc hπ _ _ _ _
    rw [eq] at inside ⊢
    exact ⟨low, high, (inside (left_mem_Icc.mpr le)).1, le, (inside (right_mem_Icc.mpr le)).2, rfl⟩

end WhichStep.Replay
