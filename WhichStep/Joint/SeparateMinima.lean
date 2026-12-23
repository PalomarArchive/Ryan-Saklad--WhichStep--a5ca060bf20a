module

public import WhichStep.Joint.SeparateMinimaEntries

/-! # Minimizing every entry on its own can give too little

The upper bounds for the example with two marks, and the proof of `SeparateMinima`.

In the rows `coupled k` every step has its own fair seed, and all answers of the step come from this
seed. If the seed of a trial is `false`, then the trial gives `0`. If the seed of the third step is
`false`, then all marks are `0` or `k`, so the trials that count are at the same step. Therefore
these rows are best for the set `starts k` (`value_starts`).
-/

@[expose] public section

namespace WhichStep.Joint

namespace TwoMarks

/-- For the second set the history `2, 0` reads the seed in the other order. -/
def crossed (k : Fin 4) (h : List (Fin 4)) : Bool := decide (k = 2 ∧ h = [2, 0])

/-- The row for the seed `b`. It has the first answers for `false` and the second ones for `true`,
apart from the history that reads the seed in the other order. -/
def pick (k : Fin 4) {r : ℕ} (b : Bool) : StepRow (Fin 4) r := fun x =>
  if b = crossed k (List.ofFn x) then low (List.ofFn x) else high (List.ofFn x)

/-- All answers of one step come from one fair seed. -/
noncomputable def coupled (k : Fin 4) (r : Fin 5) : StepRow (Fin 4) r → ℝ :=
  seededRow (pick k) fun _ => 1 / 2

/-- These rows are possible after the recorded run. -/
theorem coupled_possible (k : Fin 4) (r : Fin 5) : PosteriorRow agent zeros r (coupled k r) := by
  refine posteriorRow_seeded ⟨fun _ => by norm_num, by norm_num⟩ (fun b => ?_) fun x a => ?_
  · have both := recorded_answers r
    rw [← ofFn_past] at both
    simp only [pick, both, ite_self]
    rfl
  · rw [agent_certain, one_mul, Finset.sum_filter, Fintype.sum_bool]
    simp only [pick, agent]
    rcases Bool.eq_false_or_eq_true (crossed k (List.ofFn x)) with order | order <;>
      simp [order, add_comm]

/-- The probabilities of a success for these rows. -/
noncomputable abbrev value (k : Fin 4) (n : ℕ) : StartVector (Fin 4) n :=
  successVector zeros wins first (coupled k) n

/-- One step back is the mean for the two seeds. -/
theorem value_step (k : Fin 4) (r : Fin 5) (B : Finset (Fin r → Fin 4)) :
    value k r B = (value k (r + 1) (nextStarts zeros first r (pick k true) B) +
      value k (r + 1) (nextStarts zeros first r (pick k false) B)) / 2 := by
  rw [value, successVector_step r (coupled_possible k r).law, stepBack_eq_rowExpect, coupled,
    rowExpect_seeded, Fintype.sum_bool]
  ring

/-- For the seed `false` a trial gives `0`. -/
theorem pick_late (k : Fin 4) {n : ℕ} (long : 3 ≤ n) (x : Fin n → Fin 4) : pick k false x = 0 := by
  have other (h : List (Fin 4)) (short : h.length < 3) : List.ofFn x ≠ h := fun e => by
    have := congrArg List.length e
    simp at this
    omega
  simp [pick, crossed, low, other [2, 0] (by simp), other [3] (by simp)]

/-- From the fourth step on, the seed `false` adds only the token `0`. -/
theorem next_late {k : Fin 4} {r : Fin 5} (long : 3 ≤ r.val) {B : Finset (Fin r → Fin 4)}
    {y : Fin (r + 1) → Fin 4} (mem : y ∈ nextStarts zeros first r (pick k false) B) :
    ∃ x ∈ B, y = Fin.snoc (α := fun _ => Fin 4) x 0 := by
  obtain ⟨x, hx, a, how, rfl⟩ := mem_nextStarts.mp mem
  refine ⟨x, hx, ?_⟩
  rcases how with edit | rfl | rfl
  · rw [Finset.mem_singleton.mp edit] at long
    exact absurd long (by decide)
  · rfl
  · rw [pick_late k long]

/-- At the end every value is at most one. -/
theorem value_last_le (k : Fin 4) (B : Finset (Fin 5 → Fin 4)) : value k 5 B ≤ 1 := by
  have last : value k 5 = gradeVector wins 5 :=
    successVector_last fun r => (coupled_possible k r).law
  rw [last, gradeVector]
  split_ifs <;> norm_num

/-- At the end a set without a winning history has the value zero. -/
theorem value_last_zero (k : Fin 4) {B : Finset (Fin 5 → Fin 4)}
    (lost : ∀ y ∈ B, wins (List.ofFn y) = false) : value k 5 B ≤ 0 := by
  have last : value k 5 = gradeVector wins 5 :=
    successVector_last fun r => (coupled_possible k r).law
  rw [last, gradeVector,
    ite_eq_right fun ⟨y, hy, win⟩ => Bool.false_ne_true ((lost y hy).symm.trans win)]

/-- The fifth step gives at most `1 / 2` if the first trial has not won. -/
theorem value_fourth (k : Fin 4) {B : Finset (Fin 4 → Fin 4)}
    (yet : ∀ x a, Fin.snoc (α := fun _ => Fin 4) x a ∈ B →
      firstCounts (mark (List.ofFn x)) = true → a ≠ 1) : value k 4 B ≤ 1 / 2 := by
  have lost : value k 5 (nextStarts zeros first 4 (pick k false) B) ≤ 0 := by
    refine value_last_zero k fun y' mem => ?_
    obtain ⟨y, hy, rfl⟩ := next_late (r := 4) (by decide) mem
    obtain ⟨x, a, rfl⟩ : ∃ x a, Fin.snoc (α := fun _ => Fin 4) x a = y :=
      ⟨_, _, Fin.snoc_init_self y⟩
    rw [Bool.eq_false_iff, Ne, wins_snoc]
    rintro (⟨counts, one⟩ | ⟨-, one⟩)
    · exact yet x a hy counts one
    · exact absurd one (by decide)
  have step : value k 4 B = (value k 5 (nextStarts zeros first 4 (pick k true) B) +
    value k 5 (nextStarts zeros first 4 (pick k false) B)) / 2 := value_step k 4 B
  linarith [value_last_le k (nextStarts zeros first 4 (pick k true) B)]

/-- The fifth step gives nothing if the first trial has not won and the second does not count. -/
theorem value_fourth_zero (k : Fin 4) {B : Finset (Fin 4 → Fin 4)}
    (none : ∀ x a, Fin.snoc (α := fun _ => Fin 4) x a ∈ B →
      secondCounts (mark (List.ofFn x)) = false ∧ a ≠ 1) : value k 4 B ≤ 0 := by
  have lost (b : Bool) : value k 5 (nextStarts zeros first 4 (pick k b) B) ≤ 0 := by
    refine value_last_zero k fun y' mem => ?_
    obtain ⟨y, hy, c, -, rfl⟩ := mem_nextStarts.mp mem
    obtain ⟨x, a, rfl⟩ : ∃ x a, Fin.snoc (α := fun _ => Fin 4) x a = y :=
      ⟨_, _, Fin.snoc_init_self y⟩
    rw [Bool.eq_false_iff, Ne, wins_snoc]
    rintro (⟨-, one⟩ | ⟨counts, -⟩)
    · exact (none x a hy).2 one
    · exact Bool.false_ne_true ((none x a hy).1.symm.trans counts)
  have step : value k 4 B = (value k 5 (nextStarts zeros first 4 (pick k true) B) +
    value k 5 (nextStarts zeros first 4 (pick k false) B)) / 2 := value_step k 4 B
  linarith [lost true, lost false]

/-- Before the fifth step every value is at most one. -/
theorem value_fourth_le (k : Fin 4) (B : Finset (Fin 4 → Fin 4)) : value k 4 B ≤ 1 := by
  have step : value k 4 B = (value k 5 (nextStarts zeros first 4 (pick k true) B) +
    value k 5 (nextStarts zeros first 4 (pick k false) B)) / 2 := value_step k 4 B
  linarith [value_last_le k (nextStarts zeros first 4 (pick k true) B),
    value_last_le k (nextStarts zeros first 4 (pick k false) B)]

/-- For the seed `false` the first trial does not win. -/
theorem not_yet {k : Fin 4} {B : Finset (Fin 3 → Fin 4)} {x : Fin 3 → Fin 4} {a : Fin 4}
    (mem : Fin.snoc (α := fun _ => Fin 4) x a ∈ nextStarts zeros first 3 (pick k false) B) :
    x ∈ B ∧ a ≠ 1 := by
  obtain ⟨y, hy, same⟩ := next_late (r := 3) (by decide) mem
  obtain ⟨rfl, rfl⟩ := Fin.snoc_injective2 same
  exact ⟨hy, by decide⟩

/-- Two trials together win with probability at most `3 / 4`. -/
theorem value_third (k : Fin 4) (B : Finset (Fin 3 → Fin 4)) : value k 3 B ≤ 3 / 4 := by
  have step : value k 3 B = (value k 4 (nextStarts zeros first 3 (pick k true) B) +
    value k 4 (nextStarts zeros first 3 (pick k false) B)) / 2 := value_step k 3 B
  linarith [value_fourth_le k (nextStarts zeros first 3 (pick k true) B),
    value_fourth k fun x a (mem : _ ∈ nextStarts zeros first 3 (pick k false) B) _ =>
      (not_yet mem).2]

/-- If all trials that count are at the same step, then they win with probability at most
`1 / 2`. -/
theorem value_third_one (k : Fin 4) {B : Finset (Fin 3 → Fin 4)}
    (one : (∀ x ∈ B, firstCounts (mark (List.ofFn x)) = false) ∨
      ∀ x ∈ B, secondCounts (mark (List.ofFn x)) = false) : value k 3 B ≤ 1 / 2 := by
  have step : value k 3 B = (value k 4 (nextStarts zeros first 3 (pick k true) B) +
    value k 4 (nextStarts zeros first 3 (pick k false) B)) / 2 := value_step k 3 B
  rcases one with none | none
  · have half (b : Bool) : value k 4 (nextStarts zeros first 3 (pick k b) B) ≤ 1 / 2 := by
      refine value_fourth k fun x a mem counts => ?_
      obtain ⟨y, hy, c, -, same⟩ := mem_nextStarts.mp mem
      obtain ⟨rfl, rfl⟩ := Fin.snoc_injective2 same
      exact (Bool.false_ne_true ((none y hy).symm.trans counts)).elim
    linarith [half true, half false]
  · have nothing : value k 4 (nextStarts zeros first 3 (pick k false) B) ≤ 0 :=
      value_fourth_zero k fun x a mem => ⟨none x (not_yet mem).1, (not_yet mem).2⟩
    linarith [value_fourth_le k (nextStarts zeros first 3 (pick k true) B)]

/-- For the seed `false` all marks after the third step are `0` or `k`. -/
theorem same_marks {k : Fin 4} (hk : k = 1 ∨ k = 2) {x : Fin 3 → Fin 4}
    (mem : x ∈ nextStarts zeros first 2 (pick k false) (starts k)) :
    mark (List.ofFn x) = 0 ∨ mark (List.ofFn x) = k := by
  obtain ⟨y, hy, a, how, rfl⟩ := mem_nextStarts.mp mem
  obtain ⟨w, -, d, how', rfl⟩ := mem_nextStarts.mp hy
  obtain ⟨c, rfl⟩ : ∃ c : Fin 4, w = (![c] : Fin 1 → Fin 4) :=
    ⟨w (0 : Fin 1), funext fun (i : Fin 1) => by fin_cases i; rfl⟩
  have table : ∀ k c d a : Fin 4, k = 1 ∨ k = 2 → (d = 0 ∨ d = if [c] = [3] then k else 0) →
      (a = 0 ∨ a = if false = crossed k [c, d] then low [c, d] else high [c, d]) →
      mark [c, d, a] = 0 ∨ mark [c, d, a] = k := by decide
  exact table k c d a hk (how'.resolve_left (by decide)) (how.resolve_left (by decide))

/-- For the set `starts k` the rows with the parameter `k` give `5 / 8`. -/
theorem value_starts {k : Fin 4} (hk : k = 1 ∨ k = 2) : value k 2 (starts k) ≤ 5 / 8 := by
  have step : value k 2 (starts k) =
      (value k 3 (nextStarts zeros first 2 (pick k true) (starts k)) +
        value k 3 (nextStarts zeros first 2 (pick k false) (starts k))) / 2 :=
    value_step k 2 (starts k)
  have one : value k 3 (nextStarts zeros first 2 (pick k false) (starts k)) ≤ 1 / 2 := by
    refine value_third_one k ?_
    rcases hk with rfl | rfl
    · refine .inr fun x mem => ?_
      rcases same_marks (.inl rfl) mem with e | e <;> rw [e] <;> rfl
    · refine .inl fun x mem => ?_
      rcases same_marks (.inr rfl) mem with e | e <;> rw [e] <;> rfl
  linarith [value_third k (nextStarts zeros first 2 (pick k true) (starts k))]

/-- For any set these rows give at most `3 / 4`. -/
theorem value_second (k : Fin 4) (B : Finset (Fin 2 → Fin 4)) : value k 2 B ≤ 3 / 4 := by
  have step : value k 2 B = (value k 3 (nextStarts zeros first 2 (pick k true) B) +
    value k 3 (nextStarts zeros first 2 (pick k false) B)) / 2 := value_step k 2 B
  linarith [value_third k (nextStarts zeros first 2 (pick k true) B),
    value_third k (nextStarts zeros first 2 (pick k false) B)]

/-- The entry at each of the two sets is `5 / 8`. -/
theorem entry_starts {k : Fin 4} (hk : k = 1 ∨ k = 2) : entry 2 (starts k) = 5 / 8 :=
  le_antisymm ((separateVector_le (coupled_possible k) (by norm_num) _).trans (value_starts hk))
    (starts_ge hk)

/-- The entry at the empty history is `5 / 8`. -/
theorem entry_root : entry 0 {Fin.elim0} = 5 / 8 := by
  have mean : (entry 2 (starts 1) + entry 2 (starts 2)) / 2 = 5 / 8 := by
    rw [entry_starts (.inl rfl), entry_starts (.inr rfl)]
    norm_num
  apply le_antisymm
  · have one : entry 0 {Fin.elim0} ≤ entry 1 Finset.univ :=
      (separateVector_le_step 0 (coupled_possible 1 0) _).trans_eq
        (root_back (coupled_possible 1 0) (entry 1))
    have two : entry 1 Finset.univ ≤ (entry 2 (starts 1) + entry 2 (starts 2)) / 2 :=
      (separateVector_le_step 1 (coupled_possible 1 1) _).trans_eq
        (second_back (coupled_possible 1 1) (entry 2))
    exact (one.trans two).trans_eq mean
  · have two : 5 / 8 ≤ entry 1 Finset.univ :=
      le_separateVector agent_stochastic agent_observed 1 fun q hq =>
        (mean.symm.trans (second_back hq (entry 2)).symm).le
    exact le_separateVector agent_stochastic agent_observed 0 fun q hq =>
      two.trans (root_back hq (entry 1)).ge

/-- The smallest probability that the first step passes is `11 / 16`. -/
theorem least_pass : IsLeast (attainable agent zeros (Pass wins first)) (11 / 16) := by
  have least (q : (r : Fin 5) → StepRow (Fin 4) r → ℝ)
      (hq : ∀ r, PosteriorRow agent zeros r (q r)) : 11 / 16 ≤ rowMean q (Pass wins first) := by
    rw [root_value hq]
    linarith [both_ge hq]
  rw [attainable_eq_image agent_stochastic agent_observed]
  refine ⟨⟨coupled 1, coupled_possible 1, le_antisymm ?_ (least _ (coupled_possible 1))⟩, ?_⟩
  · change rowMean (coupled 1) (Pass wins first) ≤ 11 / 16
    rw [root_value (coupled_possible 1)]
    linarith [value_starts (k := 1) (.inl rfl), value_second 1 (starts 2)]
  · rintro _ ⟨q, hq, rfl⟩
    exact least q hq

end TwoMarks

open TwoMarks in
/-- Minimizing every entry on its own gives a lower bound, which is too small in the example. -/
theorem separateMinima : SeparateMinima := by
  have some_value {q : (r : Fin 5) → StepRow (Fin 4) r → ℝ} (k : Fin 4) :
      rowMean q (FromSome zeros wins first (starts k)) =
        successVector zeros wins first q 2 (starts k) :=
    rowMean_fromSome q (by norm_num) (starts k)
  refine ⟨?_, ⟨agent_stochastic, agent_observed, by decide⟩, fun k hk => ?_, ?_, entry_root,
    least_pass⟩
  · intro V _ _ T K hK s hs g fail D p mem
    rw [attainable_eq_image hK hs] at mem
    obtain ⟨q, hq, rfl⟩ := mem
    change _ ≤ rowMean q (Pass g D)
    rw [rowMean_pass hs hq fail]
    exact separateVector_le hq (Nat.zero_le T) _
  · rw [attainable_eq_image agent_stochastic agent_observed]
    constructor
    · exact ⟨coupled k, coupled_possible k, (some_value k).trans (le_antisymm (value_starts hk)
        ((starts_ge hk).trans (separateVector_le (coupled_possible k) (by norm_num) _)))⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ((starts_ge hk).trans (separateVector_le hq (by norm_num) _)).trans_eq
        (some_value k).symm
  · intro Ω _ μ _ f sampler
    obtain ⟨q, hq, same⟩ := (rowLaws agent_stochastic agent_observed).1 sampler
    rw [same, same, some_value, some_value]
    exact both_ge hq

end WhichStep.Joint
