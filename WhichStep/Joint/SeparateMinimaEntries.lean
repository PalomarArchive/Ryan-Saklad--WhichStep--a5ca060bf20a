module

public import WhichStep.Joint.SeparateVector

/-! # Lower bounds for the example with two marks

The entries of `separateVector` for the example of `SeparateMinimaStatement`, from the last step
back to the first.

* `starts_ge`: the entry at each of the two sets `starts 1` and `starts 2` is at least `5 / 8`.
* `both_ge`: for every choice of possible laws the two probabilities of a success add up to at
  least `11 / 8`.
* `root_value`: the probability that the first step passes is the mean of the two.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability

namespace TwoMarks

/-! ### The agent -/

/-- A mean over the answers to one history. -/
theorem agent_mean (h : List (Fin 4)) (m : Fin 4 → ℝ) :
    ∑ a, agent h a * m a = (m (low h) + m (high h)) / 2 := by
  simp only [agent, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

/-- The answers to each history have total probability one. -/
theorem agent_stochastic : IsRowStochastic agent := fun h =>
  ⟨fun a => by unfold agent; positivity, by simpa using agent_mean h fun _ => 1⟩

/-- After a recorded history both answers are `0`. -/
theorem recorded_answers (r : Fin 5) :
    low (before [] zeros r) = 0 ∧ high (before [] zeros r) = 0 := by
  fin_cases r <;> exact ⟨rfl, rfl⟩

/-- Every recorded token was certain. -/
theorem agent_certain (r : Fin 5) : agent (before [] zeros r) (zeros r) = 1 := by
  norm_num [agent, recorded_answers r, zeros]

/-- The recorded run has positive probability. -/
theorem agent_observed : Observed agent zeros := fun r => by
  rw [agent_certain]
  exact one_pos

/-- A row that has positive probability has only the two answers. -/
theorem two_answers {r : Fin 5} {q : StepRow (Fin 4) r → ℝ} (hq : PosteriorRow agent zeros r q)
    {z : StepRow (Fin 4) r} (pos : q z ≠ 0) (x : Fin r → Fin 4) :
    z x = low (List.ofFn x) ∨ z x = high (List.ofFn x) := by
  have := (allowed_row agent_observed hq pos x).1
  by_contra other
  obtain ⟨no, no'⟩ := not_or.mp other
  simp [agent, Ne.symm no, Ne.symm no'] at this

/-! ### Longer histories -/

/-- The list of a history with one more token. -/
theorem ofFn_snoc {n : ℕ} (x : Fin n → Fin 4) (a : Fin 4) :
    List.ofFn (Fin.snoc (α := fun _ => Fin 4) x a) = List.ofFn x ++ [a] := by
  rw [List.ofFn_succ']
  simp

/-- The list of a history of length three. -/
theorem ofFn_three (x : Fin 3 → Fin 4) : List.ofFn x = [x 0, x 1, x 2] := by
  simp [List.ofFn_succ]

/-- The recorded token is always possible. -/
theorem hold_mem {r : Fin 5} {z : StepRow (Fin 4) r} {B : Finset (Fin r → Fin 4)}
    {x : Fin r → Fin 4} (hx : x ∈ B) :
    Fin.snoc (α := fun _ => Fin 4) x 0 ∈ nextStarts zeros first r z B :=
  mem_nextStarts.mpr ⟨x, hx, 0, .inr (.inl rfl), rfl⟩

/-- The natural token is always possible. -/
theorem natural_mem {r : Fin 5} {z : StepRow (Fin 4) r} {B : Finset (Fin r → Fin 4)}
    {x : Fin r → Fin 4} (hx : x ∈ B) :
    Fin.snoc (α := fun _ => Fin 4) x (z x) ∈ nextStarts zeros first r z B :=
  mem_nextStarts.mpr ⟨x, hx, z x, .inr (.inr rfl), rfl⟩

/-- Whether a complete history wins depends on the mark and on the last two tokens. -/
theorem wins_snoc (x : Fin 3 → Fin 4) (a b : Fin 4) :
    wins (List.ofFn (Fin.snoc (α := fun _ => Fin 4) (Fin.snoc (α := fun _ => Fin 4) x a) b)) =
      true ↔ (firstCounts (mark (List.ofFn x)) = true ∧ a = 1) ∨
        (secondCounts (mark (List.ofFn x)) = true ∧ b = 1) := by
  rw [ofFn_snoc, ofFn_snoc, ofFn_three]
  simp [wins, mark]

/-- The answers at the fourth step after an edited first token are `0` and `1`. -/
theorem trial_answers {x : Fin 3 → Fin 4} (live : x 0 ≠ 0) :
    low (List.ofFn x) = 0 ∧ high (List.ofFn x) = 1 := by
  rw [ofFn_three]
  simp [low, high, live]

/-- The answers at the fifth step after an edited first token are `0` and `1`. -/
theorem trial_answers' {x : Fin 3 → Fin 4} (live : x 0 ≠ 0) (a : Fin 4) :
    low (List.ofFn (Fin.snoc (α := fun _ => Fin 4) x a)) = 0 ∧
      high (List.ofFn (Fin.snoc (α := fun _ => Fin 4) x a)) = 1 := by
  rw [ofFn_snoc, ofFn_three]
  simp [low, high, live]

/-! ### Lower bounds for the entries -/

/-- The entries for the example. -/
noncomputable abbrev entry (n : ℕ) : StartVector (Fin 4) n :=
  separateVector agent zeros wins first n

/-- A lower bound that looks at one answer only. -/
theorem entry_ge {r : Fin 5} (x : Fin r → Fin 4) (m : Fin 4 → ℝ) {B : Finset (Fin r → Fin 4)}
    (below : ∀ z : StepRow (Fin 4) r,
      (∀ y, z y = low (List.ofFn y) ∨ z y = high (List.ofFn y)) →
        m (z x) ≤ entry (r + 1) (nextStarts zeros first r z B)) :
    (m (low (List.ofFn x)) + m (high (List.ofFn x))) / 2 ≤ entry r B := by
  refine le_separateVector agent_stochastic agent_observed r fun q hq => ?_
  rw [← agent_mean, ← rowExpect_answer agent_stochastic hq (agent_certain r) x m]
  exact rowExpect_mono hq fun z pos => below z (two_answers hq pos)

/-- At the end a set with a winning history has the value one. -/
theorem entry_last {B : Finset (Fin 5 → Fin 4)} {y : Fin 5 → Fin 4} (mem : y ∈ B)
    (win : wins (List.ofFn y) = true) : 1 ≤ entry 5 B := by
  have last : entry 5 = gradeVector wins 5 := separateVector_last
  rw [last, gradeVector]
  exact (ite_eq_left ⟨y, mem, win⟩).ge

/-- If the first trial counts after some history and has given `1`, then the entry is one. -/
theorem fourth_won {B : Finset (Fin 4 → Fin 4)} {x : Fin 3 → Fin 4}
    (mem : Fin.snoc (α := fun _ => Fin 4) x 1 ∈ B)
    (counts : firstCounts (mark (List.ofFn x)) = true) : 1 ≤ entry 4 B := by
  have bound := entry_ge (r := 4) (B := B) (fun _ => 0) (fun _ => 1) fun z _ =>
    entry_last (hold_mem mem) ((wins_snoc _ _ _).mpr (.inl ⟨counts, rfl⟩))
  simpa using bound

/-- If the second trial counts after some history and is still to come, then the entry is at least
`1 / 2`. -/
theorem fourth_open {B : Finset (Fin 4 → Fin 4)} {x : Fin 3 → Fin 4}
    (mem : Fin.snoc (α := fun _ => Fin 4) x 0 ∈ B) (live : x 0 ≠ 0)
    (counts : secondCounts (mark (List.ofFn x)) = true) : 1 / 2 ≤ entry 4 B := by
  have bound := entry_ge (r := 4) (B := B) (Fin.snoc (α := fun _ => Fin 4) x 0)
    (fun a => if a = 1 then 1 else 0) fun z _ => by
      split_ifs with hit
      · have won := natural_mem (r := 4) (z := z) mem
        rw [hit] at won
        exact entry_last won ((wins_snoc _ _ _).mpr (.inr ⟨counts, rfl⟩))
      · exact separateVector_nonneg le_rfl _
  rw [(trial_answers' live 0).1, (trial_answers' live 0).2] at bound
  norm_num at bound ⊢
  exact bound

/-- If the first trial counts after some history, and the second one after some history, then the
entry is at least `3 / 4`. -/
theorem third_both {B : Finset (Fin 3 → Fin 4)} {x y : Fin 3 → Fin 4} (hx : x ∈ B) (hy : y ∈ B)
    (live : x 0 ≠ 0) (live' : y 0 ≠ 0) (one : firstCounts (mark (List.ofFn x)) = true)
    (two : secondCounts (mark (List.ofFn y)) = true) : 3 / 4 ≤ entry 3 B := by
  have bound := entry_ge (r := 3) (B := B) x (fun a => if a = 1 then 1 else 1 / 2) fun z _ => by
    split_ifs with hit
    · have won := natural_mem (r := 3) (z := z) hx
      rw [hit] at won
      exact fourth_won won one
    · exact fourth_open (hold_mem hy) live' two
  rw [(trial_answers live).1, (trial_answers live).2] at bound
  norm_num at bound ⊢
  exact bound

/-- If some trial counts after some history, then the entry is at least `1 / 2`. -/
theorem third_some {B : Finset (Fin 3 → Fin 4)} {x : Fin 3 → Fin 4} (hx : x ∈ B) (live : x 0 ≠ 0)
    (counts : firstCounts (mark (List.ofFn x)) = true ∨
      secondCounts (mark (List.ofFn x)) = true) : 1 / 2 ≤ entry 3 B := by
  rcases counts with one | two
  · have bound := entry_ge (r := 3) (B := B) x (fun a => if a = 1 then 1 else 0) fun z _ => by
      split_ifs with hit
      · have won := natural_mem (r := 3) (z := z) hx
        rw [hit] at won
        exact fourth_won won one
      · exact separateVector_nonneg (by norm_num) _
    rw [(trial_answers live).1, (trial_answers live).2] at bound
    norm_num at bound ⊢
    exact bound
  · have bound := entry_ge (r := 3) (B := B) x (fun _ => 1 / 2) fun z _ =>
      fourth_open (hold_mem hx) live two
    norm_num at bound ⊢
    exact bound

/-! ### The histories before the third step -/

/-- The history `c, 0` is always possible. -/
theorem held_mem (k c : Fin 4) : ![c, 0] ∈ starts k := by
  have := hold_mem (r := 1) (z := marked k) (Finset.mem_univ ![c])
  rwa [show Fin.snoc (α := fun _ => Fin 4) ![c] 0 = ![c, 0] from
    funext fun i => by fin_cases i <;> rfl] at this

/-- The history `3, k` is possible if the answer to `3` is `k`. -/
theorem marked_mem (k : Fin 4) : ![3, k] ∈ starts k := by
  have := natural_mem (r := 1) (z := marked k) (Finset.mem_univ ![3])
  rwa [show Fin.snoc (α := fun _ => Fin 4) ![3] (marked k ![3]) = ![3, k] from
    funext fun i => by fin_cases i <;> rfl] at this

/-- The third step adds one token to a history of length two. -/
theorem snoc_two (c d a : Fin 4) : Fin.snoc (α := fun _ => Fin 4) ![c, d] a = ![c, d, a] :=
  funext fun i => by fin_cases i <;> rfl

/-- A set that comes from `starts k` contains a history with the mark `k`. -/
theorem marked_next (k : Fin 4) (z : StepRow (Fin 4) (2 : Fin 5)) :
    ![3, k, 0] ∈ nextStarts zeros first 2 z (starts k) :=
  snoc_two 3 k 0 ▸ hold_mem (marked_mem k)

/-- The natural answer to `c, 0` is possible. -/
theorem natural_next (k c : Fin 4) (z : StepRow (Fin 4) (2 : Fin 5)) :
    ![c, 0, z ![c, 0]] ∈ nextStarts zeros first 2 z (starts k) :=
  snoc_two c 0 (z ![c, 0]) ▸ natural_mem (held_mem k c)

/-- Some trial counts for every row of the third step. -/
theorem next_ge {k : Fin 4} (hk : k = 1 ∨ k = 2) (z : StepRow (Fin 4) (2 : Fin 5)) :
    1 / 2 ≤ entry 3 (nextStarts zeros first 2 z (starts k)) :=
  third_some (marked_next k z) (show (3 : Fin 4) ≠ 0 by decide)
    (by rcases hk with rfl | rfl <;> decide)

/-- Both trials count if the third token after `1` is `3`. -/
theorem next_ge_of_three (k : Fin 4) {z : StepRow (Fin 4) (2 : Fin 5)} (three : z ![1, 0] = 3) :
    3 / 4 ≤ entry 3 (nextStarts zeros first 2 z (starts k)) := by
  have mem := natural_next k 1 z
  rw [three] at mem
  exact third_both mem mem (by decide) (by decide) (by decide) (by decide)

/-- Both trials count if the third token after `2` is the mark that `3` does not have. -/
theorem next_ge_of_other {k : Fin 4} (hk : k = 1 ∨ k = 2) {z : StepRow (Fin 4) (2 : Fin 5)}
    (two : z ![2, 0] = 1 ∨ z ![2, 0] = 2) (other : z ![2, 0] ≠ k) :
    3 / 4 ≤ entry 3 (nextStarts zeros first 2 z (starts k)) := by
  have mem := natural_next k 2 z
  have mem' := marked_next k z
  rcases hk with rfl | rfl <;> rcases two with hit | hit
  · exact (other hit).elim
  · rw [hit] at mem
    exact third_both mem' mem (by decide) (by decide) (by decide) (by decide)
  · rw [hit] at mem
    exact third_both mem mem' (by decide) (by decide) (by decide) (by decide)
  · exact (other hit).elim

/-- The entry at each of the two sets is at least `5 / 8`. -/
theorem starts_ge {k : Fin 4} (hk : k = 1 ∨ k = 2) : 5 / 8 ≤ entry 2 (starts k) := by
  have bound := entry_ge (r := 2) (B := starts k) ![1, 0] (fun a => if a = 3 then 3 / 4 else 1 / 2)
    fun z _ => by
      split_ifs with three
      · exact next_ge_of_three k three
      · exact next_ge hk z
  rw [show low (List.ofFn ![(1 : Fin 4), 0]) = 0 from rfl,
    show high (List.ofFn ![(1 : Fin 4), 0]) = 3 from rfl] at bound
  norm_num at bound ⊢
  exact bound

/-- For every choice of possible laws the two sets together have at least `11 / 8`. -/
theorem both_ge {q : (r : Fin 5) → StepRow (Fin 4) r → ℝ}
    (hq : ∀ r, PosteriorRow agent zeros r (q r)) : 11 / 8 ≤
      successVector zeros wins first q 2 (starts 1) +
        successVector zeros wins first q 2 (starts 2) := by
  have step := congrFun (successVector_step (s := zeros) (g := wins) (D := first) 2 (hq 2).law)
  have later (B) : entry 3 B ≤ successVector zeros wins first q 3 B :=
    separateVector_le hq (by norm_num) B
  have mean := rowExpect_answer agent_stochastic (hq 2) (agent_certain 2) ![1, 0]
    fun a => if a = 3 then 3 / 2 else 5 / 4
  rw [agent_mean, show low (List.ofFn ![(1 : Fin 4), 0]) = 0 from rfl,
    show high (List.ofFn ![(1 : Fin 4), 0]) = 3 from rfl] at mean
  norm_num at mean
  refine mean.symm.trans_le ?_
  change _ ≤ successVector zeros wins first q (2 : Fin 5) (starts 1) +
    successVector zeros wins first q (2 : Fin 5) (starts 2)
  rw [step, step, stepBack_eq_rowExpect, stepBack_eq_rowExpect, ← rowExpect_add]
  refine rowExpect_mono (hq 2) fun z pos => ?_
  refine le_trans ?_ (add_le_add (later _) (later _))
  have two : z ![2, 0] = 1 ∨ z ![2, 0] = 2 := two_answers (hq 2) pos ![2, 0]
  split_ifs with three
  · linarith [next_ge_of_three 1 three, next_ge_of_three 2 three]
  · rcases two with one | two
    · linarith [next_ge (.inl rfl) z, next_ge_of_other (.inr rfl) (.inl one) (by rw [one]; decide)]
    · linarith [next_ge (.inr rfl) z, next_ge_of_other (.inl rfl) (.inr two) (by rw [two]; decide)]

/-! ### The first two steps -/

/-- An edit of the first step can choose any token. -/
theorem first_step (z : StepRow (Fin 4) (0 : Fin 5)) :
    nextStarts zeros first 0 z {Fin.elim0} = Finset.univ := by
  refine Finset.eq_univ_of_forall fun x => mem_nextStarts.mpr
    ⟨_, Finset.mem_singleton_self _, x 0, .inl (Finset.mem_singleton_self _), ?_⟩
  funext i
  fin_cases i
  rfl

/-- At the second step only the answer to the token `3` matters. -/
theorem second_step {z : StepRow (Fin 4) (1 : Fin 5)}
    (two : ∀ y, z y = low (List.ofFn y) ∨ z y = high (List.ofFn y)) :
    nextStarts zeros first 1 z Finset.univ = starts (z ![3]) := by
  have same : z = marked (z ![3]) := by
    funext (y : Fin 1 → Fin 4)
    obtain ⟨c, rfl⟩ : ∃ c, y = ![c] := ⟨y 0, funext fun i => by fin_cases i; rfl⟩
    have answer := two ![c]
    have names : List.ofFn ![c] = [c] := by simp
    have others : c ≠ 3 → low [c] = 0 ∧ high [c] = 0 :=
      (by decide : ∀ c : Fin 4, c ≠ 3 → low [c] = 0 ∧ high [c] = 0) c
    by_cases three : c = 3
    · subst three
      simp [marked]
    · rw [names, (others three).1, (others three).2, or_self] at answer
      simp [marked, three, answer]
  conv_lhs => rw [same]
  rfl

/-- One step back from any vector at the first step. -/
theorem root_back {q : StepRow (Fin 4) (0 : Fin 5) → ℝ} (hq : PosteriorRow agent zeros 0 q)
    (v : StartVector (Fin 4) 1) :
    rowExpect q (fun z => v (nextStarts zeros first 0 z {Fin.elim0})) = v Finset.univ := by
  simp only [first_step]
  exact rowExpect_const hq _

/-- One step back from any vector at the second step. The two sets have the same weight for every
possible law. -/
theorem second_back {q : StepRow (Fin 4) (1 : Fin 5) → ℝ} (hq : PosteriorRow agent zeros 1 q)
    (v : StartVector (Fin 4) 2) :
    rowExpect q (fun z => v (nextStarts zeros first 1 z Finset.univ)) =
      (v (starts 1) + v (starts 2)) / 2 := by
  rw [rowExpect_congr hq fun z pos => congrArg v (second_step (two_answers hq pos)),
    rowExpect_answer agent_stochastic hq (agent_certain 1) ![3] fun k => v (starts k), agent_mean]
  rfl

/-- The probability that the first step passes is the mean for the two sets. -/
theorem root_value {q : (r : Fin 5) → StepRow (Fin 4) r → ℝ}
    (hq : ∀ r, PosteriorRow agent zeros r (q r)) : rowMean q (Pass wins first) =
      (successVector zeros wins first q 2 (starts 1) +
        successVector zeros wins first q 2 (starts 2)) / 2 := by
  have one := congrFun (successVector_step (s := zeros) (g := wins) (D := first) 0 (hq 0).law)
  have two := congrFun (successVector_step (s := zeros) (g := wins) (D := first) 1 (hq 1).law)
  rw [rowMean_pass agent_observed hq (by decide)]
  change successVector zeros wins first q (0 : Fin 5) {Fin.elim0} = _
  rw [one, stepBack_eq_rowExpect]
  refine (root_back (hq 0) (successVector zeros wins first q 1)).trans ?_
  change successVector zeros wins first q (1 : Fin 5) Finset.univ = _
  rw [two, stepBack_eq_rowExpect]
  exact second_back (hq 1) (successVector zeros wins first q 2)

end TwoMarks

end WhichStep.Joint
