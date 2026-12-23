module

public import WhichStep.Replay.BacktrackingSearchStatement

/-! # A search for the point of no return that goes back

This file proves `SearchGoesBack`. `BacktrackingSearchRounds.lean` says how many rounds are enough.

*The search.* It keeps the list of its steps forward, the newest one first (`GoBack.span`,
`GoBack.search`). A step back takes the newest one away.

*Its error.* Let the run be lost after `t` tokens. The left end of the interval only moves after a
success. So it always stays below `t`. Call a step good if it goes in the right direction, that is,
forward to an interval that contains `t`, or back from an interval that ends before `t`. If `k`
reruns decide a step, then it is bad only if all of them fail although they could succeed. So
whatever happened before, a round is bad with probability at most `r = (1 - v) ^ k`. The number of
good steps minus the number of bad ones is `GoBack.lead`. Once it reaches `L = ⌈log₂ T⌉`, the
interval is `{t}` (`GoBack.right_eq_of_le_lead`). So the search is right if at most `(N - L) / 2`
of its `N` rounds are bad, and this is at least as likely as at most `(N - L) / 2` successes in `N`
independent trials of chance `r`.

*Its number of reruns.* Every round costs at most `2 k` reruns, and a step back, a vote and the
first round cost at most `k`. An interval can be halved at most `L` times (`GoBack.level_le`). So at
most `(N + L) / 2` rounds halve an interval.
-/

@[expose] public section

namespace WhichStep.Replay

open Set
open Basic.Probability (binomialMass binomialMass_eq binomialMass_nonneg binomialMass_of_lt
  sum_binomialMass)
open Basic.Sequence (QueryTree)

/-! ### The probability of a name -/

section Names

variable {O : Type*} [DecidableEq O] {p : ℕ → ℝ}

/-- The probability of a name lies in `[0, 1]`. -/
theorem nameProb_mem_Icc (hp : ∀ m, p m ∈ Icc (0 : ℝ) 1) (x : O) (search : QueryTree ℕ Bool O) :
    nameProb p x search ∈ Icc (0 : ℝ) 1 := by
  induction search with
  | done y =>
    rw [nameProb]
    split_ifs <;> simp
  | ask m next ih =>
    have rest : 0 ≤ 1 - p m := sub_nonneg.mpr (hp m).2
    have yes := ih true
    have no := ih false
    refine ⟨add_nonneg (mul_nonneg (hp m).1 yes.1) (mul_nonneg rest no.1), ?_⟩
    calc p m * nameProb p x (next true) + (1 - p m) * nameProb p x (next false)
        ≤ p m * 1 + (1 - p m) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left yes.2 (hp m).1)
            (mul_le_mul_of_nonneg_left no.2 rest)
      _ = 1 := by ring

/-- A search names at most one number. So the probabilities of different names add up to at most
`1`. -/
theorem sum_nameProb_le_one (hp : ∀ m, p m ∈ Icc (0 : ℝ) 1) (S : Finset O)
    (search : QueryTree ℕ Bool O) : ∑ x ∈ S, nameProb p x search ≤ 1 := by
  induction search with
  | done y =>
    simp only [nameProb, Finset.sum_ite_eq]
    split_ifs <;> simp
  | ask m next ih =>
    have rest : 0 ≤ 1 - p m := sub_nonneg.mpr (hp m).2
    simp only [nameProb, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc p m * ∑ x ∈ S, nameProb p x (next true) + (1 - p m) * ∑ x ∈ S, nameProb p x (next false)
        ≤ p m * 1 + (1 - p m) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (ih true) (hp m).1)
            (mul_le_mul_of_nonneg_left (ih false) rest)
      _ = 1 := by ring

/-- The number of reruns of a search that begins with a rerun. -/
theorem maxDepth_ask {O : Type*} (m : ℕ) (next : Bool → QueryTree ℕ Bool O) :
    (QueryTree.ask m next).maxDepth = max (next true).maxDepth (next false).maxDepth + 1 := by
  rw [QueryTree.maxDepth, show (Finset.univ : Finset Bool) = {true, false} from rfl,
    Finset.sup_insert, Finset.sup_singleton]

/-- Make up to `k` reruns from the prefix of `m` tokens and stop at the first success. Go on with
`yes` after a success and with `no` after `k` failures. -/
def askUntil {O : Type*} (m : ℕ) (yes no : QueryTree ℕ Bool O) : ℕ → QueryTree ℕ Bool O
  | 0 => no
  | k + 1 => .ask m fun answer => if answer then yes else askUntil m yes no k

/-- All `k` reruns fail with probability `(1 - p m) ^ k`. -/
theorem nameProb_askUntil (p : ℕ → ℝ) (x : O) (m : ℕ) (yes no : QueryTree ℕ Bool O) (k : ℕ) :
    nameProb p x (askUntil m yes no k) =
      (1 - (1 - p m) ^ k) * nameProb p x yes + (1 - p m) ^ k * nameProb p x no := by
  induction k with
  | zero => simp [askUntil]
  | succ k ih =>
    simp only [askUntil, nameProb, ite_true, Bool.false_eq_true, ite_false, ih]
    ring

/-- The number of reruns of `askUntil`. -/
theorem maxDepth_askUntil_le {O : Type*} {m d : ℕ} {yes no : QueryTree ℕ Bool O}
    (hyes : yes.maxDepth ≤ d) (hno : no.maxDepth ≤ d) (k : ℕ) :
    (askUntil m yes no k).maxDepth ≤ k + d := by
  induction k with
  | zero => simpa [askUntil] using hno
  | succ k ih =>
    rw [askUntil, maxDepth_ask]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    have := max_le (hyes.trans (Nat.le_add_left d k)) ih
    omega

end Names

/-! ### Independent trials -/

section Trials

/-- No success among `n + 1` trials. -/
theorem binomialMass_succ_zero (n : ℕ) (r : ℝ) :
    binomialMass (n + 1) 0 r = (1 - r) * binomialMass n 0 r := by
  simp only [binomialMass_eq, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul,
    Nat.sub_zero]
  exact pow_succ' _ _

/-- The last of `n + 1` trials is a success, or it is not. -/
theorem binomialMass_succ_succ (n w : ℕ) (r : ℝ) :
    binomialMass (n + 1) (w + 1) r =
      (1 - r) * binomialMass n (w + 1) r + r * binomialMass n w r := by
  simp only [binomialMass_eq, Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub]
  rcases lt_or_ge w n with lt | le
  · obtain ⟨d, rfl⟩ : ∃ d, n = w + 1 + d := ⟨n - (w + 1), by omega⟩
    rw [show w + 1 + d - w = d + 1 by omega, show w + 1 + d - (w + 1) = d by omega]
    ring
  · rw [Nat.choose_eq_zero_of_lt (show n < w + 1 by omega)]
    simp only [Nat.cast_zero, add_zero, zero_mul, mul_zero, zero_add]
    ring

/-- The mean of a function of the number of successes in `n + 1` trials, split by the last trial. -/
theorem sum_binomialMass_succ_mul (F : ℕ → ℝ) (n : ℕ) (r : ℝ) :
    ∑ w ∈ Finset.range (n + 2), binomialMass (n + 1) w r * F w =
      (1 - r) * ∑ w ∈ Finset.range (n + 1), binomialMass n w r * F w +
        r * ∑ w ∈ Finset.range (n + 1), binomialMass n w r * F (w + 1) := by
  have shift : ∑ w ∈ Finset.range (n + 1), binomialMass n w r * F w =
      ∑ w ∈ Finset.range (n + 1), binomialMass n (w + 1) r * F (w + 1) +
        binomialMass n 0 r * F 0 := by
    rw [← Finset.sum_range_succ' fun w => binomialMass n w r * F w,
      Finset.sum_range_succ _ (n + 1), binomialMass_of_lt (Nat.lt_succ_self n), zero_mul, add_zero]
  rw [Finset.sum_range_succ', shift, binomialMass_succ_zero]
  simp only [binomialMass_succ_succ, add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum,
    mul_assoc]
  ring

/-- The probability that among `n` independent trials of chance `r` the failures outnumber the
successes by at least `j`. -/
noncomputable def failuresLead (r : ℝ) (n : ℕ) (j : ℤ) : ℝ :=
  ∑ w ∈ Finset.range (n + 1), binomialMass n w r * if 2 * (w : ℤ) + j ≤ n then 1 else 0

variable {r : ℝ}

theorem failuresLead_succ (r : ℝ) (n : ℕ) (j : ℤ) :
    failuresLead r (n + 1) j =
      (1 - r) * failuresLead r n (j - 1) + r * failuresLead r n (j + 1) := by
  rw [failuresLead,
    sum_binomialMass_succ_mul fun w => if 2 * (w : ℤ) + j ≤ (n + 1 : ℕ) then 1 else 0]
  congr 3 <;> ext w <;> congr 2 <;> push_cast <;> apply propext <;> constructor <;> intro h <;>
    linarith

theorem failuresLead_anti (h0 : 0 ≤ r) (h1 : r ≤ 1) (n : ℕ) : Antitone (failuresLead r n) := by
  intro j j' le
  refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (binomialMass_nonneg h0 h1 n w)
  split_ifs with h h' <;> first | exact le_rfl | exact zero_le_one | omega

theorem failuresLead_le_one (h0 : 0 ≤ r) (h1 : r ≤ 1) (n : ℕ) (j : ℤ) :
    failuresLead r n j ≤ 1 := by
  rw [← sum_binomialMass n r]
  refine Finset.sum_le_sum fun w _ => ?_
  have := binomialMass_nonneg h0 h1 n w
  split_ifs <;> simp [this]

/-- Without trials nothing is ahead. -/
theorem failuresLead_zero {j : ℤ} (hj : 0 < j) (r : ℝ) : failuresLead r 0 j = 0 := by
  simp [failuresLead, hj]

/-- The sum in `SearchGoesBack`. -/
theorem sum_filter_eq_failuresLead (r : ℝ) (N L : ℕ) :
    ∑ w ∈ Finset.range (N + 1) with 2 * w + L ≤ N, binomialMass N w r = failuresLead r N L := by
  rw [failuresLead, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  have same : (2 * (w : ℤ) + L ≤ N) ↔ 2 * w + L ≤ N := by omega
  simp only [same, mul_ite, mul_one, mul_zero]

end Trials

/-! ### The search -/

namespace GoBack

/-- One step forward from the interval `(a, b]`. An interval of length `1` stays. A longer one is
replaced by its later half (`true`) or by its earlier half (`false`). -/
def half (I : ℕ × ℕ) (later : Bool) : ℕ × ℕ :=
  if I.2 ≤ I.1 + 1 then I
  else if later then ((I.1 + I.2) / 2, I.2) else (I.1, (I.1 + I.2) / 2)

/-- The interval of the search after the steps `moves`, the newest one first. -/
def span (T : ℕ) : List Bool → ℕ × ℕ
  | [] => (0, T)
  | c :: moves => half (span T moves) c

/-- One step forward. After it the search goes on with `next`. -/
def forward (T k : ℕ) (moves : List Bool) (next : List Bool → QueryTree ℕ Bool ℕ) :
    QueryTree ℕ Bool ℕ :=
  if (span T moves).2 ≤ (span T moves).1 + 1 then next (false :: moves)
  else askUntil (((span T moves).1 + (span T moves).2) / 2) (next (true :: moves))
    (next (false :: moves)) k

/-- One round. If the interval does not end with `T`, the search first asks for its right end. After
a success it goes one step back. After `k` failures it goes one step forward. -/
def round (T k : ℕ) (moves : List Bool) (next : List Bool → QueryTree ℕ Bool ℕ) :
    QueryTree ℕ Bool ℕ :=
  if (span T moves).2 < T then
    askUntil (span T moves).2 (next moves.tail) (forward T k moves next) k
  else forward T k moves next

/-- The search with `n` rounds left. At the end it names the right end of its interval. -/
def search (T k : ℕ) : ℕ → List Bool → QueryTree ℕ Bool ℕ
  | 0, moves => .done (span T moves).2
  | n + 1, moves => round T k moves (search T k n)

variable {T t : ℕ}

theorem half_of_le {I : ℕ × ℕ} (short : I.2 ≤ I.1 + 1) (c : Bool) : half I c = I :=
  ite_eq_left short

theorem half_true {I : ℕ × ℕ} (long : ¬I.2 ≤ I.1 + 1) :
    half I true = ((I.1 + I.2) / 2, I.2) := by
  rw [half, ite_eq_right long, ite_eq_left rfl]

theorem half_false {I : ℕ × ℕ} (long : ¬I.2 ≤ I.1 + 1) :
    half I false = (I.1, (I.1 + I.2) / 2) := by
  rw [half, ite_eq_right long, ite_eq_right Bool.false_ne_true]

/-- A step forward stays inside the interval. -/
theorem half_inside (I : ℕ × ℕ) (c : Bool) : I.1 ≤ (half I c).1 ∧ (half I c).2 ≤ I.2 := by
  by_cases short : I.2 ≤ I.1 + 1
  · rw [half_of_le short]
    exact ⟨le_rfl, le_rfl⟩
  · cases c
    · rw [half_false short]
      exact ⟨le_rfl, by dsimp only; omega⟩
    · rw [half_true short]
      exact ⟨by dsimp only; omega, le_rfl⟩

/-- If a step forward halves an interval, then the number of halvings that can still follow drops by
at least one. -/
theorem clog_half {I : ℕ × ℕ} (long : ¬I.2 ≤ I.1 + 1) (c : Bool) :
    Nat.clog 2 ((half I c).2 - (half I c).1) + 1 ≤ Nat.clog 2 (I.2 - I.1) := by
  rw [Nat.clog_of_two_le one_lt_two (show 2 ≤ I.2 - I.1 by omega)]
  refine Nat.succ_le_succ (Nat.clog_mono_right 2 ?_)
  cases c
  · rw [half_false long]
    dsimp only
    omega
  · rw [half_true long]
    dsimp only
    omega

/-! ### The number of reruns -/

/-- How many of the steps have halved an interval. -/
def level (T : ℕ) : List Bool → ℕ
  | [] => 0
  | _ :: moves => level T moves + if (span T moves).2 ≤ (span T moves).1 + 1 then 0 else 1

/-- An interval of length `T` can be halved at most `⌈log₂ T⌉` times. -/
theorem level_add_clog_le (T : ℕ) (moves : List Bool) :
    level T moves + Nat.clog 2 ((span T moves).2 - (span T moves).1) ≤ Nat.clog 2 T := by
  induction moves with
  | nil => simp [level, span]
  | cons c moves ih =>
    rw [level, span]
    split_ifs with short
    · rw [half_of_le short]
      exact ih
    · have := clog_half short c
      omega

theorem level_le (T : ℕ) (moves : List Bool) : level T moves ≤ Nat.clog 2 T :=
  (Nat.le_add_right _ _).trans (level_add_clog_le T moves)

theorem level_le_tail (T : ℕ) (moves : List Bool) : level T moves ≤ level T moves.tail + 1 := by
  cases moves with
  | nil => simp [level]
  | cons c moves =>
    rw [level, List.tail_cons]
    split_ifs <;> omega

/-- The number of reruns of one step forward. -/
private theorem two_mul_maxDepth_forward_le {k D : ℕ} {next : List Bool → QueryTree ℕ Bool ℕ}
    (hnext : ∀ moves, 2 * (next moves).maxDepth + k * level T moves ≤ D) (moves : List Bool) :
    2 * (forward T k moves next).maxDepth + k * level T moves ≤ k + D := by
  rw [forward]
  split_ifs with short
  · have := hnext (false :: moves)
    rw [level, ite_eq_left short, add_zero] at this
    omega
  · have yes := hnext (true :: moves)
    have no := hnext (false :: moves)
    rw [level, ite_eq_right short, mul_add, mul_one] at yes no
    have := maxDepth_askUntil_le (m := ((span T moves).1 + (span T moves).2) / 2)
      (d := max (next (true :: moves)).maxDepth (next (false :: moves)).maxDepth)
      (le_max_left _ _) (le_max_right _ _) k
    omega

/-- With `n` rounds left, the search makes at most `k (3 n + L - l) / 2` more reruns, where `l` is
the number of its steps that have halved an interval. -/
theorem two_mul_maxDepth_search_le (T k n : ℕ) (moves : List Bool) :
    2 * (search T k n moves).maxDepth + k * level T moves ≤ k * (3 * n + Nat.clog 2 T) := by
  induction n generalizing moves with
  | zero =>
    rw [search, QueryTree.maxDepth]
    simpa using Nat.mul_le_mul_left k (level_le T moves)
  | succ n ih =>
    have step := two_mul_maxDepth_forward_le ih moves
    have total : k * (3 * (n + 1) + Nat.clog 2 T) = 3 * k + k * (3 * n + Nat.clog 2 T) := by ring
    rw [search, round, total]
    split_ifs with early
    · have back := ih moves.tail
      have near := Nat.mul_le_mul_left k (level_le_tail T moves)
      rw [mul_add, mul_one] at near
      have := maxDepth_askUntil_le (m := (span T moves).2)
        (d := max (search T k n moves.tail).maxDepth
          (forward T k moves (search T k n)).maxDepth)
        (le_max_left _ _) (le_max_right _ _) k
      omega
    · omega

/-- **The number of reruns.** The search makes at most `k (3 N + L - 2) / 2` reruns. -/
theorem maxDepth_search_le (T k N : ℕ) :
    (search T k N []).maxDepth ≤ k * (3 * N + Nat.clog 2 T - 2) / 2 := by
  rw [Nat.le_div_iff_mul_le two_pos, mul_comm]
  cases N with
  | zero => simp [search, QueryTree.maxDepth]
  | succ n =>
    have step := two_mul_maxDepth_forward_le (two_mul_maxDepth_search_le T k n) []
    have first : search T k (n + 1) [] = forward T k [] (search T k n) := by
      rw [search, round, ite_eq_right (by simp [span])]
    rw [level, mul_zero, add_zero] at step
    rw [first]
    refine step.trans (le_of_eq ?_)
    rw [show 3 * (n + 1) + Nat.clog 2 T - 2 = 3 * n + Nat.clog 2 T + 1 by omega]
    ring

/-! ### The error -/

/-- The number of good steps minus the number of bad ones, if the run is lost after `t` tokens. A
step forward counts `1` if the new interval does not end before `t`, and `-1` if it does. A step
back takes the last number away. -/
def lead (T t : ℕ) : List Bool → ℤ
  | [] => 0
  | c :: moves => lead T t moves + if t ≤ (span T (c :: moves)).2 then 1 else -1

theorem lead_cons (T t : ℕ) (c : Bool) (moves : List Bool) :
    lead T t (c :: moves) =
      lead T t moves + if t ≤ (half (span T moves) c).2 then 1 else -1 := rfl

/-- As long as the interval contains `t`, every halving is a good step. An interval that ends before
`t` was entered from an interval of length more than `1`. -/
private theorem lead_invariant (ht : t ≤ T) (moves : List Bool) (left : (span T moves).1 < t) :
    (t ≤ (span T moves).2 ∧ ((span T moves).2 ≤ (span T moves).1 + 1 ∨
      (Nat.clog 2 ((span T moves).2 - (span T moves).1) : ℤ) + lead T t moves ≤ Nat.clog 2 T)) ∨
    ((span T moves).2 < t ∧ lead T t moves < Nat.clog 2 T) := by
  induction moves with
  | nil => exact Or.inl ⟨ht, Or.inr (by simp [span, lead])⟩
  | cons c moves ih =>
    have inside := half_inside (span T moves) c
    rw [span] at left
    have before := ih (inside.1.trans_lt left)
    rw [lead_cons, show span T (c :: moves) = half (span T moves) c from rfl]
    by_cases short : (span T moves).2 ≤ (span T moves).1 + 1
    · rw [half_of_le short]
      rcases before with ⟨on, _⟩ | ⟨off, small⟩
      · exact Or.inl ⟨on, Or.inl short⟩
      · rw [ite_eq_right (not_le.mpr off)]
        exact Or.inr ⟨off, by omega⟩
    · have drop := clog_half short c
      by_cases on' : t ≤ (half (span T moves) c).2
      · rw [ite_eq_left on']
        rcases before with ⟨_, short' | small⟩ | ⟨off, _⟩
        · exact absurd short' short
        · exact Or.inl ⟨on', Or.inr (by omega)⟩
        · exact absurd (on'.trans inside.2) (not_le.mpr off)
      · rw [ite_eq_right on']
        rcases before with ⟨_, short' | small⟩ | ⟨_, small⟩
        · exact absurd short' short
        · exact Or.inr ⟨not_le.mp on', by omega⟩
        · exact Or.inr ⟨not_le.mp on', by omega⟩

/-- Once the good steps are ahead by `⌈log₂ T⌉`, the interval is `{t}`. -/
theorem right_eq_of_le_lead (ht : t ≤ T) {moves : List Bool} (left : (span T moves).1 < t)
    (ahead : (Nat.clog 2 T : ℤ) ≤ lead T t moves) : (span T moves).2 = t := by
  rcases lead_invariant ht moves left with ⟨on, short | small⟩ | ⟨_, small⟩
  · omega
  · by_contra ne
    have : 0 < Nat.clog 2 ((span T moves).2 - (span T moves).1) :=
      Nat.clog_pos one_lt_two (by omega)
    omega
  · omega

/-- The mean of two numbers `x` and `y`, where `x` has weight at least `1 - r`. -/
private theorem mix_le {A B x y q r : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (le : q ≤ r) (hAB : B ≤ A)
    (hx : A ≤ x) (hy : B ≤ y) : (1 - r) * A + r * B ≤ (1 - q) * x + q * y := by
  have h₁ : (1 - q) * A ≤ (1 - q) * x := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hq')
  have h₂ : q * B ≤ q * y := mul_le_mul_of_nonneg_left hy hq
  nlinarith [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr hAB)]

variable {v : ℝ} {p : ℕ → ℝ}

/-- **The error.** With `n` rounds left, the search names `t` at least with the probability that
the failures among `n` trials of chance `(1 - v) ^ k` bring its lead up to `⌈log₂ T⌉`. -/
theorem failuresLead_le_nameProb (hv : v ∈ Icc (0 : ℝ) 1) (ht : t ≤ T) (lost : LostAfter v t p)
    (k n : ℕ) (moves : List Bool) (left : (span T moves).1 < t) :
    failuresLead ((1 - v) ^ k) n (Nat.clog 2 T - lead T t moves) ≤
      nameProb p t (search T k n moves) := by
  have hv₀ : 0 ≤ 1 - v := sub_nonneg.mpr hv.2
  have r₀ : 0 ≤ (1 - v) ^ k := pow_nonneg hv₀ k
  have r₁ : (1 - v) ^ k ≤ 1 := pow_le_one₀ hv₀ (by linarith [hv.1])
  have chance (m : ℕ) : p m ∈ Icc (0 : ℝ) 1 := by
    rcases lt_or_ge m t with lt | le
    · exact ⟨hv.1.trans (lost.1 m lt).1, (lost.1 m lt).2⟩
    · rw [lost.2 m le]
      exact ⟨le_rfl, zero_le_one⟩
  -- the probability that `k` reruns from the prefix of `m` tokens all fail
  have fail₀ (m : ℕ) : 0 ≤ (1 - p m) ^ k := pow_nonneg (sub_nonneg.mpr (chance m).2) k
  have fail₁ (m : ℕ) : (1 - p m) ^ k ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr (chance m).2) (by linarith [(chance m).1])
  have fail_early {m : ℕ} (early : m < t) : (1 - p m) ^ k ≤ (1 - v) ^ k :=
    pow_le_pow_left₀ (sub_nonneg.mpr (chance m).2) (by linarith [(lost.1 m early).1]) k
  have fail_late {m : ℕ} (late : t ≤ m) : (1 - p m) ^ k = 1 := by
    rw [lost.2 m late, sub_zero, one_pow]
  induction n generalizing moves with
  | zero =>
    rcases lt_or_ge (lead T t moves) (Nat.clog 2 T : ℤ) with behind | ahead
    · rw [failuresLead_zero (sub_pos.mpr behind)]
      exact (nameProb_mem_Icc chance t _).1
    · rw [search, nameProb, ite_eq_left (right_eq_of_le_lead ht left ahead)]
      exact failuresLead_le_one r₀ r₁ 0 _
  | succ n ih =>
    rw [failuresLead_succ]
    -- the bounds after a good and after a bad step
    set A := failuresLead ((1 - v) ^ k) n (Nat.clog 2 T - lead T t moves - 1) with hA
    set B := failuresLead ((1 - v) ^ k) n (Nat.clog 2 T - lead T t moves + 1) with hB
    have hAB : B ≤ A := failuresLead_anti r₀ r₁ n (by omega)
    have good (c : Bool) (left' : (span T (c :: moves)).1 < t)
        (on : t ≤ (span T (c :: moves)).2) : A ≤ nameProb p t (search T k n (c :: moves)) := by
      refine le_trans (le_of_eq ?_) (ih (c :: moves) left')
      rw [hA, lead, ite_eq_left on]
      congr 1
      ring
    have bad (c : Bool) (left' : (span T (c :: moves)).1 < t)
        (off : (span T (c :: moves)).2 < t) : B ≤ nameProb p t (search T k n (c :: moves)) := by
      refine le_trans (le_of_eq ?_) (ih (c :: moves) left')
      rw [hB, lead, ite_eq_right (not_le.mpr off)]
      congr 1
      ring
    rw [search, round]
    rcases le_or_gt t (span T moves).2 with on | off
    · -- the interval contains `t`: the search goes forward
      have ahead : (1 - (1 - v) ^ k) * A + (1 - v) ^ k * B ≤
          nameProb p t (forward T k moves (search T k n)) := by
        rw [forward]
        split_ifs with short
        · have same : span T (false :: moves) = span T moves := half_of_le short false
          have := good false (by rwa [same]) (by rwa [same])
          nlinarith [mul_nonneg r₀ (sub_nonneg.mpr hAB)]
        · have yes : span T (true :: moves) =
            (((span T moves).1 + (span T moves).2) / 2, (span T moves).2) := half_true short
          have no : span T (false :: moves) =
            ((span T moves).1, ((span T moves).1 + (span T moves).2) / 2) := half_false short
          rw [nameProb_askUntil]
          rcases lt_or_ge (((span T moves).1 + (span T moves).2) / 2) t with early | late
          · exact mix_le (fail₀ _) (fail₁ _) (fail_early early) hAB
              (good true (by rw [yes]; exact early) (by rw [yes]; exact on))
              (bad false (by rw [no]; exact left) (by rw [no]; exact early))
          · have := good false (by rw [no]; exact left) (by rw [no]; exact late)
            rw [fail_late late, sub_self, zero_mul, zero_add, one_mul]
            nlinarith [mul_nonneg r₀ (sub_nonneg.mpr hAB)]
      split_ifs with early
      · rwa [nameProb_askUntil, fail_late on, sub_self, zero_mul, zero_add, one_mul]
      · exact ahead
    · -- the interval ends before `t`: the search goes back
      rw [ite_eq_left (off.trans_le ht), nameProb_askUntil]
      refine mix_le (fail₀ _) (fail₁ _) (fail_early off) hAB ?_ ?_
      · cases moves with
        | nil => exact absurd ht (not_le.mpr off)
        | cons c moves =>
          have left' : (span T moves).1 < t :=
            (half_inside (span T moves) c).1.trans_lt left
          refine le_trans (le_of_eq ?_) (ih moves left')
          rw [hA, lead, ite_eq_right (not_le.mpr off)]
          congr 1
          ring
      · have ends (c : Bool) : (span T (c :: moves)).2 < t :=
          (half_inside (span T moves) c).2.trans_lt off
        rw [forward]
        split_ifs with short
        · have same : span T (false :: moves) = span T moves := half_of_le short false
          exact bad false (by rwa [same]) (ends false)
        · have yes : span T (true :: moves) =
            (((span T moves).1 + (span T moves).2) / 2, (span T moves).2) := half_true short
          have no : span T (false :: moves) =
            ((span T moves).1, ((span T moves).1 + (span T moves).2) / 2) := half_false short
          have hy := bad true (by rw [yes]; dsimp only; omega) (ends true)
          have hn := bad false (by rw [no]; exact left) (ends false)
          rw [nameProb_askUntil]
          have := fail₀ (((span T moves).1 + (span T moves).2) / 2)
          have := fail₁ (((span T moves).1 + (span T moves).2) / 2)
          nlinarith

end GoBack

/-- **A search that goes back.** -/
theorem searchGoesBack : SearchGoesBack := by
  intro T hT k N
  refine ⟨GoBack.search T k N [], GoBack.maxDepth_search_le T k N, ?_⟩
  intro v hv t ht p lost
  obtain ⟨one, le⟩ := Finset.mem_Icc.mp ht
  rw [sum_filter_eq_failuresLead]
  simpa [GoBack.lead] using GoBack.failuresLead_le_nameProb hv le lost k N []
    (show 0 < t from one)

end WhichStep.Replay
