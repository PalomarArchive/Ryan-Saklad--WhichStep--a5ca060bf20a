module

public import WhichStep.Joint.Support

/-! # One choice at a history must serve every remaining budget

A history can occur under more than one budget. Pick a natural answer spoiling
the largest budget that can lose there. The same answer then spoils each smaller
one. Dually a child that can win with the least budget suffices for every larger
budget. These selections construct single response tables, without consulting
the set of interventions that was used to get to a history.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability

variable {V : Type} {T : ℕ} {K : TokenKernel V} {s : Fin T → V}
  {g : List V → Bool} {C : Finset (Fin T)}
  {Q R : List V → (V → Prop) → Prop}

/-- Increasing an edit allowance preserves a win for every monotone response rule. -/
theorem monotone_budget
    (mono : ∀ h P P', (∀ a, P a → P' a) → Q h P → Q h P') {n a b : ℕ} {h : List V}
    (ab : a ≤ b) (win : backward Q s g C n h a) : backward Q s g C n h b := by
  induction n generalizing h a b with
  | zero => exact win
  | succ n ih =>
    rw [backward] at win ⊢
    obtain ⟨i, hi, win⟩ := win
    refine ⟨i, hi, ?_⟩
    rcases win with keep | ⟨mem, pos, x, edit⟩ | free
    · exact Or.inl (ih ab keep)
    · exact Or.inr (Or.inl ⟨mem, pos.trans_le ab, x, ih (Nat.sub_le_sub_right ab 1) edit⟩)
    · exact Or.inr (Or.inr (mono _ _ _ (fun _ => ih ab) free))

theorem force_mono {n a b : ℕ} {h : List V} (ab : a ≤ b)
    (win : Force K s g C n h a) : Force K s g C n h b :=
  monotone_budget (fun _ _ _ imp yes x ok => imp x (yes x ok)) ab win

theorem can_mono {n a b : ℕ} {h : List V} (ab : a ≤ b)
    (win : Can K s g C n h a) : Can K s g C n h b :=
  monotone_budget (fun _ _ _ imp ⟨x, ok, yes⟩ => ⟨x, ok, imp x yes⟩) ab win

/-- Sufficient comparison condition on the natural continuations. The other
branches are identical and require only the induction hypothesis. -/
theorem compare_games (Q R : List V → (V → Prop) → Prop)
    (s : Fin T → V) (g : List V → Bool) (C : Finset (Fin T)) (B : ℕ)
    (next : ∀ (h : List V) n k, h.length + (n + 1) = T → k ≤ B →
      (∀ a, backward Q s g C n (h ++ [a]) k → backward R s g C n (h ++ [a]) k) →
      Q h (fun a => backward Q s g C n (h ++ [a]) k) →
      R h (fun a => backward R s g C n (h ++ [a]) k))
    {n : ℕ} {h : List V} {k : ℕ} (len : h.length + n = T) (cap : k ≤ B) :
    backward Q s g C n h k → backward R s g C n h k := by
  induction n generalizing h k with
  | zero => exact id
  | succ n ih =>
    simp only [backward]
    rintro ⟨i, hi, win⟩
    refine ⟨i, hi, ?_⟩
    have step (a : V) : (h ++ [a]).length + n = T := by simp; omega
    rcases win with keep | ⟨mem, pos, x, edit⟩ | free
    · exact Or.inl (ih (step _) cap keep)
    · exact Or.inr (Or.inl ⟨mem, pos, x, ih (step _) (by omega) edit⟩)
    · exact Or.inr (Or.inr (next h n k len cap (fun _ => ih (step _) cap) free))

/-- In a finite interval of budgets a least winning child is optimal at
every budget, provided winning persists when the budget rises. -/
theorem select_child (A : V → Prop) (P : V → ℕ → Prop)
    (inh : ∃ a, A a) (mono : ∀ a j k, j ≤ k → P a j → P a k) (B : ℕ) :
    ∃ a, A a ∧ ∀ k ≤ B, (∃ b, A b ∧ P b k) → P a k := by
  classical
  let good := (Finset.range (B + 1)).filter fun k => ∃ b, A b ∧ P b k
  have mem (k) (cap : k ≤ B) (win : ∃ b, A b ∧ P b k) : k ∈ good :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le cap), win⟩
  by_cases some : good.Nonempty
  · obtain ⟨a, ok, win⟩ := (Finset.mem_filter.mp (good.min'_mem some)).2
    exact ⟨a, ok, fun k cap ex => mono _ _ _ (good.min'_le _ (mem k cap ex)) win⟩
  · obtain ⟨a, ok⟩ := inh
    exact ⟨a, ok, fun k cap ex => (some ⟨k, mem k cap ex⟩).elim⟩

variable [Fintype V] [Inhabited V]

omit [Fintype V] in
theorem play_between {u : List V → V} (ok : Legal K s u)
    (g : List V → Bool) (C : Finset (Fin T)) (k : ℕ) :
    (Force K s g C T [] k → Play u s g C T [] k) ∧
    (Play u s g C T [] k → Can K s g C T [] k) := by
  constructor
  · apply compare_games _ _ _ _ _ k _ (Nat.zero_add _) le_rfl
    exact fun h n _ len _ ih win => ih _ (win (u h) (ok.1 h (by omega)))
  · apply compare_games _ _ _ _ _ k _ (Nat.zero_add _) le_rfl
    exact fun h n _ len _ ih win => ⟨_, ok.1 h (by omega), ih _ win⟩

/-- One response table spoils every losing budget up to `B` at the root,
even if different intervention schedules reach the same history. -/
theorem spoiling_table (hK : IsRowStochastic K) (hs : Observed K s)
    (g : List V → Bool) (C : Finset (Fin T)) (B : ℕ) :
    ∃ u, Legal K s u ∧ ∀ k ≤ B, Play u s g C T [] k → Force K s g C T [] k := by
  classical
  -- Minimize B minus the largest budget at which a natural child can lose.
  let lose := fun (h : List V) a j =>
    ¬ Force K s g C (T - (h.length + 1)) (h ++ [a]) (B - j)
  choose answer legal best using fun h => select_child (Allowed K s h) (lose h)
    (exists_allowed hK hs h) (fun _ _ _ le no yes => no
      (force_mono (Nat.sub_le_sub_left le B) yes)) B
  let u := fun h : List V => if h.length < T then answer h else default
  have valid : Legal K s u := by
    refine ⟨fun h lt => ?_, fun _ le => ite_eq_right (not_lt.mpr le)⟩
    simpa only [u, ite_eq_left lt] using legal h
  refine ⟨u, valid, fun k cap => ?_⟩
  apply compare_games _ _ _ _ _ B _ (Nat.zero_add _) cap
  intro h n j len cost ih win b hb
  have horizon : T - (h.length + 1) = n := by omega
  have rem : B - (B - j) = j := by omega
  have natural := ih (u h) win
  rw [show u h = answer h from ite_eq_left (by omega)] at natural
  by_contra lost
  have fail : lose h b (B - j) := by simpa only [lose, horizon, rem] using lost
  have bad := best h (B - j) (Nat.sub_le _ _) ⟨b, hb, fail⟩
  exact bad (by simpa only [horizon, rem] using natural)

/-- Dually, one table realizes every possible budgeted success at the root. -/
theorem helping_table (hK : IsRowStochastic K) (hs : Observed K s)
    (g : List V → Bool) (C : Finset (Fin T)) (B : ℕ) :
    ∃ u, Legal K s u ∧ ∀ k ≤ B, Can K s g C T [] k → Play u s g C T [] k := by
  classical
  let win := fun (h : List V) a k =>
    Can K s g C (T - (h.length + 1)) (h ++ [a]) k
  choose answer legal best using fun h => select_child (Allowed K s h) (win h)
    (exists_allowed hK hs h) (fun _ _ _ le => can_mono le) B
  let u := fun h : List V => if h.length < T then answer h else default
  have valid : Legal K s u := by
    refine ⟨fun h lt => ?_, fun _ le => ite_eq_right (not_lt.mpr le)⟩
    simpa only [u, ite_eq_left lt] using legal h
  refine ⟨u, valid, fun k cap => ?_⟩
  apply compare_games _ _ _ _ _ B _ (Nat.zero_add _) cap
  intro h n j len cost ih reach
  have horizon : T - (h.length + 1) = n := by omega
  apply ih (u h)
  rw [show u h = answer h from ite_eq_left (by omega)]
  have good := best h j cost
  simp only [win, horizon] at good
  exact good reach

/-- At every budget the backward pass decides both extremes over the legal
tables, with necessity witnessed by one table per extreme for all budgets. -/
theorem budget_test (hK : IsRowStochastic K) (hs : Observed K s)
    (g : List V → Bool) (C : Finset (Fin T)) (k : ℕ) :
    ((∀ u, Legal K s u → Play u s g C T [] k) ↔ Force K s g C T [] k) ∧
    ((∀ u, Legal K s u → ¬ Play u s g C T [] k) ↔ ¬ Can K s g C T [] k) := by
  constructor
  · refine ⟨fun all => ?_, fun force _ ok => (play_between ok g C k).1 force⟩
    obtain ⟨u, law, spoils⟩ := spoiling_table hK hs g C k
    exact spoils k le_rfl (all u law)
  · refine ⟨fun none possible => ?_, fun no _ ok play => no ((play_between ok g C k).2 play)⟩
    obtain ⟨u, law, helps⟩ := helping_table hK hs g C k
    exact none u law (helps k le_rfl possible)

end WhichStep.Joint
