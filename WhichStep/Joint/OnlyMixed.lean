module

public import WhichStep.Joint.Mixed
public import WhichStep.Joint.OnlyMixedStatement

/-! # Proof for the step that needs an added variable to be blamed

Only one table fits the record. It answers `0` everywhere. So the tests for all groups with a grader
that reads the transcript reduce to a few transcripts of two tokens.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability Structural

namespace OnlyMixedProof

/-- The chances of the two steps. -/
noncomputable abbrev chance : TokenKernel (Fin 3) := fun h a =>
  if h = [] then (if a = 2 then 0 else 1 / 2) else if a = 0 then 1 else 0

/-- The recorded run. -/
abbrev run : Fin 2 → Fin 3 := fun _ => 0

/-- The grade. -/
abbrev grade : List (Fin 3) → Bool := fun h =>
  h.getD 0 0 == 2 || (h.getD 0 0 == 1 && h.getD 1 0 == 1)

/-- The rows are probabilities. -/
theorem chance_rows : IsRowStochastic chance := by
  intro h
  by_cases e : h = []
  · refine ⟨fun a => ?_, ?_⟩
    · simp only [chance, e, ite_true]
      split <;> norm_num
    · rw [Fin.sum_univ_three]
      simp [chance, e]
      norm_num
  · refine ⟨fun a => ?_, ?_⟩
    · simp only [chance, e, ite_false]
      split <;> norm_num
    · rw [Fin.sum_univ_three]
      simp [chance, e]

/-- The recorded run has positive probability. -/
theorem run_observed : Observed chance run := by
  intro i
  fin_cases i
  · change 0 < chance [] 0
    simp [chance]
  · change 0 < chance [0] 0
    simp [chance]

/-- The only table that fits the record answers `0` everywhere. -/
theorem table_zero {u : List (Fin 3) → Fin 3} (ok : Legal chance run u) : u = fun _ => 0 := by
  funext h
  match h with
  | [] => exact (ok.1 [] (by decide)).2 0 rfl
  | [a] =>
    have pos := (ok.1 [a] (by simp)).1
    by_contra ne
    simp [chance, ne] at pos
  | _ :: _ :: _ => exact ok.2 _ (by simp)

/-- The table with zeros everywhere fits the record. -/
theorem zero_legal : Legal chance run fun _ => 0 := by
  refine ⟨fun h _ => ⟨?_, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  by_cases e : h = [] <;> simp [chance, e]

/-- Success with editable steps in `D` and natural answers `w`, spelled out for two steps. -/
theorem path_two {w : List (Fin 3) → Fin 3} {D : Finset (Fin 2)} (p : PathAt run grade w D) :
    ∃ a b, grade [a, b] = true ∧ (0 ∈ D ∨ a = 0 ∨ a = w []) ∧ (1 ∈ D ∨ b = 0 ∨ b = w [a]) := by
  obtain ⟨x, win, allowed⟩ := p
  exact ⟨x 0, x 1, win, allowed 0, allowed 1⟩

/-- Changing the first token to `2` gives success, whatever the natural answers are. -/
theorem first_passes (w : List (Fin 3) → Fin 3) : PathAt run grade w {0} := by
  refine ⟨![2, 0], rfl, fun i => ?_⟩
  fin_cases i
  · exact .inl (by decide)
  · exact .inr (.inl rfl)

/-- If the first step has to answer `0`, no transcript succeeds. -/
theorem first_needed {D : Finset (Fin 2)} (p : PathAt run grade (fun _ => 0) D) : 0 ∈ D := by
  obtain ⟨a, b, win, first, _⟩ := path_two p
  refine first.resolve_right fun low => ?_
  have zero : a = 0 := low.elim id id
  subst zero
  revert win
  fin_cases b <;> decide

/-- The table that answers `1` at the first step makes the second step alone minimal. -/
theorem switch_minimal :
    MinimalAt run grade (fun h => if h = [] then 1 else 0) {1} := by
  constructor
  · refine ⟨![1, 1], rfl, fun i => ?_⟩
    fin_cases i
    · exact .inr (.inr rfl)
    · exact .inl (by decide)
  · intro E sub p
    rw [Finset.singleton_subset_iff]
    obtain ⟨a, b, win, first, second⟩ := path_two p
    refine second.resolve_right fun low => ?_
    have zero : b = 0 := low.elim id fun q => by simpa using q
    have early : a = 0 ∨ a = 1 := (first.resolve_left fun mem => by
      have := sub mem
      revert this
      decide).imp id fun q => by simpa using q
    subst zero
    rcases early with rfl | rfl <;> revert win <;> decide

end OnlyMixedProof

open OnlyMixedProof

/-- The second step is blamed only together with an added variable. -/
theorem only_mixed : OnlyMixed := by
  unfold OnlyMixed
  intro K s g
  have hK : IsRowStochastic K := chance_rows
  have hs : Observed K s := run_observed
  have fail : g (List.ofFn s) = false := rfl
  have second_fails : ¬ Pass g {(1 : Fin 2)} (fun _ => 0) := fun p => by
    have := first_needed ((pass_iff zero_legal fail {1}).mp p)
    revert this
    decide
  refine ⟨fun u ok => ?_, fun ν W N ref honest u ok D mem cause => ?_,
    ⟨fun h => if h = [] then 1 else 0, fun h _ => ?_, rfl, switch_minimal⟩, ?_⟩
  · have zero := table_zero ok
    subst zero
    exact ⟨rfl, (pass_iff ok fail {0}).mpr (first_passes fun _ => 0), second_fails⟩
  · have old_mem (i : Fin 2) : old (ν := ν) (group D) (.inl (some i)) ↔ i ∈ D :=
      ⟨fun ⟨j, hj, e⟩ => by cases Sum.inl.inj e; exact hj, fun h => ⟨some i, h, rfl⟩⟩
    obtain ⟨t, legal, least⟩ := (honest_groups hK hs fail D ⟨1, mem⟩ false).1.mp
      ⟨ν, W, N, ref, honest, (possible_iff hK s _).mpr ⟨u, ok, _, cause, old_mem,
        ⟨fun ⟨_, _, _, e⟩ => (nomatch e), fun e => (nomatch e)⟩⟩⟩
    have zero := table_zero legal
    subst zero
    have sub := least.2 {0} (Finset.singleton_subset_iff.mpr (first_needed least.1))
      (first_passes fun _ => 0)
    have := sub mem
    revert this
    decide
  · by_cases e : h = [] <;> simp [K, e]
  · have test : ProjectionTest K s g {(1 : Fin 2)} true := by
      refine ⟨fun force => ?_, fun h => if h = [] then 1 else 0, fun h _ => ?_, switch_minimal⟩
      · rw [← sure_pass hK hs fail, sure_iff hK] at force
        exact second_fails (force _ zero_legal)
      · by_cases e : h = [] <;> simp [K, e]
    obtain ⟨N, ref, honest, possible⟩ :=
      (honest_groups hK hs fail {1} ⟨1, Finset.mem_singleton_self 1⟩ true).2 test 0
    obtain ⟨t, legal, cause⟩ := (possible_iff hK s _).mp possible
    have same : (Sum.elim (group {(1 : Fin 2)}) fun _ : Fin 1 => true = true) =
        fun k => k = .inl (some 1) ∨ k = .inr 0 := by
      funext k
      apply propext
      rcases k with (_ | i) | j
      · simp [group]
      · simp [group]
      · simp [Subsingleton.elim j 0]
    refine ⟨N, ref, honest, fun u ok => ?_⟩
    rw [table_zero ok]
    rw [table_zero legal] at cause
    have cause : Version.modified.Cause N (fun _ => 0)
        (fun k => k = .inl (some 1) ∨ k = .inr 0) (.inl none) := same ▸ cause
    refine ⟨cause, fun p => ?_, fun p => ?_⟩
    · cases cause.2.2 _ (fun k hk => .inl hk) p (.inr 0) (.inr rfl)
    · cases cause.2.2 _ (fun k hk => .inr hk) p (.inl (some 1)) (.inl rfl)

end WhichStep.Joint
