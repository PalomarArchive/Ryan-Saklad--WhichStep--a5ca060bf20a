module

public import WhichStep.Replay.RescueAmplifyRounds
public import WhichStep.Replay.WeightedGapRounds

/-! # Repeated graph tests on the state table

Matching either replay code after a new round implies matching the corresponding old
code and its last digit. The digit itself contains the role, vertex and colour.
Thus a later test cannot erase an earlier disagreement, even with a history sampler.
-/

@[expose] public section

namespace WhichStep.Replay.Amplify

variable {n : ℕ} {E : List (ℕ × ℕ)} {r t a b c : ℕ} {s : Bool}

local notation "M" => roleSize n E

/-- Three prefixes at the end of the same number of tests. The run has one version
for each role while the replay has only one. -/
def Ready (n : ℕ) (E : List (ℕ × ℕ)) (r t : ℕ)
    (h : Bool → List (Fin (roleTable n E).tokens)) (k : List (Fin (roleTable n E).tokens)) : Prop :=
  ∃ (a : Bool → ℕ) (b c : ℕ), (∀ s, Run n E r t s (h s) (a s)) ∧ Replay n E r t k b c

/-- At both run prefixes the entire claim sequence agrees with one of the replay sequences. -/
def Fits (n : ℕ) (E : List (ℕ × ℕ)) (r t : ℕ)
    (h : Bool → List (Fin (roleTable n E).tokens)) (k : List (Fin (roleTable n E).tokens)) : Prop :=
  ∃ (a : Bool → ℕ) (b c : ℕ), (∀ s, Run n E r t s (h s) (a s)) ∧ Replay n E r t k b c ∧
    ∀ s, a s = b ∨ a s = c

private theorem fit_iff {h : Bool → List (Fin (roleTable n E).tokens)}
    {k : List (Fin (roleTable n E).tokens)} {a : Bool → ℕ}
    (runs : ∀ s, Run n E r t s (h s) (a s)) (replay : Replay n E r t k b c) :
    Fits n E r t h k ↔ ∀ s, a s = b ∨ a s = c := by
  refine ⟨?_, fun H => ⟨a, b, c, runs, replay, H⟩⟩
  rintro ⟨a', b', c', runs', replay', agree⟩ s
  obtain ⟨_, st⟩ := replay.2.2.2
  obtain ⟨_, st'⟩ := replay'.2.2.2
  rw [← (runs s).2.2.left, (runs' s).2.2.left, ← st.left, st'.left, ← st.right, st'.right]
  exact agree s

private theorem unpack {p q i j : ℕ} (hi : i < M) (hj : j < M)
    (eq : M * p + i = M * q + j) : p = q ∧ i = j := by
  have last := congrArg (· % M) eq
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at last
  subst j
  exact ⟨Nat.eq_of_mul_eq_mul_left roleSize_pos (Nat.add_right_cancel eq), rfl⟩

private theorem unpack_claim {v : Fin n} {x : Fin 3} {u : Bool → Fin n} {y : Fin 3 × Fin 3}
    (eq : M * a + claimNumber s v x = M * b + claimNumber false (u false) y.1 ∨
      M * a + claimNumber s v x = M * c + claimNumber true (u true) y.2) :
    (a = b ∨ a = c) ∧ v = u s ∧ x = placeColour y s := by
  rcases eq with eq | eq
  · obtain ⟨p, h⟩ := unpack (digit_lt E s v x) (digit_lt E _ _ _) eq
    obtain ⟨rfl, rfl, rfl⟩ := claimNumber_inj.mp h
    exact ⟨.inl p, rfl, rfl⟩
  · obtain ⟨p, h⟩ := unpack (digit_lt E s v x) (digit_lt E _ _ _) eq
    obtain ⟨rfl, rfl, rfl⟩ := claimNumber_inj.mp h
    exact ⟨.inr p, rfl, rfl⟩

/-- The table implements the two-step test at every triple of consistent prefixes. -/
theorem tests (r : ℕ) (pos : 0 < E.length) (ends : ∀ e ∈ E, e.1 < n ∧ e.2 < n) :
    Tests (V := Fin (roleTable n E).tokens) (table n E r).agent.kernel (firstEnd ends)
      (secondEnd ends) (roleName n E) r (2 + 2 * r + M ^ r) (Ready n E r) (Fits n E r) where
  steps := by
    rintro t lt h k ⟨a, b, c, runs, replay⟩
    have first : ¬ 2 + 2 * r ≤ 2 + 2 * t := by omega
    have second : ¬ 2 + 2 * r ≤ 2 + 2 * t + 1 := by omega
    constructor
    · intro s
      rw [(runs s).2.2.kernel_eq, (runs s).1, stage_query lt, ite_eq_right first,
        ite_eq_right first, row_vertex pos ends]
      cases s <;> rfl
    · obtain ⟨w, st⟩ := replay.2.2.2
      rw [st.kernel_eq, replay.1, stage_query lt, ite_eq_right first, ite_eq_right first]
      exact row_test pos one_ne_zero
    · intro s v
      rw [((runs s).query lt v).kernel_eq, List.length_append, List.length_singleton,
        (runs s).1, stage_answer lt, ite_eq_right second, ite_eq_right second]
      exact row_colour pos _
    · intro i
      rw [(replay.query lt i).kernel_eq, List.length_append, List.length_singleton,
        replay.1, stage_answer lt, ite_eq_right second, ite_eq_right second]
      exact row_colours pos one_ne_zero i.2 (by
        obtain ⟨e, _ | _⟩ := i <;> simp [Nat.add_mod])
  len := by
    rintro t lt h k ⟨a, b, c, runs, replay⟩
    exact ⟨fun s => by rw [(runs s).1]; omega, by rw [replay.1]; omega⟩
  keep := by
    rintro t lt h k ⟨a, b, c, runs, replay⟩ v x i y
    have new := fun s => (runs s).step lt (v s) (x s)
    have new' := replay.step lt ends i y.1
    refine ⟨⟨_, _, _, new, new'⟩, fun ok => ?_⟩
    have agrees := (fit_iff (h := fun s => h s ++ [roleName n E (.vertex (v s))] ++
      [roleName n E (.colour (x s))]) (a := fun s => M * a s + claimNumber s (v s) (x s))
      new new').mp ok
    have split := fun s => unpack_claim (u := placeVertex (firstEnd ends) (secondEnd ends) i)
      (y := y.1) (s := s) (v := v s) (x := x s) (E := E) (agrees s)
    exact ⟨(fit_iff runs replay).mpr fun s => (split s).1, fun s => (split s).2⟩

end WhichStep.Replay.Amplify
