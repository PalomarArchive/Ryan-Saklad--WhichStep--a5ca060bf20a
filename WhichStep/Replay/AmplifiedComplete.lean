module

public import WhichStep.Replay.AmplifiedCoinsMatch
public import WhichStep.Replay.RescueIncompatibleKernel

/-! # A proper colouring allows zero rescue through every repetition

The role bit is selected once, before all tests. In each round the two sides read the same test
and the same permutation. Thus the code of the run keeps matching the corresponding code of the
replay. The final coin of the run is necessarily one of the replay's coins.
-/

@[expose] public section

namespace WhichStep.Replay.Amplify

open MeasureTheory

variable {n r : ℕ} {E : List (ℕ × ℕ)}

section Matched

variable [Nonempty (Fin E.length)]
  (ends : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (χ : ℕ → Fin 3)
  (ψ : ∀ i : Fin E.length × Bool, AllowedColours 3 i.2)
  {t a b c : ℕ} {s : Bool} {h k : List (Fin (roleTable n E).tokens)}

private theorem run_vertex (sh : Run n E r t s h a) (lt : t < r)
    (z : RoleNoise 3 (Fin E.length)) :
    sampler r ends χ ψ h z =
      roleName n E (.vertex (placeVertex (firstEnd ends) (secondEnd ends) z.2.1 s)) := by
  rw [sh.2.2.sampler_eq ends χ ψ, sh.1, stage_query lt, ite_eq_right (by omega),
    ite_eq_right (by omega)]
  cases s <;> rfl

private theorem replay_test (sk : Replay n E r t k b c) (lt : t < r)
    (z : RoleNoise 3 (Fin E.length)) :
    sampler r ends χ ψ k z = roleName n E (.test z.2.1) := by
  obtain ⟨w, st⟩ := sk.2.2.2
  rw [st.sampler_eq ends χ ψ, sk.1, stage_query lt, ite_eq_right (by omega),
    ite_eq_right (by omega)]
  rfl

private theorem run_colour (sh : Run n E r t s h a) (lt : t < r) (v : Fin n)
    (z : RoleNoise 3 (Fin E.length)) :
    sampler r ends χ ψ (h ++ [roleName n E (.vertex v)]) z =
      roleName n E (.colour (z.2.2 (χ v))) := by
  have half : (2 * (v : ℕ) + s.toNat) / 2 = v := by
    have := s.toNat_le
    omega
  rw [(sh.query lt v).sampler_eq ends χ ψ, List.length_append, List.length_singleton, sh.1,
    stage_answer lt, ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [roleAnswer, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left rfl, half]

private theorem replay_colours (sk : Replay n E r t k b c) (lt : t < r)
    (i : Fin E.length × Bool) (z : RoleNoise 3 (Fin E.length)) :
    sampler r ends χ ψ (k ++ [roleName n E (.test i)]) z =
      roleName n E (.colours (z.2.2 (ψ i).1.1, z.2.2 (ψ i).1.2)) := by
  rw [(sk.query lt i).sampler_eq ends χ ψ, List.length_append, List.length_singleton, sk.1,
    stage_answer lt, ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [roleAnswer, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right one_ne_zero, testOf_number]

variable [MeasurableSpace (RoleNoise 3 (Fin E.length))]
  [MeasurableSingletonClass (RoleNoise 3 (Fin E.length))]

/-- Starting from matched codes, all later rounds preserve the match for the chosen role.
This gives zero rescue even though the replay does not observe the role. -/
theorem matched_rounds
    (fit : ∀ i s, placeColour (ψ i).1 s = χ (placeVertex (firstEnd ends) (secondEnd ends) i s))
    (ht : t ≤ r) (sh : Run n E r t s h a) (sk : Replay n E r t k b c)
    (same : a = cond s c b) :
    pairMean (roleLaw 3 (Fin E.length)) (sampler r ends χ ψ)
      (rescues (table n E r).agent.outcome) (2 * (r - t) + roleSize n E ^ r) h k = 0 := by
  induction ht using Nat.decreasingInduction generalizing h k a b c with
  | self =>
    rw [Nat.sub_self, Nat.mul_zero, Nat.zero_add]
    apply tail_zero ends χ ψ sh sk
    cases s
    · exact Or.inl same
    · exact Or.inr same
  | of_succ t lt ih =>
    have fibres := fun h => measurableFibres_noise (sampler r ends χ ψ h)
    rw [show 2 * (r - t) + roleSize n E ^ r =
      2 * (r - (t + 1)) + roleSize n E ^ r + 1 + 1 by omega]
    refine pairMean_eq_zero_of_forall fibres fun z => ?_
    rw [run_vertex ends χ ψ sh lt, replay_test ends χ ψ sk lt]
    refine pairMean_eq_zero_of_forall fibres fun z' => ?_
    erw [run_colour ends χ ψ sh lt, replay_colours ends χ ψ sk lt]
    refine ih (sh.step lt _ _) (sk.step lt ends _ _) ?_
    rw [same, ← fit]
    cases s <;> rfl

end Matched

/-- A proper colouring admits a finite state-reading sampler that never rescues a failed run. -/
theorem zero_mem (r : ℕ) (ne : E ≠ []) (ends : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    (proper : ∃ χ : ℕ → Fin 3, ∀ e ∈ E, χ e.1 ≠ χ e.2) :
    0 ∈ (table n E r).rescuesByState (1 + 2 * r + roleSize n E ^ r)
      (fun _ : Fin (0 + 1) => recordedToken n E) (newToken n E) := by
  have pos := List.length_pos_iff.mpr ne
  have : Nonempty (Fin E.length) := ⟨⟨0, pos⟩⟩
  let _ : MeasurableSpace (RoleNoise 3 (Fin E.length)) := ⊤
  have : MeasurableSingletonClass (RoleNoise 3 (Fin E.length)) := ⟨fun _ => trivial⟩
  obtain ⟨χ, hχ⟩ := proper
  obtain ⟨ψ, fit⟩ := matching_tests ends hχ
  have left : List.ofFn (fun _ : Fin (0 + 1) => recordedToken n E) = [recordedToken n E] := by simp
  have right : List.ofFn (Function.update (fun _ : Fin (0 + 1) => recordedToken n E)
      (Fin.last 0) (newToken n E)) = [newToken n E] := by simp
  erw [StateTable.rescuesByState, left, right]
  refine ⟨RoleNoise 3 (Fin E.length), inferInstance, roleLaw 3 (Fin E.length),
    sampler r ends χ ψ, inferInstance, law r ends χ ψ _, reads r ends χ ψ, ?_⟩
  rw [show 1 + 2 * r + roleSize n E ^ r = 2 * (r - 0) + roleSize n E ^ r + 1 by omega]
  refine pairMean_eq_zero_of_forall (law r ends χ ψ 0).fibres fun z => ?_
  have early : ¬2 + 2 * r ≤ 1 := by omega
  erw [(recorded_start (n := n) (E := E) r).sampler_eq ends χ ψ,
    (new_start (n := n) r pos).sampler_eq ends χ ψ]
  simp only [List.length_singleton, stage_one, ite_eq_right early]
  exact matched_rounds ends χ ψ fit (Nat.zero_le r)
    (run_start r pos z.1) (replay_start r pos) (by cases z.1 <;> rfl)

end WhichStep.Replay.Amplify
