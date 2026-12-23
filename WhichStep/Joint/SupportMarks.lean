module

public import WhichStep.Joint.HonestUpper
public import WhichStep.Joint.SupportMarksStatement

/-! # The marks read only the support

Both tests ask at each history which tokens are allowed. Two kernels with the same possible tokens
allow the same ones.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability

/-- The marks agree for kernels with the same possible tokens. -/
theorem support_only : SupportOnly := by
  intro V T K K' s g D same n h k
  have eq : Allowed K s = Allowed K' s :=
    funext fun h => funext fun a => propext (and_congr_left' (same h a))
  unfold Force Can
  rw [eq]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- One impossible token that becomes rare removes the mark `Force` and adds the mark `Can`. -/
theorem rare_token : RareToken := by
  unfold RareToken
  intro g K s
  have rows {e : ℝ} (low : 0 ≤ e) (high : e ≤ 1) : IsRowStochastic (K e) := by
    intro h
    refine ⟨fun b => ?_, ?_⟩
    · by_cases eq : h = [true] <;> cases b <;> simp [K, eq, low, high]
    · by_cases eq : h = [true] <;> simp [K, eq]
  have start (x : Fin 2 → Bool) : before [] x 0 = [] := before_zero [] x
  have next (x : Fin 2 → Bool) : before [] x 1 = [x 0] := by simp [before]
  have hs (e : ℝ) : Observed (K e) s := by
    intro i
    fin_cases i
    · change 0 < K e (before [] s 0) false
      rw [start]
      simp [K]
    · change 0 < K e (before [] s 1) false
      rw [next]
      simp [K, s]
  have fail : g (List.ofFn s) = false := by decide
  have test {e : ℝ} (low : 0 ≤ e) (high : e ≤ 1) := sure_pass (rows low high) (hs e) fail {0}
  have reach {e : ℝ} (low : 0 ≤ e) (high : e ≤ 1) :=
    can_route (C := {0}) (rows low high) (hs e) fail
  simp only [Finset.card_singleton] at test reach
  have wins {x : Fin 2 → Bool} (win : g (List.ofFn x) = true) : x 0 = true ∧ x 1 = true := by
    simpa [g, List.ofFn_succ] using win
  refine ⟨?_, ?_, fun e pos small => ⟨fun force => ?_, ?_⟩⟩
  · rw [← test le_rfl zero_le_one, sure_iff (rows le_rfl zero_le_one)]
    intro u valid
    refine (pass_iff valid fail {0}).mpr ⟨fun _ => true, by decide, fun i => ?_⟩
    fin_cases i
    · exact .inl (by decide)
    · right; right
      change true = u (before [] (fun _ : Fin 2 => true) 1)
      rw [next]
      have pos := (valid.1 [true] (by decide)).1
      cases answer : u [true] with
      | true => rfl
      | false =>
        rw [answer] at pos
        simp [K] at pos
  · rw [reach zero_le_one le_rfl]
    rintro ⟨x, win, walk⟩
    obtain ⟨one, two⟩ := wins win
    rcases walk 1 with mem | same | ⟨pos, -⟩
    · exact absurd mem (by decide)
    · exact absurd (two.symm.trans same) (by decide)
    · rw [next, one, two] at pos
      simp [K] at pos
  · rw [← test pos.le small.le, sure_iff (rows pos.le small.le)] at force
    have valid : Legal (K e) s fun _ => false := by
      refine ⟨fun h _ => ⟨?_, fun _ _ => rfl⟩, fun _ _ => rfl⟩
      by_cases eq : h = [true] <;> simp [K, eq, pos]
    obtain ⟨x, win, walk⟩ := (pass_iff valid fail {0}).mp (force _ valid)
    have low : x 1 = false := by
      rcases walk 1 with mem | same | same
      · exact absurd mem (by decide)
      · exact same
      · exact same
    exact absurd ((wins win).2.symm.trans low) (by decide)
  · rw [reach pos.le small.le]
    refine ⟨fun _ => true, by decide, fun i => ?_⟩
    fin_cases i
    · exact .inl (by decide)
    · right; right
      change 0 < K e (before [] (fun _ : Fin 2 => true) 1) true ∧
        before [] (fun _ : Fin 2 => true) 1 ≠ before [] s 1
      rw [next, next]
      exact ⟨by simpa [K] using small, by simp [s]⟩

/-- A rule that reads only the row answers equal rows alike, and other samplers need not. -/
theorem equal_rows : EqualRows := by
  constructor
  · intro V Ω _ T K F w h h' len row
    unfold response
    simp only [row, len]
  · have rows : IsRowStochastic (fun _ _ => 1 / 2 : TokenKernel Bool) :=
      fun _ => ⟨fun _ => by norm_num, by simp⟩
    refine (possible_iff rows _ _).mpr ⟨fun h => decide (h = [true]), ⟨fun h _ =>
      ⟨by norm_num, fun i eq => ?_⟩, fun h long => ?_⟩, by decide⟩
    · refine decide_eq_false fun one => ?_
      have bit : ([true] : List Bool) = before [] (fun _ : Fin 2 => false) i := one.symm.trans eq
      fin_cases i
      · rw [show before [] (fun _ : Fin 2 => false) ⟨0, _⟩ = [] from before_zero [] _] at bit
        cases bit
      · simp [before] at bit
    · refine decide_eq_false fun one => ?_
      rw [one] at long
      exact absurd long (by decide)

end WhichStep.Joint
