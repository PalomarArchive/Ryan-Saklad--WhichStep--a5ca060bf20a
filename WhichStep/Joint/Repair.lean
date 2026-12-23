module

public import WhichStep.Joint.Lists
public import WhichStep.Joint.RepairPath

/-! # Universal and possible tests for repairs with no holds -/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability

variable {V : Type} {T : ℕ} {s : Fin T → V} {D : Finset (Fin T)} {g : List V → Bool}
  {K : TokenKernel V}

/-- Relate two choices of natural transitions by backward induction. -/
theorem repair_compare (Q R : List V → (V → Prop) → Prop)
    (next : ∀ (h : List V) (n : ℕ), h.length + (n+1) = T →
      (∀ a, repairTest Q g D n (h ++ [a]) → repairTest R g D n (h ++ [a])) →
      Q h (fun a => repairTest Q g D n (h ++ [a])) →
      R h (fun a => repairTest R g D n (h ++ [a])))
    {n : ℕ} {h : List V} (len : h.length + n = T) :
    repairTest Q g D n h → repairTest R g D n h := by
  induction n generalizing h with
  | zero => exact id
  | succ n ih =>
    simp only [repairTest]
    rintro ⟨i, hi, win⟩
    refine ⟨i, hi, ?_⟩
    have step (a : V) : (h ++ [a]).length + n = T := by simp; omega
    rcases win with ⟨paid, a, edit⟩ | free
    · exact .inl ⟨paid, a, ih (step _) edit⟩
    · exact .inr (next h n len (fun _ => ih (step _)) free)

variable [Inhabited V]

/-- Choose a favorable answer at each history if any one is possible.
This serves both the favorable and the adverse natural-response games. -/
theorem choose_rows [Fintype V] (hK : IsRowStochastic K) (hs : Observed K s)
    (P : ℕ → List V → Prop) :
    ∃ v, Legal K s v ∧ ∀ (h : List V) (n : ℕ), h.length + (n+1) = T →
      (∃ a, Allowed K s h a ∧ P n (h ++ [a])) → P n (h ++ [v h]) := by
  classical
  have pick (h : List V) : ∃ a, Allowed K s h a ∧
      ((∃ b, Allowed K s h b ∧ P (T - (h.length + 1)) (h ++ [b])) →
        P (T - (h.length + 1)) (h ++ [a])) := by
    by_cases yes : ∃ b, Allowed K s h b ∧ P (T - (h.length + 1)) (h ++ [b])
    · obtain ⟨a, ok, good⟩ := yes
      exact ⟨a, ok, fun _ => good⟩
    · obtain ⟨a, ok⟩ := exists_allowed hK hs h
      exact ⟨a, ok, fun h => (yes h).elim⟩
  choose answer law best using pick
  let v (h : List V) := if h.length < T then answer h else default
  refine ⟨v, ⟨fun h lt => ?_, fun h ge => ite_eq_right (not_lt.mpr ge)⟩, ?_⟩
  · simpa only [v, ite_eq_left lt] using law h
  · intro h n len
    have pref : v h = answer h := ite_eq_left (by omega)
    rw [pref]
    simpa only [show T - (h.length + 1) = n from by omega] using best h

/-- A single table witnesses a loss of the universal repair test. -/
theorem repair_required [Fintype V] (hK : IsRowStochastic K) (hs : Observed K s) :
    (∀ v, Legal K s v → tableRepair v g D T []) ↔ requiredRepair K s g D T [] := by
  constructor
  · intro all
    obtain ⟨v, ok, lose⟩ := choose_rows hK hs (fun n h => ¬ requiredRepair K s g D n h)
    refine repair_compare _ _ ?_ (Nat.zero_add _) (all v ok)
    intro h n len ih win a ha
    by_contra no
    exact lose h n len ⟨a, ha, no⟩ (ih _ win)
  · intro force v ok
    refine repair_compare _ _ ?_ (Nat.zero_add _) force
    intro h n len ih win
    exact ih _ (win (v h) (ok.1 _ (by omega)))

/-- A single table witnesses a possible repair. -/
theorem repair_possible [Fintype V] (hK : IsRowStochastic K) (hs : Observed K s) :
    (∃ v, Legal K s v ∧ tableRepair v g D T []) ↔ possibleRepair K s g D T [] := by
  constructor
  · rintro ⟨v, ok, win⟩
    refine repair_compare _ _ ?_ (Nat.zero_add _) win
    intro h n len ih branch
    exact ⟨_, ok.1 h (by omega), ih _ branch⟩
  · intro win
    obtain ⟨v, ok, help⟩ := choose_rows hK hs (possibleRepair K s g D)
    refine ⟨v, ok, repair_compare _ _ ?_ (Nat.zero_add _) win⟩
    intro h n len ih branch
    exact ih _ (help h n len branch)

/-- The support tests classify both repair quantifiers. -/
theorem group_repair_test : GroupRepairTest := by
  intro V _ _ T K hK s hs g fail D
  rw [sure_iff hK, possible_iff hK, ← repair_required hK hs, ← repair_possible hK hs]
  have eq (v : List V → V) (ok : Legal K s v) := canChange_iff_repair ok fail D
  exact ⟨forall_congr' fun v => forall_congr' (eq v),
    exists_congr fun v => and_congr_right (eq v)⟩

end WhichStep.Joint
