module

public import WhichStep.Joint.Budget
public import WhichStep.Joint.ViewStatement

/-! # When histories can be merged into states -/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Replay

variable {V : Type} {T : ℕ} {K : TokenKernel V} {s : Fin T → V}
  {g : List V → Bool} {C : Finset (Fin T)} {u : List V → V} {q : View K}

namespace View

variable {n k : ℕ} {h d : List V} {a : V}

theorem compatible (eq : q.rep h = q.rep d) :
    q.permitted s h a ↔ q.permitted s d a := by
  have same := (q.law h).symm.trans ((congrArg K eq).trans (q.law d))
  simp only [permitted, same, eq]

theorem exists_permitted [Fintype V] (q : View K) (hK : IsRowStochastic K)
    (hs : Observed K s) (h : List V) : ∃ a, q.permitted s h a := by
  by_cases hit : ∃ i, q.rep h = q.rep (before [] s i)
  · obtain ⟨i, hi⟩ := hit
    apply Exists.intro (s i)
    apply (compatible hi).mpr
    refine ⟨hs i, fun j hj => congrArg s (Fin.ext ?_)⟩
    simpa only [len, length_before_nil] using congrArg List.length hj
  · obtain ⟨b, hb⟩ := (hK h).exists_pos
    exact ⟨b, hb, fun i e => (hit ⟨i, e⟩).elim⟩

theorem state {Q : List V → (V → Prop) → Prop} (good : q.sufficient T g)
    (natural : ∀ {x y}, q.rep x = q.rep y → Q x = Q y)
    (len : h.length + n = T) (eq : q.rep h = q.rep d) :
    backward Q s g C n h k ↔ backward Q s g C n d k := by
  induction n generalizing h d k with
  | zero =>
    rw [Nat.add_zero] at len
    have same : d.length = h.length := by simpa only [q.len] using congrArg List.length eq.symm
    rw [backward, backward, ← good.1 h len, ← good.1 d (same.trans len), eq]
  | succ n ih =>
    have same : h.length = d.length := by simpa only [q.len] using congrArg List.length eq
    have each (a : V) (j : ℕ) : backward Q s g C n (h ++ [a]) j ↔
        backward Q s g C n (d ++ [a]) j := by
      apply ih (by simp; omega)
      rw [← good.2 h a (by omega), ← good.2 d a (by omega), eq]
    rw [backward, backward, natural eq]
    simp only [same, each]

theorem same (good : q.sufficient T g) (len : h.length + n = T)
    (eq : q.rep h = q.rep d) :
    (q.force s g C n h k ↔ q.force s g C n d k) ∧
    (q.can s g C n h k ↔ q.can s g C n d k) := by
  constructor <;> apply state good _ len eq
  · intro x y e
    funext P
    simp only [compatible e]
  · intro x y e
    funext P
    simp only [compatible e]

variable [Inhabited V]

theorem valid_row (law : Legal K s u) (tied : q.respects u)
    (lt : h.length < T) : q.permitted s h (u h) := by
  refine ⟨(law.1 h lt).1, fun i e => ?_⟩
  rw [← tied h, e, tied, law.factual]

/-- Extend a choice per representative to a single table obeying every tie. -/
theorem from_states (answer : List V → V) (valid : ∀ h, q.permitted s h (answer h)) :
    ∃ u, Legal K s u ∧ q.respects u ∧ ∀ h : List V, h.length < T → u h = answer (q.rep h) := by
  let u (h : List V) := if h.length < T then answer (q.rep h) else default
  refine ⟨u, ⟨?_, fun h le => ite_eq_right (not_lt.mpr le)⟩,
    fun h => by simp [u, q.len, q.fixed], fun h lt => ite_eq_left lt⟩
  intro h lt
  have ok := (compatible (q.fixed h)).mp (valid (q.rep h))
  rw [show u h = answer (q.rep h) from ite_eq_left lt]
  exact ⟨ok.1, fun i hi => ok.2 i (congrArg q.rep hi)⟩

theorem between (law : Legal K s u) (tied : q.respects u) :
    (q.force s g C T [] k → Play u s g C T [] k) ∧
    (Play u s g C T [] k → q.can s g C T [] k) := by
  constructor
  · apply compare_games _ _ _ _ _ k _ (Nat.zero_add _) le_rfl
    exact fun h _ _ len _ ih win => ih _ (win (u h) (valid_row law tied (by omega)))
  · apply compare_games _ _ _ _ _ k _ (Nat.zero_add _) le_rfl
    exact fun h _ _ len _ ih win => ⟨_, valid_row law tied (by omega), ih _ win⟩

end View

end WhichStep.Joint
