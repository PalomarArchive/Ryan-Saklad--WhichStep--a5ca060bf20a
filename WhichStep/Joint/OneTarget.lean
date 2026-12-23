module

public import WhichStep.Joint.HonestUpper
public import WhichStep.Joint.OneTargetStatement

/-! # One added bit per differing step

Before each step outside the group at which the target differs from the record, add a bit that says
whether the history differs from the record. The bit is zero in the actual run. If it is held at
zero after the history of the target, the step gives its target token, provided that this history
differs from the record and the token is possible.
-/

@[expose] public section

namespace WhichStep.Joint.OneTarget

open Structural Basic.Sequence
open Replay (length_before_nil)
open Classical

noncomputable section

variable {V : Type} {T : ℕ} {K : TokenKernel V} {g : List V → Bool} {s x : Fin T → V}
  {D : Finset (Fin T)} {u : List V → V}

/-- The steps, the outcome and the added bits. -/
abbrev Index (s x : Fin T → V) (D : Finset (Fin T)) := Option (Fin T) ⊕ Helped s x D

/-- The values: tokens for the steps and bits for the outcome and the added variables. -/
abbrev Values (s x : Fin T → V) (D : Finset (Fin T)) : Index s x D → Type :=
  Sum.elim (Value V) (fun _ => Bool)

/-- Each added bit comes directly before its step. -/
def level : Index s x D → ℕ
  | .inl none => 2 * T
  | .inl (some j) => 2 * j.val + 1
  | .inr a => 2 * a.1.val

/-- The answer of step `j` after the history `h`. It is the target token if this token is asked for
and possible, `h` is the history of the target and `h` differs from the record. Otherwise it is the
answer `a`. -/
def answer (K : TokenKernel V) (s x : Fin T → V) (j : Fin T) (h : List V) (asked : Prop)
    (a : V) : V :=
  if asked ∧ h = before [] x j ∧ h ≠ before [] s j ∧ 0 < K h (x j) then x j else a

/-- A step that would give a possible token still does. -/
theorem answer_possible {j : Fin T} {h : List V} {asked : Prop} {a : V} (ok : 0 < K h a) :
    0 < K h (answer K s x j h asked a) := by
  unfold answer
  split
  · rename_i hit
    exact hit.2.2.2
  · exact ok

/-- The model with the added bits. -/
def build (K : TokenKernel V) (g : List V → Bool) (s x : Fin T → V) (D : Finset (Fin T)) :
    Model (List V → V) (Index s x D) (Values s x D) where
  rank := level
  eqn u
    | .inl none => fun z => g (List.ofFn fun j : Fin T =>
        z (.inl (some j)) (by simp only [level]; omega))
    | .inl (some j) => fun z =>
        let h : List V := List.ofFn fun k : Fin j.val =>
          z (.inl (some ⟨k.val, k.isLt.trans j.isLt⟩)) (by simp only [level]; omega)
        answer K s x j h (∃ out : j ∉ D ∧ x j ≠ s j,
          (z (.inr ⟨j, out⟩) (by simp only [level]; omega) : Bool) = false) (u h)
    | .inr a => fun z =>
        let h : List V := List.ofFn fun k : Fin a.1.val =>
          z (.inl (some ⟨k.val, k.isLt.trans a.1.isLt⟩)) (by simp only [level]; omega)
        decide (h ≠ before [] s a.1)

variable {d : Act (Values s x D)}

/-- A free added bit says whether the history differs from the record. -/
theorem bit_free {a : Helped s x D} (free : d (.inr a) = none) :
    (build K g s x D).solve u d (.inr a) =
      decide (before [] (transcript (build K g s x D) u d) a.1 ≠ before [] s a.1) := by
  rw [Model.solve_free _ free, ← prior_history (transcript _ _ _)]
  rfl

/-- The value of a step under any intervention. -/
theorem step (d : Act (Values s x D)) (j : Fin T) :
    (build K g s x D).solve u d (.inl (some j)) =
      (d (.inl (some j))).getD (answer K s x j
        (before [] (transcript (build K g s x D) u d) j)
        (∃ out : j ∉ D ∧ x j ≠ s j, (build K g s x D).solve u d (.inr ⟨j, out⟩) = false)
        (u (before [] (transcript (build K g s x D) u d) j))) := by
  erw [Model.solve, ← prior_history]
  rfl

/-- Every intervention, also one on the added bits, keeps the promise about the grader. -/
theorem honest (K : TokenKernel V) (g : List V → Bool) (s x : Fin T → V) (D : Finset (Fin T)) :
    Honest K g (build K g s x D) := by
  intro u ok d
  constructor
  · intro free
    rw [Model.solve_free _ free]
    rfl
  intro j free
  have eq := step (K := K) (g := g) (s := s) (x := x) (D := D) (u := u) d j
  rw [free] at eq
  change 0 < K _ ((build K g s x D).solve u d (.inl (some j)))
  rw [eq]
  exact answer_possible (ok _ ((length_before_nil
    (transcript (build K g s x D) u d) j).trans_lt j.isLt))

/-- With the added bits free no request is made, so all predictions about the steps are kept. -/
theorem refines (K : TokenKernel V) (g : List V → Bool) (s x : Fin T → V) (D : Finset (Fin T)) :
    Refines (Sum.inl (α := Option (Fin T))) (build K g s x D) (model T g) := by
  intro u d E lift i
  have free (a : Helped s x D) : E (.inr a) = none := lift.2 _ (by intro k eq; cases eq)
  have same : (fun i => (build K g s x D).solve u E (.inl i)) =
      (model T g).solve u (fun j => E (.inl j)) := by
    apply Model.solve_unique
    rintro (_ | j)
    · rw [Model.solve]
      rfl
    rw [step]
    have quiet : answer K s x j (before [] (transcript (build K g s x D) u E) j)
        (∃ out : j ∉ D ∧ x j ≠ s j, (build K g s x D).solve u E (.inr ⟨j, out⟩) = false)
        (u (before [] (transcript (build K g s x D) u E) j)) =
        u (before [] (transcript (build K g s x D) u E) j) := by
      refine ite_eq_right ?_
      rintro ⟨⟨out, low⟩, -, off, -⟩
      rw [bit_free (free _)] at low
      exact of_decide_eq_false low off
    erw [quiet, ← prior_history]
    rfl
  rw [show (fun j => E (.inl j)) = d from funext lift.1] at same
  exact congrFun same i

/-- Change the steps of the group to the target, hold the steps at which the target agrees with the
record, and hold every added bit at zero. -/
def edit (s x : Fin T → V) (D : Finset (Fin T)) : Act (Values s x D)
  | .inl none => none
  | .inl (some i) => if i ∈ D ∨ x i = s i then some (x i) else none
  | .inr _ => some false

/-- The edit produces the target transcript. -/
theorem replay (path : ∀ i, i ∈ D ∨ x i = s i ∨
      (0 < K (before [] x i) (x i) ∧ before [] x i ≠ before [] s i)) (i : Fin T) :
    transcript (build K g s x D) u (edit s x D) i = x i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases take : i ∈ D ∨ x i = s i
    · exact Model.solve_set _ (show edit s x D (.inl (some i)) = some (x i) from ite_eq_left take)
    have out : i ∉ D ∧ x i ≠ s i := not_or.mp take
    have start : before [] (transcript (build K g s x D) u (edit s x D)) i = before [] x i :=
      before_congr [] _ _ i ih
    have asked := ((path i).resolve_left out.1).resolve_left out.2
    rw [← start] at asked
    refine (step (K := K) (g := g) (u := u) (edit s x D) i).trans ?_
    rw [show edit s x D (.inl (some i)) = none from ite_eq_right take]
    exact ite_eq_left ⟨⟨out, Model.solve_set _ rfl⟩, start, asked.2, asked.1⟩

variable [Inhabited V]

/-- With the added bits the group passes at every table that is compatible with the record. -/
theorem passes (valid : Legal K s u) (fail : g (List.ofFn s) = false)
    (win : g (List.ofFn x) = true) (path : ∀ i, i ∈ D ∨ x i = s i ∨
      (0 < K (before [] x i) (x i) ∧ before [] x i ≠ before [] s i)) :
    PassIn (build K g s x D) D u := by
  have ref := refines K g s x D
  refine ⟨edit s x D, ?_, ?_⟩
  · rintro ((_ | i) | a)
    · exact .inr (.inl rfl)
    · by_cases mem : i ∈ D
      · exact .inl ⟨some i, mem, rfl⟩
      by_cases held : x i = s i
      · refine .inr (.inr ?_)
        rw [recorded_step ref valid i, ← held]
        exact ite_eq_left (.inr held)
      · exact .inr (.inl (ite_eq_right (not_or.mpr ⟨mem, held⟩)))
    · refine .inr (.inr (congrArg some ?_))
      have fact : transcript (build K g s x D) u (fun _ => none) = s :=
        funext fun j => recorded_step ref valid j
      unfold Model.actual
      rw [bit_free rfl, fact]
      exact (decide_eq_false fun ne => ne rfl).symm
  · change (build K g s x D).solve u (edit s x D) (.inl none) ≠
      (build K g s x D).actual u (.inl none)
    have grade : (build K g s x D).solve u (edit s x D) (.inl none) =
        g (List.ofFn (transcript (build K g s x D) u (edit s x D))) := by
      rw [Model.solve_free _ rfl]
      rfl
    rw [grade, funext (replay (K := K) (g := g) (u := u) path), win,
      recorded_result ref valid, fail]
    exact Bool.false_ne_true.symm

end

end WhichStep.Joint.OneTarget

namespace WhichStep.Joint

/-- One bit for each differing step suffices for a single target transcript. -/
theorem one_target : OneTarget := by
  classical
  intro V _ _ _ T K hK s hs g fail D Target
  refine ⟨can_route hK hs fail, fun x target => ⟨?_, ?_⟩⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    calc _ ≤ (Dᶜ).card := Finset.card_le_card fun i hi =>
          Finset.mem_compl.mpr (Finset.mem_filter.mp hi).2.1
      _ = T - D.card := by rw [Finset.card_compl, Fintype.card_fin]
  · exact ⟨_, OneTarget.refines K g s x D, OneTarget.honest K g s x D,
      fun u valid => OneTarget.passes valid fail target.1 target.2⟩

end WhichStep.Joint
