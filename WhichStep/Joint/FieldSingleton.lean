module

public import WhichStep.Joint.FieldModel

/-! # A successful one-step intervention for each listed step -/

@[expose] public section

namespace WhichStep.Joint.Field

open Structural Basic.Sequence

variable {V : Type} {T : ℕ} {K : TokenKernel V} {g : List V → Bool}
    {s : Fin T → V} {u : List V → V} {B : Finset (Fin T)}

local notation "N" => build s g u B

theorem singleton [Inhabited V] [Nontrivial V] (valid : Legal K s u)
    (fail : g (List.ofFn s) = false)
    (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g))
    {i : Fin T} (mem : i ∈ B) :
    Version.modified.Passes N u (fun k => k = step i) result := by
  obtain ⟨a, diff⟩ := exists_ne (s i)
  let x : Fin T → V := fun j => if j = i then a else s j
  let d : Act (Values T V)
    | .inl (some j) => some (x j)
    | .inr _ => some false
    | .inl none => none
  have tr : transcript N u d = x := by
    funext j
    exact (N).solve_set (d := d) (i := step j) rfl
  have history : before [] x i = before [] s i := by
    rw [← prior_history, ← prior_history]
    apply congrArg List.ofFn
    funext j
    exact ite_eq_right (fun eq => j.isLt.ne (congrArg Fin.val eq))
  refine ⟨d, ?_, ?_⟩
  · rintro ((_ | j) | _)
    · exact .inr (.inl rfl)
    · by_cases ji : j = i
      · exact .inl (congrArg step ji)
      · right; right
        exact congrArg some ((show x j = s j from ite_eq_right ji).trans
          (recorded_step ref valid j).symm)
    · exact .inr (.inr (congrArg some (recorded_flag valid ref).symm))
  · change (N).solve u d result ≠ (N).actual u (.inl none)
    rw [recorded_result ref valid, fail]
    apply Bool.ne_false_iff.mpr
    apply (result_iff (d := d) rfl).mpr
    rw [tr]
    refine ⟨⟨i, mem, ?_, ?_⟩, (N).solve_set (d := d) (i := flag) rfl⟩
    · simpa [x] using diff
    · rw [history, valid.factual]
      simpa [x] using diff

end WhichStep.Joint.Field
