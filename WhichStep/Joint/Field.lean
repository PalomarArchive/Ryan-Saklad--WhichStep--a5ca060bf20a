module

public import WhichStep.Joint.FieldRestore
public import WhichStep.Joint.FieldSingleton

/-! # Every successful contingency includes one of the listed steps -/

@[expose] public section

namespace WhichStep.Joint.Field

open Structural Basic.Sequence

variable {V : Type} {T : ℕ} {K : TokenKernel V} {g : List V → Bool}
    {s : Fin T → V} {u : List V → V} {B : Finset (Fin T)}

local notation "N" => build s g u B

variable [Inhabited V]

theorem required (valid : Legal K s u) (fail : g (List.ofFn s) = false)
    (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g))
    {C : Index T → Prop} (out : ¬ C result) {w : Act (Values T V)}
    (cont : Contingency N u C result w) (full : Prop) (same : full → Repeats s u)
    (safe : ∀ i, (N).solve u (restore s g u B C w full i) result = (N).actual u result) :
    ∃ i ∈ B, C (step i) := by
  have failure : (N).actual u result = false := (recorded_result ref valid).trans fail
  obtain ⟨c, change⟩ := cont.changes
  let d := setGroup C c w
  have untouched := cont.others _ (.inr rfl)
  have free : d result = none := (ite_eq_right out).trans untouched
  have win : (N).solve u d result = true := Bool.eq_true_of_not_eq_false
    (fun h => change (h.trans failure.symm))
  obtain ⟨⟨i, mem, altered, edited⟩, low_before⟩ := (result_iff free).mp win
  refine ⟨i, mem, ?_⟩
  by_contra outside
  have set : d (step i) = w (step i) := ite_eq_right outside
  cases hw : w (step i) with
  | none =>
    apply edited
    have eq := step_eq (s := s) (g := g) (u := u) (B := B) u d i
    rw [set, hw] at eq
    exact eq
  | some a =>
    let r := restore s g u B C w full i
    have open_result : r result = none := reset_free out untouched
      (show ¬ (fun k => k = flag) (result (T := T)) by intro h; cases h)
    have value : transcript N u r i = a := (N).solve_set (d := r) (i := step i)
      (reset_set outside hw (.inr (.inl rfl)))
    have ne : a ≠ s i := fun eq => altered (((N).solve_set (set.trans hw)).trans eq)
    have after : (N).solve u r result = true := by
      refine (result_iff open_result).mpr ⟨⟨i, mem, ?_, ?_⟩, low valid ref low_before⟩
      · exact fun eq => ne (value.symm.trans eq)
      · rw [natural valid ref same, value]
        exact ne
    exact Bool.false_ne_true (((safe i).trans failure).symm.trans after)

theorem only [Nontrivial V] (valid : Legal K s u) (fail : g (List.ofFn s) = false)
    (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g))
    (v : Version) (same : v = .original → Repeats s u) :
    OnlySingletons N u B v := by
  intro C
  constructor
  · intro cause
    have need : ∃ i ∈ B, C (step i) := by
      have updated (p : Version.updated.Passes N u C result) : ∃ i ∈ B, C (step i) := by
        obtain ⟨w, cont, safe⟩ := p
        exact required valid fail ref cause.1 cont False False.elim (fun i => safe _ _)
      cases v with
      | modified => exact updated (updated_of_modified cause.2.1)
      | updated => exact updated cause.2.1
      | original =>
        obtain ⟨w, cont⟩ := cause.2.1
        refine required valid fail ref cause.1 cont True (fun _ => same rfl) (fun i => ?_)
        have eq : keep True i = fun _ => True := by funext; simp [keep]
        rw [restore, eq]
        exact cont.safe _
    obtain ⟨i, mem, h⟩ := need
    exact ⟨i, mem, cause.alone h (v.of_modified (singleton valid fail ref mem))⟩
  · rintro ⟨i, mem, rfl⟩
    exact (Version.single (by intro eq; cases eq)).mpr
      (v.of_modified (singleton valid fail ref mem))

end WhichStep.Joint.Field

namespace WhichStep.Joint

/-- The same single Boolean field implements each required version, including
the exclusion of mixed causes involving the new field. -/
theorem one_field : OneField := by
  intro V _ _ T s K u valid g fail B closed
  have ref := Field.refines valid fail closed
  exact ⟨ref, Field.only valid fail ref .modified (by intro h; cases h),
    Field.only valid fail ref .updated (by intro h; cases h),
    fun rep => Field.only valid fail ref .original (fun _ => rep)⟩

end WhichStep.Joint
