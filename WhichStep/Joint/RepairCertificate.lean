module

public import WhichStep.Joint.HonestSingles
public import WhichStep.Joint.RepairCertificateStatement

/-! # A verified repair with a certain continuation settles the verdict

At every table that is compatible with the record, a token of probability one is the answer. So the
repaired transcript is a path on which only steps of the group are edited, and the group passes at
every such table.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability
open Replay Structural

/-- If one token has probability one, then no other token is possible. -/
theorem eq_of_certain {V : Type} [Fintype V] {p : V → ℝ} (law : IsProbVec p) {a b : V}
    (one : p a = 1) (pos : 0 < p b) : b = a := by
  classical
  by_contra ne
  have pair := law.sum_le_one {a, b}
  rw [Finset.sum_pair (Ne.symm ne), one] at pair
  linarith

/-- One successful transcript with a certain continuation certifies the group of its edited steps
for every sampler, refinement and definition. -/
theorem repair_certificate : RepairCertificate := by
  intro V _ _ _ T K hK s hs g fail D x win certain v ν W N ref
  have pass (u : List V → V) (valid : Legal K s u) : Pass g D u := by
    refine (pass_iff valid fail D).mpr ⟨x, win, fun i => ?_⟩
    by_cases mem : i ∈ D
    · exact .inl mem
    refine .inr ((certain i mem).imp_right fun one => ?_)
    have short : (before [] x i).length < T := (length_before_nil x i).trans_lt i.isLt
    exact (eq_of_certain (hK _) one (valid.1 _ short).1).symm
  constructor
  · rw [sure_iff hK]
    intro u valid
    obtain ⟨j, mem, blamed⟩ := someone_blamed (W := Sum.elim (Value V) W)
      (e := Sum.inl (α := Option (Fin T))) inl_inj N (model T g) ref (model_total g) v u
      (y := none) (G := group D) (fun k => k) (pass u valid)
    cases j with
    | none => exact mem.elim
    | some j => exact ⟨j, mem, blamed⟩
  · rintro i rfl
    rw [sure_iff hK]
    intro u valid
    have cause := ((fixed_true v g {i} u).mpr ⟨Finset.card_singleton i, pass u valid⟩
      ν W N ref).mpr rfl
    rwa [old_group_singleton] at cause

end WhichStep.Joint
