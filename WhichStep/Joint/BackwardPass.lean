module

public import WhichStep.Joint.NessGroupMaximum
public import WhichStep.Joint.Rates
public import WhichStep.Joint.SmallerPass

/-! # The backward pass gives the exact range of the probability that a group passes

The pass on all sets of histories is the case of `SmallerPass` in which no entry is left out
(`PrunedPass.smallPass`). The pass that drops no vertex is one of these (`prunedPass_passVectors`).
The calculation can be large: a row law has one entry for every complete row, and a vector has one
entry for every set of histories.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence
open Replay Structural

variable {V : Type} [Fintype V] {T : ℕ} {K : TokenKernel V} {s : Fin T → V} {g : List V → Bool}
  {D : Finset (Fin T)}

/-! ### The two passes -/

/-- Without left-out entries the two kinds of vertices agree. -/
theorem cutVertices_univ (r : Fin T) (S : Set (StartVector V (r + 1))) :
    cutVertices K s D r Set.univ S = updateVertices K s D r S := by
  have keep : (Set.univ : Set (Finset (Fin r → V))).indicator = (id : StartVector V r → _) :=
    funext fun v => Set.indicator_univ v
  rw [cutVertices, cutUpdates, updateVertices, keep, Set.image_id]

/-- A pass on all sets of histories leaves out no entry. -/
theorem PrunedPass.smallPass {W : (n : ℕ) → Set (StartVector V n)}
    (pass : PrunedPass K s g D W) : PrunedSmallPass K s g D (fun _ => Set.univ) W := by
  refine ⟨?_, fun r => ?_, fun r => ?_⟩
  · rw [Set.indicator_univ]
    exact pass.last
  · rw [cutVertices_univ]
    exact pass.kept r
  · rw [cutVertices_univ]
    exact pass.dropped r

/-- The pass starts with the grades. -/
theorem passVectors_last : passVectors K s g D T = {gradeVector g T} := by
  rw [passVectors, dite_eq_right (lt_irrefl T)]

/-- The pass updates its vectors once per step. -/
theorem passVectors_step (r : Fin T) :
    passVectors K s g D r = updateVertices K s D r (passVectors K s g D (r + 1)) := by
  rw [passVectors, dite_eq_left r.isLt]

/-- The pass that keeps all vertices is allowed. -/
theorem prunedPass_passVectors : PrunedPass K s g D (passVectors K s g D) where
  last := passVectors_last
  kept r := (passVectors_step r).subset
  dropped r v hv := ⟨v, by rwa [passVectors_step r], le_rfl⟩

/-- **Backward probabilities for independent steps.** The pass gives the exact smallest and
largest conditional probability that the group passes. -/
theorem backwardPass : BackwardPass := by
  intro V _ _ T K hK s hs g fail D
  have some := exists_posteriorRow hK hs
  have enough : ∀ n B, Reachable K s D n B → B ∈ (Set.univ : Set (Finset (Fin n → V))) :=
    fun _ _ _ => Set.mem_univ _
  have all := prunedPass_passVectors (K := K) (s := s) (g := g) (D := D) |>.smallPass
  exact ⟨⟨fun n le => all.finite_nonempty some le, all.range hK hs fail enough
      fun r => (passVectors_step r).trans (cutVertices_univ r _).symm⟩,
    fun W pass => ⟨fun n le => pass.smallPass.finite_nonempty some le,
      pass.smallPass.least hK hs fail enough⟩⟩

/-- Every refinement blames some member of the group at every table where the group passes. -/
theorem some_member_blamed {V : Type} [Inhabited V] {T : ℕ} {g : List V → Bool}
    {D : Finset (Fin T)} {ν : Type} {W : ν → Type}
    {N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)}
    (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g)) (v : Version) {u : List V → V}
    (pass : Pass g D u) : ∃ i ∈ D, i ∈ members N v u :=
  (meets_iff (A := fun C => Pass g C u) pass_mono _).mpr
    (list_excludes ref (members_list N v u)) D pass

/-- **The smallest probability of blaming the group** is the smallest probability that the group
passes. -/
theorem leastBlame : LeastBlame := by
  intro V _ _ _ T K s g D lo least
  constructor
  · intro Ω _ μ _ f sampler ν W N ref v
    exact (least.2 ⟨Ω, _, μ, f, inferInstance, sampler, rfl⟩).trans
      (onRun_mono sampler fun _ _ pass => some_member_blamed ref v pass)
  · obtain ⟨Ω, _, μ, f, prob, sampler, eq⟩ := least.1
    obtain ⟨ν, W, N, ref, event⟩ := group_event (g := g) (Pass g D) fun _ pass => pass
    refine ⟨Ω, _, μ, f, ν, W, N, prob, sampler, ref, fun v => ?_⟩
    have same : (fun u => ∃ i ∈ D, i ∈ members N v u) = Pass g D := by
      funext u
      refine propext ⟨?_, some_member_blamed ref v⟩
      rintro ⟨i, hi, mem⟩
      exact ((event u v i true).mp ((members_list N v u i).mpr mem)).resolve_right
        (not_not.mpr hi)
    rw [same, eq]

end WhichStep.Joint
