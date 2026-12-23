module

public import WhichStep.Parents.Examples.CancellingParents

/-! # A hidden link looks like a direct arrow

`X` acts on `Y` only through a variable `H = X` that nobody sees, and `Y = H ⊕ U`. We compare this
chain with the machine `bitModel true`, where `Y = X ⊕ U` reads `X` directly.

* `hidden_link_reads`: on matched units every hard intervention on `X` and `Y` gives the same values
  of `X` and `Y` in both machines.
* `hidden_link_runs`: every adaptive strategy that sets and reads only `X` and `Y`, with any number
  of fresh units and repeated reads, has the same law of results in both.
* `hidden_link_not_direct`: `X` is an input of the equation of `Y` in the direct machine only. In
  the chain that equation reads `H`, and holding `H` fixed removes the effect of `X`.

So the paired test finds an effect, and it cannot say that the effect is direct.
-/

@[expose] public section

namespace WhichStep.Parents.Examples

open Basic.Execution Basic.Probability
open Basic.Sequence

/-- The chain `X → H → Y` on the variables `0, 1, 2`. -/
def chain : ParentSets 3 where
  edge i j := i.val + 1 = j.val
  decEdge := fun _ _ => inferInstance
  lt_of_edge i j h := by
    rw [Fin.lt_def]
    omega

/-- `X` is a private bit, `H` copies `X`, and `Y = H ⊕ U`. The bit of `H` is never used. -/
def linkModel : LocalProgram chain (fun _ => Bool) (fun _ => Bool) where
  mech i k u :=
    if h : i = 1 then k ⟨0, chain.mem_parents.mpr (by subst h; rfl)⟩
    else if h : i = 2 then xor (k ⟨1, chain.mem_parents.mpr (by subst h; rfl)⟩) u
    else u

/-- The places of `X` and `Y` in the chain. -/
def visible : Fin 2 → Fin 3 := ![0, 2]

/-- An intervention on `X` and `Y`, with nothing done to `H`. -/
def hide (d : Intervention (fun _ : Fin 2 => Bool)) : Intervention (fun _ : Fin 3 => Bool) :=
  ![d 0, none, d 1]

/-- What we see of the chain on the unit `u` after the intervention `d` on `X` and `Y`. -/
def linkRead (u : Fin 3 → Bool) (d : Intervention (fun _ : Fin 2 => Bool)) : Fin 2 → Bool :=
  fun i => (clamp linkModel.toProgram (hide d)).eval u (visible i)

/-- What we see of the direct machine on the unit `u` after the intervention `d`. -/
def directRead (u : Fin 2 → Bool) (d : Intervention (fun _ : Fin 2 => Bool)) : Fin 2 → Bool :=
  (clamp (bitModel true).toProgram d).eval u

/-- **The same reads on every unit.** The units are matched by the bits of `X` and `Y`. -/
theorem hidden_link_reads (u : Fin 3 → Bool) (d : Intervention (fun _ : Fin 2 => Bool)) :
    linkRead u d = directRead (fun i => u (visible i)) d := by
  have a0 : (clamp linkModel.toProgram (hide d)).eval u 0 = (d 0).getD (u 0) := by
    rw [Program.eval_eq]
    rfl
  have a1 : (clamp linkModel.toProgram (hide d)).eval u 1 =
      (clamp linkModel.toProgram (hide d)).eval u 0 := by
    rw [Program.eval_eq]
    rfl
  have a2 : (clamp linkModel.toProgram (hide d)).eval u 2 =
      (d 1).getD (xor ((clamp linkModel.toProgram (hide d)).eval u 1) (u 2)) := by
    rw [Program.eval_eq]
    rfl
  have b0 : directRead (fun i => u (visible i)) d 0 = (d 0).getD (u 0) := by
    rw [directRead, Program.eval_eq]
    rfl
  have b1 : directRead (fun i => u (visible i)) d 1 =
      (d 1).getD (if directRead (fun i => u (visible i)) d 0 then !u 2 else u 2) := by
    rw [directRead, Program.eval_eq]
    rfl
  funext i
  fin_cases i
  · exact a0.trans b0.symm
  · change (clamp linkModel.toProgram (hide d)).eval u 2 = _
    refine Eq.trans ?_ b1.symm
    rw [a2, a1, a0, b0]
    cases (d 0).getD (u 0) <;> simp

private theorem law_fair (I A : Type*) [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A] :
    FiniteProduct.law (fun _ : I => uniformPMF A) = uniformPMF (I → A) := by
  ext t
  rw [FiniteProduct.law_apply, uniformPMF_apply, Fintype.card_fun]
  simp [uniformPMF_apply, ENNReal.inv_pow]

/-- **No strategy can tell the two machines apart.** A strategy names a fresh unit and an
intervention on `X` and `Y`, sees the values of `X` and `Y`, and goes on from there. It may return
to earlier units. All private bits are independent and fair. The result has the same law in both
machines. -/
theorem hidden_link_runs {J A : Type*} [Fintype J]
    (tree : QueryTree (J × Intervention (fun _ : Fin 2 => Bool)) (Fin 2 → Bool) A) :
    (FiniteProduct.law fun _ : J => FiniteProduct.law fun _ : Fin 3 => uniformPMF Bool).map
        (fun z => tree.run fun q => linkRead (z q.1) q.2) =
      (FiniteProduct.law fun _ : J => FiniteProduct.law fun _ : Fin 2 => uniformPMF Bool).map
        fun z => tree.run fun q => directRead (z q.1) q.2 := by
  classical
  let e : (J → Fin 3 → Bool) ≃ (J → Fin 2 → Bool) × (J → Bool) :=
    { toFun := fun z => (fun j i => z j (visible i), fun j => z j 1)
      invFun := fun p j => ![p.1 j 0, p.2 j, p.1 j 1]
      left_inv := fun z => by
        funext j i
        fin_cases i <;> rfl
      right_inv := fun p => by
        refine Prod.ext (funext fun j => funext fun i => ?_) rfl
        fin_cases i <;> rfl }
  have same : (fun z : J → Fin 3 → Bool => tree.run fun q => linkRead (z q.1) q.2) =
      (fun z => tree.run fun q => directRead (z q.1) q.2) ∘ Prod.fst ∘ e := by
    funext z
    simp only [hidden_link_reads]
    rfl
  rw [same, ← PMF.map_comp, ← PMF.map_comp, law_fair (Fin 3) Bool, law_fair J,
    uniformPMF_map_equiv e, uniformPMF_map_fst, law_fair (Fin 2) Bool, law_fair J]

/-- **The effect is not direct in the chain.** Setting only `X` changes `Y` on every unit, as in the
direct machine. In the direct machine `X` is an input of the equation of `Y`. In the chain it is
not: once `H` is held fixed, `Y` depends on `H` and no longer on `X`. -/
theorem hidden_link_not_direct (u : Fin 3 → Bool) :
    Pivotal (fun x => linkRead u (fixOthers 1 x) 1) 0 ∧
      Pivotal (answer (bitModel true) 1 fun i => u (visible i)) 0 ∧
      ¬ Pivotal (answer linkModel 2 u) 0 ∧ Pivotal (answer linkModel 2 u) 1 := by
  have direct := (cancelling_parent true fun i => u (visible i)).mpr rfl
  refine ⟨?_, direct, fun h => ?_, ?_⟩
  · have same : (fun x => linkRead u (fixOthers 1 x) 1) =
        answer (bitModel true) 1 fun i => u (visible i) := by
      funext x
      rw [hidden_link_reads]
      rfl
    rwa [same]
  · have mem := (dependsOn_iff_pivotal _ _).mp (answer_dependsOn linkModel 2 u) 0 h
    have edge := chain.mem_parents.mp mem
    simp [chain] at edge
  · rw [pivotal_iff_essential]
    refine ⟨fun _ => false, true, ?_⟩
    rw [answer_eq_mech, answer_eq_mech]
    simp [linkModel]

end WhichStep.Parents.Examples
