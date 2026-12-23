module

public import WhichStep.Basic.Probability

/-! # Relabelings and uniform images -/

@[expose] public section

section

/-! ## Uniform images of a point under a finite group

The uniform weighting of a group that acts transitively sends every point to every point with the
same weight (`uniform_group_images`).
-/

namespace WhichStep.Basic.Symmetry

open Finset Function

noncomputable section

variable {G X : Type*} [Group G] [Fintype G]

/-- Uniform images of each point of a finite action: from every `i`, the weight of the
elements sending `i` to `j` is the total weight divided by `|X|`. For an action on
injections this is weighted uniform `t`-transitivity. -/
def UniformImages {K : Type*} [DivisionRing K] [Fintype X] [MulAction G X] [DecidableEq X]
    (μ : G → K) : Prop :=
  ∀ i j : X, (∑ τ, if τ • i = j then μ τ else 0) = (∑ τ, μ τ) / Fintype.card X

variable [Fintype X] [MulAction G X] [DecidableEq X]

/-- A left coset of a point stabilizer has the same size as the stabilizer,
so a transitive finite action sends a uniform group element to a uniform point. -/
theorem uniform_group_images [MulAction.IsPretransitive G X] :
    UniformImages (G := G) (X := X) (fun _ => (1 : ℝ) / Fintype.card G) := by
  classical
  intro i j
  have constant (k : X) : (∑ g : G, if g • i = k then (1:ℝ) / Fintype.card G else 0) =
      ∑ g : G, if g • i = j then (1:ℝ) / Fintype.card G else 0 := by
    obtain ⟨b,hb⟩ := MulAction.exists_smul_eq G j k
    rw [← (Equiv.sum_comp (Equiv.mulLeft b) (fun g : G =>
      if g • i = k then (1:ℝ) / Fintype.card G else 0))]
    change (∑ g : G, if (b*g) • i = k then (1:ℝ) / Fintype.card G else 0) = _
    simp only [mul_smul,← hb,smul_left_cancel_iff]
  let m := ∑ g : G, if g • i = j then (1:ℝ) / Fintype.card G else 0
  have eq : (∑ k : X, ∑ g : G, if g • i = k then (1:ℝ) / Fintype.card G else 0) =
      (Fintype.card X : ℝ) * m := by
    simp_rw [constant]
    simp only [m,sum_const,card_univ,nsmul_eq_mul]
  rw [sum_comm] at eq
  simp only [sum_ite_eq,mem_univ,ite_true] at eq
  exact (eq_div_iff (by
    have : Nonempty X := ⟨i⟩
    exact_mod_cast Fintype.card_pos.ne')).mpr (by simpa only [mul_comm] using eq.symm)

end

end WhichStep.Basic.Symmetry

end

section

/-! ## Reindexing along a relabeling -/

namespace WhichStep.Basic.Symmetry

open Probability

variable {ι κ μ α : Type*}

/-- Carry `p` along the relabeling `e`: the value at `i` moves to `e i`. -/
def reindex (e : ι ≃ κ) (p : ι → α) : κ → α := p ∘ e.symm

theorem reindex_apply (e : ι ≃ κ) (p : ι → α) (k : κ) : reindex e p k = p (e.symm k) := rfl

section Sum

variable [Fintype ι] [Fintype κ]

/-- Total variation is invariant under relabeling both laws. -/
theorem totalVariation_reindex (e : ι ≃ κ) (p q : ι → ℝ) :
    totalVariation (reindex e p) (reindex e q) = totalVariation p q := by
  simp only [totalVariation]
  congr 1
  exact Fintype.sum_equiv e.symm _ (fun i => |p i - q i|) fun _ => rfl

end Sum

end WhichStep.Basic.Symmetry

end
