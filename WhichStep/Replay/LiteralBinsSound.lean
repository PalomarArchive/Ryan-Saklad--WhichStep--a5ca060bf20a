module

public import WhichStep.Basic.Divergence
public import WhichStep.Replay.LiteralBins
public import WhichStep.Replay.LiteralBinsSoundBits

/-! # A sampler that always fits gives a satisfying assignment

Fix one choice of the last noise that works for all pairs of items and bins of positive
probability. For each variable the two last bits of its item determine which of its two
bins the replay must choose. This bin has just the mass of the variable item, so almost surely
no clause item goes there. Declaring the other bin true satisfies every clause.
-/

@[expose] public section

namespace WhichStep.Replay.LiteralBins

open MeasureTheory
open Basic.Reductions.ThreeColouring (Clause Holds)
open Basic.Divergence (pushMass_apply_of_injective)
open Basic.Sequence (TokenKernel)

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} {cs : List Clause}
  {K : TokenKernel V} {name : ℕ → V} {q : List V → List V → ℝ}

/-- A bin has the same mass as any variable item. -/
private theorem bin_mass (h : HasBins n cs K name q) (y : Fin n × Bool) :
    K [name 1] (name (bin y)) = 1 / ((n : ℝ) * 2) := by
  have inj : Function.Injective (fun p : Fin n × Bool => name (bin p)) := by
    intro v w eq
    exact bin_inj (h.inj (by have := bin_lt v; omega) (by have := bin_lt w; omega) eq)
  rw [h.replay, pushMass_apply_of_injective inj]
  simp

/-- The bin sign is the exclusive or of the two run answers, independently of the replay bit. -/
private theorem sign_of_fits {v : Fin n} {i : Bool → Bool} {y : Fin n × Bool} {j : Bool}
    (fit : ∀ c, Fits cs v.val c (i c) y j) : (v, i false ^^ i true) = y := by
  have h₀ := fit false
  have h₁ := fit true
  simp [Fits, v.isLt] at h₀ h₁
  refine Prod.ext (Fin.ext h₀.1) ?_
  change (i false ^^ i true) = y.2
  rw [h₀.2, h₁.2]
  cases j <;> cases y.2 <;> rfl

/-- **Zero cost implies satisfiability.** Every variable item uses a whole bin. A clause item
occurs with positive probability, so some literal in the clause names an unoccupied bin. -/
theorem sound (h : HasBins n cs K name q) (zero : 0 ∈ pairValues K q 3 [name 0] [name 1]) :
    ∃ τ : ℕ → Bool, ∀ c ∈ cs, Holds τ c := by
  obtain ⟨U, _, μ, f, prob, hf, mean⟩ := zero
  have ne : name 1 ≠ name 0 := fun eq => absurd (h.inj (by omega) (by omega) eq) one_ne_zero
  obtain ⟨i, j, bits⟩ := exists_claim_bits (item := name)
    (bin := fun y : Fin n × Bool => name (bin y)) (bit := fun b : Bool => name b.toNat)
    (a := name 0) (b := name 1) (blank := name 0) hf
    (fun x => h.second _) (fun y => h.blank _ _ ne) (fun x c => h.third _ _ _)
    (fun y => h.third _ _ _) h.nonneg mean
  let sign (v : ℕ) := i v false ^^ i v true
  have law := hf.law [name 1] (by simp)
  rw [h.replay] at law
  have bins : ∀ᵐ z ∂μ, ∃ y : Fin n × Bool, f [name 1] z = name (bin y) :=
    ae_exists_draw law
  have occupied (v : Fin n) :
      {z | f [name 0] z = name v.val} =ᵐ[μ] {z | f [name 1] z = name (bin (v, sign v.val))} := by
    refine ae_eq_of_ae_subset_of_measure_ge ?_ ?_
      (hf.fibres _ _).nullMeasurableSet (measure_ne_top _ _)
    · filter_upwards [bins, bits] with z hz good hx
      obtain ⟨y, hy⟩ := hz
      have only : (v, sign v.val) = y := sign_of_fits (cs := cs) (i := i v.val) (j := j y)
        fun c => (h.zero v.val (by omega) _ _ _ _).mp (good _ _ hx hy c)
      change f [name 1] z = name (bin (v, sign v.val))
      rwa [only]
    · rw [← ofReal_measureReal, ← ofReal_measureReal (s := {z | f [name 0] z = name v.val}),
        hf.law [name 0] (by simp) _, hf.law [name 1] (by simp) _, h.variableMass, bin_mass h]
  have full : ∀ᵐ z ∂μ, ∀ v : Fin n,
      f [name 1] z = name (bin (v, sign v.val)) → f [name 0] z = name v.val :=
    ae_all_iff.mpr fun v => (occupied v).mem_iff.mono fun _ hz => hz.mpr
  let τ (x : ℕ) := !(sign x)
  refine ⟨τ, fun c hc => ?_⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hc
  have pos : 0 < μ.real {z | f [name 0] z = name (n + t)} := by
    rw [hf.law [name 0] (by simp) _]
    exact h.clauseMass ⟨t, ht⟩
  obtain ⟨z, hx, ⟨y, hy⟩, good, used⟩ := exists_mem_of_ae (bins.and (bits.and full)) pos.ne'
  have yes : τ y.1.val = y.2 := by
    refine Bool.not_eq.mpr fun bad => ?_
    have taken := used y.1 (by rw [bad]; exact hy)
    have eq := h.inj (x := n + t) (y := y.1.val) (by omega) (by omega)
      ((show f [name 0] z = name (n + t) from hx).symm.trans taken)
    omega
  have lit := (h.zero (n + t) (by omega) _ _ _ _).mp (good (n + t) y hx hy false)
  rw [Fits, ite_eq_right (by omega), ite_eq_left (by omega)] at lit
  simp only [Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ ht] at lit
  have sat : ∀ l : Bool × ℕ, (y.2, y.1.val) = l → τ l.2 = l.1 := by
    rintro _ rfl
    exact yes
  exact Or.imp (sat _) (Or.imp (sat _) (sat _)) lit

end WhichStep.Replay.LiteralBins
