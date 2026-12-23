module

public import WhichStep.Replay.LiteralBins
public import WhichStep.Replay.RescueIncompatibleKernel

/-! # A satisfying assignment pairs the claims with no clash

Give each variable item the bin of its false literal. In slot `t` of the true bins, exchange
variable zero with the variable of a chosen true literal of clause `t`. This puts each clause
in one of its own bins, leaves all other slots for the filler, and preserves uniformity.
At the last step the run flips the shared bit only for a variable item whose bin requires it.
-/

@[expose] public section

namespace WhichStep.Replay.LiteralBins

open MeasureTheory
open Basic.Reductions.ThreeColouring (Clause Below Holds getD_mem)
open Basic.Probability (isProbVec_uniformVec pushMass pushMass_fst_uniformVec pushMass_part
  pushMass_snd_uniformVec pushMass_uniformVec_equiv toMeasure uniformVec)
open Basic.Sequence (TokenKernel)

variable {n k : ℕ} {cs : List Clause} {τ : ℕ → Bool}

/-- In a clause slot the chosen variable supplies a true literal. The extra slot is free. -/
private def Chosen (cs : List Clause) (τ : ℕ → Bool) (t : Fin (cs.length + 1)) (v : Fin n) :
    Prop :=
  t.val < cs.length →
    let d := cs.getD t.val default
    (τ v.val, v.val) = d.1.1 ∨ (τ v.val, v.val) = d.1.2 ∨ (τ v.val, v.val) = d.2

private theorem exists_choice (pos : 0 < n) (below : ∀ c ∈ cs, Below n c)
    (sat : ∀ c ∈ cs, Holds τ c) :
    ∃ p : Fin (cs.length + 1) → Fin n, ∀ t, Chosen cs τ t (p t) := by
  refine Classical.axiomOfChoice (r := Chosen (n := n) cs τ) ?_
  intro t
  by_cases ht : t.val < cs.length
  · have mem := getD_mem (cs := cs) ht
    obtain ⟨h₁, h₂, h₃⟩ := below _ mem
    rcases sat _ mem with h | h | h
    · exact ⟨⟨_, h₁⟩, fun _ => .inl (Prod.ext h rfl)⟩
    · exact ⟨⟨_, h₂⟩, fun _ => .inr (.inl (Prod.ext h rfl))⟩
    · exact ⟨⟨_, h₃⟩, fun _ => .inr (.inr (Prod.ext h rfl))⟩
  · exact ⟨⟨0, pos⟩, fun h => absurd h ht⟩

/-- The first component of a slot gives the variable. Only clause and filler slots exchange
their variables. -/
private def slots [NeZero n] (p : Fin (k + 1) → Fin n) : Equiv.Perm (Ball n k) :=
  Function.Involutive.toPerm
    (fun z => ((if z.1.2 then Equiv.swap 0 (p z.2) z.1.1 else z.1.1, z.1.2), z.2))
    (by rintro ⟨⟨v, _ | _⟩, t⟩ <;> simp [Equiv.swap_apply_self])

/-- Each variable has one true and one false bin. -/
private def signs (τ : ℕ → Bool) : Equiv.Perm (Fin n × Bool) :=
  Function.Involutive.toPerm
    (fun y => (y.1, if y.2 then τ y.1.val else !(τ y.1.val)))
    (by rintro ⟨v, _ | _⟩ <;> cases h : τ v.val <;> simp [h])

/-- The literal of a slot, after the exchanges and the choice of signs. -/
private def assigned [NeZero n] (τ : ℕ → Bool) (p : Fin (k + 1) → Fin n) (z : Ball n k) :
    Fin n × Bool :=
  signs τ (slots p z).1

private theorem assigned_uniform [NeZero n] (τ : ℕ → Bool) (p : Fin (k + 1) → Fin n) :
    pushMass (assigned τ p) (uniformVec (Ball n k)) = uniformVec (Fin n × Bool) := by
  have left := pushMass_part (pushMass_uniformVec_equiv (slots p)) pushMass_fst_uniformVec
  have b := pushMass_part left (pushMass_uniformVec_equiv (signs τ))
  exact b

variable {V : Type} [Fintype V] [DecidableEq V] {K : TokenKernel V} {name : ℕ → V}
  {q : List V → List V → ℝ}

/-- A flip occurs in the run when the second bit is true and the variable's false bin
has sign true. -/
private def flip (n : ℕ) (name : ℕ → V) (τ : ℕ → Bool) (a x b : V) : Bool :=
  decide (a = name 0 ∧ b = name 1 ∧ ∃ v : Fin n, name v.val = x ∧ τ v.val = false)

private theorem HasBins.flip_variable (hb : HasBins n cs K name q) {v : ℕ} (hv : v < n)
    (c : Bool) :
    flip n name τ (name 0) (name v) (name c.toNat) = (c && !(τ v)) := by
  have bit : name 0 ≠ name 1 := fun eq => absurd (hb.inj (by omega) (by omega) eq) (by decide)
  have eq : (∃ w : Fin n, name w.val = name v ∧ τ w.val = false) ↔ τ v = false := by
    constructor
    · rintro ⟨w, hw, no⟩
      rwa [hb.inj (by omega) (by omega) hw] at no
    · exact fun h => ⟨⟨v, hv⟩, rfl, h⟩
  cases c <;> simp [flip, bit, eq]

private theorem HasBins.fits_assigned [NeZero n] (hb : HasBins n cs K name q)
    {p : Fin (cs.length + 1) → Fin n}
    (hp : ∀ t, Chosen cs τ t (p t))
    (z : Ball n cs.length) (c j : Bool) :
    Fits cs (item z) c (j ^^ flip n name τ (name 0) (name (item z)) (name c.toNat))
      (assigned τ p z) j := by
  rcases z with ⟨⟨v, _ | _⟩, t⟩
  · change Fits cs v.val c (j ^^ flip n name τ (name 0) (name v.val) (name c.toNat))
      (v, !(τ v.val)) j
    simp only [Fits, v.isLt, ite_true, hb.flip_variable v.isLt, and_self]
  · by_cases use : v.val = 0 ∧ t.val < cs.length
    · have vi : v = 0 := Fin.ext use.1
      have lt := use.2
      subst v
      have bound : ¬n + t.val < n := by omega
      have small : n + t.val < n + cs.length := by omega
      simpa [Fits, item, assigned, signs, slots, Function.Involutive.toPerm,
        lt, bound, small] using hp t lt
    · simp only [item, ite_true, use, ite_false]
      simp [Fits]

section Sampler

variable [NeZero n]

/-- The noise is a slot and a fair bit. The slot determines both the item and its bin.
At each subsequent step the bit is fresh and shared by the two histories. -/
private def answers (name : ℕ → V) (τ : ℕ → Bool) (p : Fin (k + 1) → Fin n) :
    List V → Ball n k × Bool → V
  | [] => fun z => name z.2.toNat
  | [a] => fun z =>
      if a = name 0 then name (item z.1)
      else if a = name 1 then name (bin (assigned τ p z.1)) else name 0
  | [a, _] => fun z => if a = name 0 then name z.2.toNat else name 0
  | [a, x, b] => fun z => name (z.2 ^^ flip n name τ a x b).toNat
  | _ => fun _ => name 0

variable [MeasurableSpace (Ball n cs.length × Bool)]
  [MeasurableSingletonClass (Ball n cs.length × Bool)]

private theorem HasBins.sampler (hb : HasBins n cs K name q)
    (τ : ℕ → Bool) (p : Fin (cs.length + 1) → Fin n) :
    IsSampler K 4 (toMeasure (uniformVec (Ball n cs.length × Bool)) isProbVec_uniformVec)
      (answers name τ p) where
  fibres _ _ := (Set.toFinite _).measurableSet
  law h len := by
    have first := pushMass_fst_uniformVec (α := Ball n cs.length) (β := Bool)
    have coin := pushMass_snd_uniformVec (α := Ball n cs.length) (β := Bool)
    rcases h with _ | ⟨a, _ | ⟨x, _ | ⟨b, _ | ⟨y, ys⟩⟩⟩⟩
    · rw [hb.start]
      exact isCalibrated_part coin (fun b : Bool => name b.toNat)
    · by_cases ha : a = name 0
      · subst a
        simp only [answers, ite_true, hb.run]
        exact isCalibrated_part first (fun z => name (item z))
      · by_cases ha' : a = name 1
        · rw [ha'] at ha ⊢
          simp only [answers, ha, ite_false, ite_true, hb.replay]
          exact isCalibrated_part (pushMass_part first (assigned_uniform τ p))
            (fun y => name (bin y))
        · simp only [answers, ha, ha', ite_false, hb.other a ha ha']
          exact isCalibrated_const _ _
    · by_cases ha : a = name 0
      · subst a
        simp only [answers, ite_true, hb.second]
        exact isCalibrated_part coin (fun b : Bool => name b.toNat)
      · simp only [answers, ha, ite_false, hb.blank a x ha]
        exact isCalibrated_const _ _
    · rw [hb.third]
      let perm := Function.Involutive.toPerm (fun j : Bool => j ^^ flip n name τ a x b)
        (fun j => by simp)
      exact isCalibrated_part (pushMass_part coin (pushMass_uniformVec_equiv perm))
        (fun i : Bool => name i.toNat)
    · simp at len
      omega

end Sampler

/-- A satisfying truth assignment gives a sampler under which the two claims always fit. -/
theorem HasBins.complete (hb : HasBins n cs K name q) (pos : 0 < n)
    (below : ∀ c ∈ cs, Below n c) (sat : ∃ τ : ℕ → Bool, ∀ c ∈ cs, Holds τ c) :
    0 ∈ pairValues K q 3 [name 0] [name 1] := by
  obtain ⟨τ, hτ⟩ := sat
  obtain ⟨p, hp⟩ := exists_choice pos below hτ
  have : NeZero n := ⟨pos.ne'⟩
  let _ : MeasurableSpace (Ball n cs.length × Bool) := ⊤
  have : MeasurableSingletonClass (Ball n cs.length × Bool) := ⟨fun _ => trivial⟩
  have hf := hb.sampler τ p
  refine ⟨Ball n cs.length × Bool, inferInstance, toMeasure (uniformVec _) isProbVec_uniformVec,
    answers name τ p, inferInstance, hf, ?_⟩
  refine pairMean_eq_zero_of_forall hf.fibres fun z₁ =>
    pairMean_eq_zero_of_forall hf.fibres fun z₂ =>
    pairMean_eq_zero_of_forall hf.fibres fun z₃ => ?_
  have bit : name 1 ≠ name 0 := fun eq => absurd (hb.inj (by omega) (by omega) eq) (by decide)
  have off (x b : V) : flip n name τ (name 1) x b = false := by simp [flip, bit]
  rw [pairMean_zero]
  simp only [List.cons_append, List.nil_append, answers, ite_true, bit, ite_false, off,
    Bool.xor_false]
  exact (hb.zero _ (item_le z₁.1) _ _ _ _).mpr (hb.fits_assigned hp z₁.1 z₂.2 z₃.2)

end WhichStep.Replay.LiteralBins
