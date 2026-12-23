module

public import WhichStep.Joint.EarlySlotsCost

/-! # Finite label alphabets for early choices -/

@[expose] public section

namespace WhichStep.Joint.EarlySlots

open PassGrid Classical

/-- A label carries a common schedule, a rounded charge and an optional special tag. -/
abbrev Label (m M N : ℕ) (S : Type) := (Fin M → Grid m) × Fin (N + 1) × Option S

variable {S I H X : Type} {m M N : ℕ}

/-- Recover the per-group penalty from an integer label. -/
noncomputable def fee (y : Label m M N S) : ℝ := (y.2.1.val : ℝ) / N

theorem fee_range (hN : 0 < N) (y : Label m M N S) :
    fee y ∈ Set.Icc (0 : ℝ) 1 := by
  unfold fee
  refine ⟨by positivity, (div_le_one (by exact_mod_cast hN : 0 < (N : ℝ))).mpr ?_⟩
  exact_mod_cast Nat.lt_succ_iff.mp y.2.1.isLt

theorem label_card (m M N : ℕ) (S : Type) [Fintype S] :
    Fintype.card (Label m M N S) =
      Fintype.card (Grid m) ^ M * (N + 1) * (Fintype.card S + 1) := by
  simp only [Label, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_option, mul_assoc]

/-- A label reconstructed from a schedule at a selected answer. -/
def encode (key : I → X → Option S)
    (pen : I → X → (Fin M → Grid m) → Fin (N + 1))
    (i : I) (x : X) (σ : Fin M → Grid m) : Label m M N S :=
  (σ, pen i x σ, key i x)

/-- The same penalty vectors can be used to classify heavy answers and to realize
fractional labels. The charge read from a label equals the schedule charge at the answer. -/
theorem codeLabels {A : Option (H × X) → Set (Grid m → ℝ)}
    {d : Option (H × X) → (Fin M → Grid m) → ℝ}
    (hd : RoundedCharge A N d) (hN : 0 < N) (idx : I ↪ H) (key : I → X → Option S) :
    ∃ pen : I → X → (Fin M → Grid m) → Fin (N + 1),
      (∀ i x σ, d (some (idx i, x)) σ = fee (encode key pen i x σ)) ∧
      (∀ i x (y : Label m M N S), y = encode key pen i x y.1 →
        key i x = y.2.2 ∧ d (some (idx i, x)) y.1 = fee y) := by
  obtain ⟨k, h, _⟩ := hd.codes hN
  refine ⟨fun i x => k (some (idx i, x)), fun i x σ => h _ σ, ?_⟩
  intro i x y hy
  rw [hy]
  exact ⟨rfl, h _ _⟩

end WhichStep.Joint.EarlySlots
