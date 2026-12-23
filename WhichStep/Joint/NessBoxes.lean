module

public import WhichStep.Joint.NessRow

/-! # Split an event of the scan along one unused noise coordinate

Each step is examined once. The remaining noise coordinates are untouched
by earlier branches of the scan. Their restrictions stay at the factual
events, so a product-measure calculation suffices without any independence
assumption on the responses to different histories at a common depth.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence

variable {V Ω : Type} {T : ℕ} {s : Fin T → V} {D S : Finset (Fin T)}
    {f : List V → Ω → V} {g : List V → Bool} {B : Fin T → Set Ω} {i : Fin T}

theorem mem_tape_update {w : Fin T → Ω} {A : Set Ω} (sub : A ⊆ B i) :
    w ∈ Set.univ.pi (Function.update B i A) ↔ w ∈ Set.univ.pi B ∧ w i ∈ A := by
  have val (h : w ∈ Set.univ.pi (Function.update B i A)) : w i ∈ A := by
    simpa using h i (Set.mem_univ i)
  constructor
  · intro h
    refine ⟨fun j _ => ?_, val h⟩
    by_cases eq : j = i
    · subst j
      exact sub (val h)
    · simpa [eq] using h j (Set.mem_univ j)
  · intro h j _
    by_cases eq : j = i
    · subst j
      simpa using h.2
    · simpa [eq] using h.1 j (Set.mem_univ j)

/-- Successful completions from an intermediate state of the scan and a
box of inputs that need only match their factual law on unexamined steps. -/
def scanEvent [Inhabited V] (s : Fin T → V) (f : List V → Ω → V) (g : List V → Bool)
    (D : Finset (Fin T)) (todo : List (Fin T)) (S : Finset (Fin T)) (B : Fin T → Set Ω) :
    Set (Fin T → Ω) :=
  {w | w ∈ Set.univ.pi B ∧
    FixesFailure s g (scan (fun h a => response f w h = a) s D todo S)}

variable [Inhabited V] {rest : List (Fin T)}

theorem scanEvent_split (fact : B i = factualRow s f i) :
    scanEvent s f g D (i :: rest) S B =
    scanEvent s f g D rest (insert i S) (Function.update B i (keepRow s D f i S)) ∪
    scanEvent s f g D rest S (Function.update B i (B i \ keepRow s D f i S)) := by
  classical
  ext w
  have sub : keepRow s D f i S ⊆ B i := fact.symm ▸ keepRow_subset
  simp only [scanEvent, Set.mem_union, Set.mem_ofPred_eq, mem_tape_update sub,
    mem_tape_update Set.sdiff_subset, Set.mem_sdiff, scan, keepRow_response]
  by_cases hit : w i ∈ keepRow s D f i S
  · simp [hit]
  · simp only [hit, ite_false, not_false_eq_true, and_true, and_false, false_and, false_or]
    exact ⟨fun ⟨hw, h⟩ => ⟨⟨hw, hw i (Set.mem_univ i)⟩, h⟩,
      fun ⟨⟨hw, _⟩, h⟩ => ⟨hw, h⟩⟩

theorem scanEvent_disjoint (fact : B i = factualRow s f i) :
    Disjoint (scanEvent s f g D rest (insert i S) (Function.update B i (keepRow s D f i S)))
      (scanEvent s f g D rest S (Function.update B i (B i \ keepRow s D f i S))) := by
  have sub : keepRow s D f i S ⊆ B i := fact.symm ▸ keepRow_subset
  exact Set.disjoint_left.mpr fun _ a b =>
    ((mem_tape_update Set.sdiff_subset).mp b.1).2.2 ((mem_tape_update sub).mp a.1).2

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem measurable_update {A : Set Ω} (mb : ∀ j, MeasurableSet (B j))
    (ma : MeasurableSet A) (j : Fin T) : MeasurableSet (Function.update B i A j) := by
  by_cases eq : j = i
  · subst j
    simpa using ma
  · simpa [eq] using mb j

/-- Replacing a coordinate multiplies the box probability by its mass ratio. -/
theorem tape_update [IsProbabilityMeasure μ] (A : Set Ω) (pos : 0 < μ.real (B i)) :
    (tapeLaw μ T).real (Set.univ.pi (Function.update B i A)) =
      (tapeLaw μ T).real (Set.univ.pi B) * (μ.real A / μ.real (B i)) := by
  rw [tape_box, tape_box,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => μ.real (B j)) (Finset.mem_univ i)]
  have eq : (∏ j ∈ Finset.univ.erase i, μ.real (Function.update B i A j)) =
      ∏ j ∈ Finset.univ.erase i, μ.real (B j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [eq, Function.update_self]
  field_simp

end WhichStep.Joint
