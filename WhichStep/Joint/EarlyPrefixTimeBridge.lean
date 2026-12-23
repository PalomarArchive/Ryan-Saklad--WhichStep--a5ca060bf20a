module

public import WhichStep.Joint.EarlyLabelsTimeBridge
public import WhichStep.Joint.EarlyPrefixTime

/-! # Agreement between prefix records and the compatibility table of a guess -/

@[expose] public section

namespace WhichStep.Joint.EarlyLabels.PrefixInput

open scoped Classical

variable {S L P X : Type} [Fintype X] {d : ℕ}

private theorem capped {L : Type} (a : Fin (d + 1) × (Fin d → L)) (j : ℕ) :
    (if h : min j d < a.1.val then
      some (a.2 ⟨min j d, h.trans_le (Nat.le_of_lt_succ a.1.isLt)⟩) else none) =
    (if h : j < a.1.val then some (a.2 ⟨j, h.trans_le (Nat.le_of_lt_succ a.1.isLt)⟩)
      else none) := by
  split_ifs with hj hj' hj'
  · exact congrArg some (congrArg a.2 (Fin.ext (min_eq_left (by omega))))
  · omega
  · omega
  · rfl

private theorem forced_eq (g : PrefixGuess S P L d) (tag : X → Option S)
    (pen : X → L → P) (cap : X → ℝ) (x : X) :
    forced g (tag x, pen x) (slot d (capRank (fun y => (tag y, pen y)) cap x)) =
      prefixSchedule tag pen cap g x := by
  simp only [forced, prefixSchedule, slot]
  cases tag x with
  | some s => rfl
  | none => exact capped (g.2 (pen x)) (capRank (fun y => (tag y, pen y)) cap x)

private theorem sameDecision (p : Prop) (h h' : Decidable p) :
    @decide p h = @decide p h' := by rw [Subsingleton.elim h h']

/-- On the records of a site, the output is exactly the offer list used in
`depthData`. The stored numerators represent the already truncated answer caps. -/
theorem makeOffer_eq (g : PrefixGuess S P L d) (tag : X → Option S)
    (pen : X → L → P) (cap : X → ℝ) (num : X → ℕ) {k : ℕ} (hk : 0 < k)
    (eq : ∀ x, (num x : ℝ) / k = cap x) :
    let xs := Finset.univ.toList.map (record num (fun x => (tag x, pen x)))
    xs.map (makeOffer g xs) = Finset.univ.toList.map
      (offersAt num (fun x l => (l, pen x l, tag x)) Prod.fst (prefixSchedule tag pen cap g)) := by
  intro xs
  unfold xs
  rw [List.map_map]
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply, makeOffer, position_eq num _ cap hk eq]
  simp only [fits, record, forced_eq, offersAt, accepts]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · exact sameDecision _ _ _
  funext y
  exact sameDecision _ _ _

open Basic.Sequence EarlyComponents EarlySlots PassGrid

set_option synthInstance.maxSize 512

variable {V : Type} [Fintype V] {T m M N Q R a : ℕ}

/-- The unprocessed site records for one guessed depth include no compatibility
bits. Every numerator uses the denominator at its own site, including inactive sites. -/
noncomputable def depthRecords (C : CutTree V T)
    (pen : ↥C.sites → V → (Fin M → Grid m) → Fin (N + 1))
    (g : Guess m M N Q ((a : ℝ) / R) C)
    (k : Fin T → ℕ) (num : ↥C.sites → V → ℕ) (j : ↥C.depths) :
    Data ↥C.sites ↥C.special (Fin M → Grid m) (Fin (N + 1))
      (↥C.sites → Label m M N ↥C.special) ⌊1 / ((a : ℝ) / R)⌋₊ :=
  (((k j.val, a), R, Q), (fun i => decide (C.depth i = j)),
    (fun i => (g.2.1 i, Finset.univ.toList.map (record (num i) fun x => (C.tag i x, pen i x)))),
    fun z => (g.2.2 j z).val)

/-- If the integer numerators represent the answer caps at their respective
sites, preparing the prefix records gives exactly the tuple data for this depth. -/
theorem prepare_eq_depthData (K : TokenKernel V) (C : CutTree V T)
    (pen : ↥C.sites → V → (Fin M → Grid m) → Fin (N + 1))
    (g : Guess m M N Q ((a : ℝ) / R) C)
    (k : Fin T → ℕ) (num : ↥C.sites → V → ℕ) (j : ↥C.depths)
    (hk : ∀ r, 0 < k r) (eq : ∀ i x, (num i x : ℝ) / k i.val.1 = cap K C i x) :
    prepare (depthRecords C pen g k num j) = depthData K C pen g k num j := by
  have same : (prepare (depthRecords C pen g k num j)).offers =
      (depthData K C pen g k num j).offers := by
    funext i
    exact makeOffer_eq (g.2.1 i) (C.tag i) (pen i) (cap K C i) (num i) (hk _) (eq i)
  exact congrArg (fun o => {depthData K C pen g k num j with offers := o}) same

end WhichStep.Joint.EarlyLabels.PrefixInput
