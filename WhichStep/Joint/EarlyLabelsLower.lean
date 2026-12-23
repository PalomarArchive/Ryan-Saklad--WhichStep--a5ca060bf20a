module

public import WhichStep.Joint.EarlyLabelsCost
public import WhichStep.Joint.EarlyLabelsGuess
public import WhichStep.Joint.EarlyPassStatement
public import WhichStep.Joint.EarlySlotsRows

/-! # Every feasible finite guess yields full posterior rows and fixed schedules -/

@[expose] public section

namespace WhichStep.Joint.EarlyLabels

open Basic.Sequence Basic.Probability
open EarlySlots EarlyComponents PassGrid
open scoped Classical

set_option synthInstance.maxSize 512

variable {V : Type} [Fintype V] {T m M N Q : ℕ} {τ δ : ℝ}

private theorem projectedSlots (P : CutTree V T)
    (d : Group V T → (Fin M → Grid m) → ℝ)
    (σ : Fin M → Group V T → Grid m) {q : (r : Fin T) → StepRow V r → ℝ}
    {W : (↥P.sites → V) → ℝ}
    (hw : pushMass P.answers (tensor q) = W) :
    let A := selected (Function.Embedding.subtype (· ∈ P.sites)) P.live
    slotCost (tensor q) P.selected (EarlyGrid.cost m P.selected) d σ =
      slotCost W A (EarlyGrid.cost m A) d σ := by
  intro A
  let c := fun B : Finset (Group V T) =>
    (∑ j, area (EarlyGrid.join B (σ j))) / M + ∑ g ∈ B, d g (fun j => σ j g)
  change (∑ z, tensor q z * c (P.selected z)) = ∑ a, W a * c (A a)
  rw [← hw, pushMass_integral P.answers (tensor q) (fun a => c (A a))]
  refine Finset.sum_congr rfl fun z _ => congrArg (tensor q z * ·) (congrArg c ?_)
  rw [P.selected_eq]
  ext g
  simp [A, selected]

/-- Any feasible guess can be implemented. Convert the fractional allocations to fixed
lists, extend their joint law to the whole table, and read the same selected groups
from that table. The two errors account for splits and tuple masses. -/
theorem guess_lower [Inhabited V] {K : TokenKernel V} (hK : IsRowStochastic K)
    (P : CutTree V T) (hs : Observed K P.s)
    {A : Group V T → Set (Grid m → ℝ)} {d : Group V T → (Fin M → Grid m) → ℝ}
    (hd : RoundedCharge A N d) (hm : 0 < m) (hM : 0 < M) (hN : 0 < N)
    (ht : 0 < τ) {pen : ↥P.sites → V → (Fin M → Grid m) → Fin (N + 1)}
    (codes : ∀ (i : ↥P.sites) x l, d (some (i.val, x)) l = fee (encode P.tag pen i x l))
    (g : Guess m M N Q τ P) (hg : feasible K P pen g) :
    let n := P.sites.card + 1
    let L := (Fintype.card (Grid m) ^ M * (N + 1) * n) ^ n
    2 * (n : ℝ) * L * τ ≤ δ → ((n : ℝ) + 1) * n * L * (1 / Q) ≤ δ →
    ∃ c ∈ EarlyPass.scores K P d, c ≤ value P d g + 2 * δ := by
  intro n L small fine
  obtain ⟨u, p, J, hu, down, joint, caps, legal, assign⟩ := hg
  let idx := Function.Embedding.subtype (· ∈ P.sites)
  let e := Function.Embedding.subtype (· ∈ P.depths)
  let E := fun _ : ↥P.depths => ↥P.sites → Label m M N ↥P.special
  let read := fun i (a : E (P.depth i)) => a i
  have : Nonempty (Grid m) := ⟨⟨fun _ => 0, monotone_const⟩⟩
  have cI : Fintype.card ↥P.sites + 1 ≤ n := by simp [n]
  have cD : Fintype.card ↥P.depths ≤ n := by
    simpa [n] using P.depth_bound.trans (Nat.le_add_right _ 1)
  have special : Fintype.card ↥P.special ≤ P.sites.card := by
    simpa using P.special_bound
  have pos : 0 < Fintype.card (Grid m) := Fintype.card_pos
  have hn : 0 < n := Nat.succ_pos _
  have labelBound : Fintype.card (Label m M N ↥P.special) ≤
      Fintype.card (Grid m) ^ M * (N + 1) * n := by
    rw [label_card]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right special 1)
  have cE (j : ↥P.depths) : Fintype.card (E j) ≤ L := by
    unfold E L
    rw [Fintype.card_fun]
    exact (Nat.pow_le_pow_left labelBound _).trans
      (Nat.pow_le_pow_right (by positivity) ((Nat.le_add_right _ 1).trans cI))
  have cY : Fintype.card (Label m M N ↥P.special) ≤ L :=
    labelBound.trans (le_self_pow₀ (Nat.succ_le_of_lt (by positivity)) hn.ne')
  have fees (x l) : d x l ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨_, _, _, _, le⟩ := hd x l
    exact le
  have fits (i x y) (nz : J i x y ≠ 0) :
      P.tag i x = y.2.2 ∧ d (some (idx i, x)) y.1 = fee y := by
    rw [legal i x y nz]
    exact ⟨rfl, codes i x _⟩
  have split (i x y y') (hy : J i x y ≠ 0) (hy' : J i x y' ≠ 0) (ne : y ≠ y') :
      p i x ≤ τ := by
    have a := assign i x
    split at a
    · exact a
    have eq := (a y hy).trans (a y' hy').symm
    exact False.elim (ne ((legal i x y hy).trans (by rw [eq, ← legal i x y' hy'])))
  have res := realizeLabels (D := ↥P.depths) (I := ↥P.sites) (H := Point V T)
    (X := V) (Y := Label m M N ↥P.special) (R := Option ↥P.special) (T := E)
    hm hM ht.le (by positivity : (0 : ℝ) ≤ 1 / Q) cE cD cI cY small fine idx P.depth
    read P.live P.liveTags P.tag (fun y => y.2.2) g.1 (fun y => y.1) d fee p u
    (fun j a => ((g.2.2 j a).val : ℝ) / Q) J P.live_eq fees (fee_range hN)
    hu down joint fits split
  obtain ⟨_, k, σ, hk, _, _, _, marg, bound⟩ := res
  obtain ⟨q, hq, law⟩ := tupleRows (E := E) (k := k) (u := u) (p := p)
    hK hs idx e P.depth
    (fun i => rfl) read hu hk marg caps
  exact ⟨_, ⟨q, hq, σ, rfl⟩, (projectedSlots P d σ law).trans_le bound⟩

end WhichStep.Joint.EarlyLabels
