module

public import WhichStep.Replay.PartnerShufflePieces

/-! # Realizing a coupling table by an interval shuffle

Cut each source bin according to a row, each target bin according to a column. A
translation pairs every source subinterval with its target subinterval. Empty pieces
have no effect and the maps fix the right endpoint of the unit interval.
-/

@[expose] public section

namespace WhichStep.Replay.ContinuousPartners

open Basic.Sampling
open MeasureTheory Set
open scoped unitInterval

variable {N : ℕ} [NeZero N] {P : Fin N → Fin N → ℝ}

namespace Shuffle

/-- Start of the subinterval allocated by row `a` to column `b`. -/
noncomputable def start (P : Fin N → Fin N → ℝ) (a b : Fin N) :=
  base a + cumulative (P a) b.val

variable (nn : ∀ a b, 0 ≤ P a b) (rows : ∀ a, ∑ b, P a b = (N : ℝ)⁻¹)

omit [NeZero N] in
private theorem as_cell {x : I} {a b : Fin N} :
    x ∈ slice (start P a b) (P a b) ↔ inverseCell (P a) ((x : ℝ) - base a) b := by
  change base a + _ ≤ (x : ℝ) ∧ (x : ℝ) < base a + _ + _ ↔ _ ≤ _ ∧ _ < _
  have h := cumulative_step (P a) b
  constructor <;> intro h' <;> constructor <;> linarith [h'.1, h'.2]

include nn rows in
omit [NeZero N] in
theorem piece_end (a b : Fin N) : start P a b + P a b ≤ base a + (N : ℝ)⁻¹ := by
  have le := cumulative_mono (P a) (nn a) (show b.val + 1 ≤ N from b.isLt)
  rw [end_mass, rows] at le
  unfold start
  linarith [cumulative_step (P a) b]

include nn rows in
theorem piece_bin {x : I} {a b : Fin N} (hx : x ∈ slice (start P a b) (P a b)) :
    bin N x = a := by
  have up := hx.2.trans_le (piece_end nn rows a b)
  have ne : x ≠ 1 := by
    intro eq
    have h := up.trans_le (top a)
    rw [eq] at h
    exact lt_irrefl _ h
  exact (bin_iff ne a).mpr ⟨(le_add_of_nonneg_right
    (cumulative_nonneg (P a) (nn a) b.val)).trans hx.1, up⟩

include nn rows in
private theorem row_cuts :
    Cuts (fun i : Fin N × Fin N => start P i.1 i.2) (fun i => P i.1 i.2) := by
  refine ⟨fun i => add_nonneg (base_nonneg i.1) (cumulative_nonneg _ (nn i.1) _),
    fun i => (piece_end nn rows i.1 i.2).trans (top i.1), ?_, ?_⟩
  · intro x hx
    let a := bin N x
    have ha := (bin_iff hx a).mp rfl
    obtain ⟨b, hb⟩ := hit (p := P a) (sub_nonneg.mpr ha.1) (by rw [rows]; linarith [ha.2])
    exact ⟨(a, b), as_cell.mpr hb⟩
  · rintro x ⟨a, b⟩ ⟨a', b'⟩ hx hy
    have eq := (piece_bin nn rows hx).symm.trans (piece_bin nn rows hy)
    change a = a' at eq
    subst a'
    exact Prod.ext rfl (inverseCell_unique (P a) (nn a) (as_cell.mp hx) (as_cell.mp hy))

end Shuffle

open Shuffle

/-- **Every finite coupling of the equal bins is the joint law of the bins before and
after an invertible measure-preserving shuffle.** The inverse works at every point. -/
theorem partnerShuffleEquiv (P : Fin N → Fin N → ℝ) (nn : ∀ a b, 0 ≤ P a b)
    (rows : ∀ a, ∑ b, P a b = volume.real (bin N ⁻¹' {a}))
    (cols : ∀ b, ∑ a, P a b = volume.real (bin N ⁻¹' {b})) :
    ∃ T : I ≃ᵐ I, volume.map T = volume ∧
      ∀ a b, volume.real {x : I | bin N x = a ∧ bin N (T x) = b} = P a b := by
  simp only [bin_mass] at rows cols
  let Q : Fin N → Fin N → ℝ := fun b a => P a b
  have nn' : ∀ b a, 0 ≤ Q b a := fun b a => nn a b
  have L := row_cuts nn rows
  have R := row_cuts nn' cols
  have perm : Cuts (fun i : Fin N × Fin N => start Q i.2 i.1) (fun i => P i.1 i.2) := by
    refine ⟨fun i => R.low i.swap, fun i => R.high i.swap, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi⟩ := R.cover x hx
      exact ⟨i.swap, hi⟩
    · intro x i j hi hj
      exact Prod.swap_injective (R.unique (i := i.swap) (j := j.swap) hi hj)
  obtain ⟨T, S, ht, hs, vol, inv, rev, move⟩ := L.match_pieces perm
  let e : I ≃ᵐ I := ⟨⟨T, S, inv, rev⟩, ht, hs⟩
  refine ⟨e, vol, fun a b => ?_⟩
  change volume.real {x : I | bin N x = a ∧ bin N (T x) = b} = P a b
  have eq : {x : I | bin N x = a ∧ bin N (T x) = b} =ᵐ[volume] slice (start P a b) (P a b) := by
    filter_upwards [Measure.ae_ne volume (1 : I)] with x hx
    obtain ⟨⟨i, j⟩, hi⟩ := L.cover x hx
    have left : bin N x = i := piece_bin nn rows hi
    have right : bin N (T x) = j := piece_bin nn' cols (move (i, j) hi)
    constructor
    · rintro ⟨ha, hb⟩
      rw [← ha, ← hb, left, right]
      exact hi
    · exact fun h => ⟨piece_bin nn rows h, piece_bin nn' cols (move (a, b) h)⟩
  rw [measureReal_def, measure_congr eq]
  exact slice_mass (L.low (a, b)) (nn a b) (L.high (a, b))

/-- Forward and inverse maps for use at each history of a path. -/
theorem partnerShuffle (P : Fin N → Fin N → ℝ) (nn : ∀ a b, 0 ≤ P a b)
    (rows : ∀ a, ∑ b, P a b = volume.real (bin N ⁻¹' {a}))
    (cols : ∀ b, ∑ a, P a b = volume.real (bin N ⁻¹' {b})) :
    ∃ T S : I → I, Measurable T ∧ Measurable S ∧ volume.map T = volume ∧
      (∀ x, S (T x) = x) ∧
      ∀ a b, volume.real {x : I | bin N x = a ∧ bin N (T x) = b} = P a b := by
  obtain ⟨T, vol, law⟩ := partnerShuffleEquiv P nn rows cols
  exact ⟨T, T.symm, T.measurable, T.symm.measurable, vol, T.symm_apply_apply, law⟩

end WhichStep.Replay.ContinuousPartners
