module

public import WhichStep.Replay.PartnerShuffleBin

/-! # Translating finite interval partitions

Match two partitions with the same indexed lengths. Translation within each piece
preserves its volume, including when a piece is empty. Both maps fix the endpoint 1.
-/

@[expose] public section

namespace WhichStep.Replay.ContinuousPartners.Shuffle

open MeasureTheory Set
open scoped unitInterval

variable {α : Type*}

/-- The intervals with starts `l i` and widths `w i` partition the half-open unit interval. -/
structure Cuts (l w : α → ℝ) : Prop where
  low : ∀ i, 0 ≤ l i
  high : ∀ i, l i + w i ≤ 1
  cover : ∀ x : I, x ≠ 1 → ∃ i, x ∈ slice (l i) (w i)
  unique : ∀ {x : I} {i j}, x ∈ slice (l i) (w i) → x ∈ slice (l j) (w j) → i = j

namespace Cuts

variable {l r w : α → ℝ} (L : Cuts l w) (R : Cuts r w)

include L in
theorem ne_one {x : I} {i : α} (hx : x ∈ slice (l i) (w i)) : x ≠ 1 := by
  intro eq
  have h := hx.2.trans_le (L.high i)
  rw [eq] at h
  exact lt_irrefl _ h

variable [Countable α]

include L in
private theorem split_mass {A : Set I} (hA : MeasurableSet A) :
    volume A = ∑' i, volume (slice (l i) (w i) ∩ A) := by
  have eq : A =ᵐ[volume] ⋃ i, slice (l i) (w i) ∩ A := by
    filter_upwards [Measure.ae_ne volume (1 : I)] with x hx
    obtain ⟨i, hi⟩ := L.cover x hx
    exact ⟨fun h => mem_iUnion.mpr ⟨i, hi, h⟩, fun h => (mem_iUnion.mp h).elim fun _ h => h.2⟩
  rw [measure_congr eq, measure_iUnion _ (fun _ => (measurable_slice _ _).inter hA)]
  intro i j ne
  exact disjoint_left.mpr fun _ hi hj => ne (L.unique hi.1 hj.1)

include L in
omit [Countable α] in
private theorem piece_mass {T : I → I} (i : α)
    (move : ∀ x ∈ slice (l i) (w i), (T x : ℝ) = (r i - l i) + (x : ℝ)) (A : Set I) :
    volume (slice (l i) (w i) ∩ T ⁻¹' A) = volume (slice (r i) (w i) ∩ A) := by
  rw [unitInterval.volume_apply, unitInterval.volume_apply]
  have eq :
      Subtype.val '' (slice (l i) (w i) ∩ T ⁻¹' A) =
        (fun t => (r i - l i) + t) ⁻¹' (Subtype.val '' (slice (r i) (w i) ∩ A)) := by
    ext t
    constructor
    · rintro ⟨x, ⟨hx, ha⟩, rfl⟩
      refine ⟨T x, ⟨?_, ha⟩, move x hx⟩
      exact ⟨by linarith [hx.1, move x hx], by linarith [hx.2, move x hx]⟩
    · rintro ⟨y, ⟨hy, ha⟩, he⟩
      have lo : l i ≤ t := by linarith [hy.1]
      have hi : t < l i + w i := by linarith [hy.2]
      let x : I := ⟨t, (L.low i).trans lo, hi.le.trans (L.high i)⟩
      have hx : x ∈ slice (l i) (w i) := ⟨lo, hi⟩
      have hy' : T x = y := Subtype.ext ((move x hx).trans he.symm)
      exact ⟨x, ⟨hx, show T x ∈ A from hy'.symm ▸ ha⟩, rfl⟩
  rw [eq, measure_preimage_add]

variable [Nonempty α]

include L R in
private theorem shift :
    ∃ T : I → I, Measurable T ∧ T 1 = 1 ∧
      ∀ i, ∀ x ∈ slice (l i) (w i),
        T x ∈ slice (r i) (w i) ∧ (T x : ℝ) = (r i - l i) + (x : ℝ) := by
  obtain ⟨f, hf, move⟩ := exists_measurable_piecewise (fun i => slice (l i) (w i))
    (fun _ => measurable_slice _ _) (fun i (x : I) => (r i - l i) + (x : ℝ))
    (fun _ => by fun_prop) (fun _ _ ne _ h => False.elim (ne (L.unique h.1 h.2)))
  let g : I → ℝ := fun x => if x = 1 then 1 else f x
  have hg : Measurable g := Measurable.ite (measurableSet_singleton _) measurable_const hf
  have he (i) (x : I) (hx : x ∈ slice (l i) (w i)) :
      g x = r i - l i + (x : ℝ) := by
    rw [show g x = f x from ite_eq_right (L.ne_one hx)]
    exact move i hx
  have inside (i) (x : I) (hx : x ∈ slice (l i) (w i)) :
      r i ≤ g x ∧ g x < r i + w i := by
    rw [he i x hx]
    constructor <;> linarith [hx.1, hx.2]
  have bounds (x : I) : g x ∈ Icc (0 : ℝ) 1 := by
    by_cases hx : x = 1
    · simp [g, hx]
    obtain ⟨i, hi⟩ := L.cover x hx
    obtain ⟨lo, up⟩ := inside i x hi
    exact ⟨(R.low i).trans lo, up.le.trans (R.high i)⟩
  exact ⟨fun x => ⟨g x, bounds x⟩, hg.subtype_mk, Subtype.ext (ite_eq_left rfl),
    fun i x hx => ⟨inside i x hx, he i x hx⟩⟩

include L R in
/-- Matching pieces by translation gives an invertible measure-preserving shuffle. -/
theorem match_pieces :
    ∃ T S : I → I, Measurable T ∧ Measurable S ∧ volume.map T = volume ∧
      (∀ x, S (T x) = x) ∧ (∀ x, T (S x) = x) ∧
      ∀ i, MapsTo T (slice (l i) (w i)) (slice (r i) (w i)) := by
  obtain ⟨T, ht, t1, forward⟩ := L.shift R
  obtain ⟨S, hs, s1, back⟩ := R.shift L
  refine ⟨T, S, ht, hs, ?_, ?_, ?_, fun i x hx => (forward i x hx).1⟩
  · ext A hA
    rw [Measure.map_apply ht hA, L.split_mass (ht hA), R.split_mass hA]
    exact tsum_congr fun i => L.piece_mass i (fun x hx => (forward i x hx).2) A
  · intro x
    by_cases hx : x = 1
    · rw [hx, t1, s1]
    obtain ⟨i, hi⟩ := L.cover x hx
    obtain ⟨hy, ey⟩ := forward i x hi
    exact Subtype.ext (by linarith [(back i _ hy).2])
  · intro y
    by_cases hy : y = 1
    · rw [hy, s1, t1]
    obtain ⟨i, hi⟩ := R.cover y hy
    obtain ⟨hx, ex⟩ := back i y hi
    exact Subtype.ext (by linarith [(forward i _ hx).2])

end Cuts

end WhichStep.Replay.ContinuousPartners.Shuffle
