module

public import WhichStep.Joint.Paths
public import WhichStep.Joint.SpectrumStatement
public import WhichStep.Replay.ReplayKernel

/-! # The backward pass over sets of Boolean vectors is exact

A table below a history consists of its answer there and one table below each child. The histories
below different children are disjoint, so these tables can be chosen independently and joined.
-/

@[expose] public section

namespace WhichStep.Joint

open Replay (length_before_nil)

variable {V : Type} {T : ℕ}

namespace Spectrum

/-- The groups that succeed at the history `h` with `n` steps left, for the fixed table `u`. -/
def wins (s : Fin T → V) (g : List V → Bool) (u : List V → V) :
    ℕ → List V → Finset (Fin T) → Prop
  | 0, h, _ => g h = true
  | n + 1, h, E => ∃ i : Fin T, h.length = i ∧
      (wins s g u n (h ++ [s i]) E ∨ wins s g u n (h ++ [u h]) E ∨
        (i ∈ E ∧ ∃ b, wins s g u n (h ++ [b]) E))

variable {s : Fin T → V} {g : List V → Bool} {A : List V → V → Prop}

/-- With at least one paid edit for each remaining step, the budget does not matter. -/
theorem wins_iff_play (u : List V → V) (E : Finset (Fin T)) (n : ℕ) (h : List V) (k : ℕ)
    (enough : n ≤ k) : wins s g u n h E ↔ Play u s g E n h k := by
  induction n generalizing h k with
  | zero => exact Iff.rfl
  | succ n ih =>
    unfold Play
    rw [wins, backward]
    refine exists_congr fun i => and_congr_right fun _ => ?_
    have some_left : 0 < k := by omega
    have paid : (∃ b, wins s g u n (h ++ [b]) E) ↔ ∃ b, Play u s g E n (h ++ [b]) (k - 1) :=
      exists_congr fun b => ih _ _ (by omega)
    rw [ih (h ++ [s i]) k (by omega), ih (h ++ [u h]) k (by omega), paid]
    tauto

/-- At the empty history these are the groups that succeed at the table. -/
theorem wins_root (u : List V → V) (E : Finset (Fin T)) : wins s g u T [] E ↔ PathAt s g u E := by
  rw [wins_iff_play u E T [] T le_rfl, play_iff_completes u s g E T [] T (Nat.zero_add T)]
  constructor
  · rintro ⟨x, -, win, D, sub, -, path⟩
    exact ⟨x, win, fun i => (path i (Nat.zero_le _)).imp_left fun mem => sub mem⟩
  · rintro ⟨x, win, path⟩
    exact ⟨x, by simp, win, E, Finset.Subset.refl E, by simpa using Finset.card_le_univ E,
      fun i _ => path i⟩

/-- Only the answers at histories that extend `h` matter. -/
theorem wins_congr {u w : List V → V} (E : Finset (Fin T)) (n : ℕ) (h : List V)
    (same : ∀ t : List V, u (h ++ t) = w (h ++ t)) : wins s g u n h E ↔ wins s g w n h E := by
  induction n generalizing h with
  | zero => exact Iff.rfl
  | succ n ih =>
    have next (b : V) : wins s g u n (h ++ [b]) E ↔ wins s g w n (h ++ [b]) E :=
      ih _ fun t => by simpa using same (b :: t)
    have here : u h = w h := by simpa using same []
    simp only [wins, next, here]

/-- One step of the recursion, with the step index resolved. -/
theorem wins_succ (u : List V → V) (n : ℕ) {h : List V} {i : Fin T} (hi : h.length = i) :
    wins s g u (n + 1) h = fun E => wins s g u n (h ++ [s i]) E ∨ wins s g u n (h ++ [u h]) E ∨
      (i ∈ E ∧ ∃ b, wins s g u n (h ++ [b]) E) := by
  funext E
  refine propext ⟨?_, fun rest => ⟨i, hi, rest⟩⟩
  rintro ⟨j, hj, rest⟩
  obtain rfl : j = i := Fin.ext (hj.symm.trans hi)
  exact rest

/-- The vectors found at the history `h` are those of the tables whose answers at `h` and at all
longer histories below `h` lie in `A`. -/
theorem mem_iff [Inhabited V] (n : ℕ) (h : List V) (len : h.length + n = T)
    (w : Finset (Fin T) → Prop) : w ∈ spectra A s g n h ↔ ∃ u : List V → V,
      (∀ t : List V, (h ++ t).length < T → A (h ++ t) (u (h ++ t))) ∧ w = wins s g u n h := by
  classical
  induction n generalizing h w with
  | zero =>
    constructor
    · rintro rfl
      refine ⟨fun _ => default, fun t short => ?_, rfl⟩
      rw [List.length_append] at short
      omega
    · rintro ⟨u, -, rfl⟩
      rfl
  | succ n ih =>
    have below (b : V) : (h ++ [b]).length + n = T := by
      rw [List.length_append, List.length_singleton]
      omega
    constructor
    · rintro ⟨i, hi, a, ok, c, sub, rfl⟩
      choose v good eq using fun b => (ih (h ++ [b]) (below b) (c b)).mp (sub b)
      let u (t : List V) : V := if t = h then a else v ((t[h.length]?).getD default) t
      have at_h : u h = a := ite_eq_left rfl
      have under (b : V) (t : List V) : u (h ++ b :: t) = v b (h ++ b :: t) := by
        have ne : h ++ b :: t ≠ h := fun e => by simpa using congrArg List.length e
        simp only [u, ite_eq_right ne]
        simp
      refine ⟨u, fun t short => ?_, ?_⟩
      · cases t with
        | nil =>
          rw [List.append_nil, at_h]
          exact ok
        | cons b t =>
          rw [under]
          have answer := good b t (by simpa using short)
          simpa using answer
      · have child (b : V) : c b = wins s g u n (h ++ [b]) := by
          rw [eq b]
          funext E
          refine propext (wins_congr E n _ fun t => ?_)
          simpa using (under b t).symm
        rw [wins_succ u n hi, at_h]
        simp only [child]
    · rintro ⟨u, ok, rfl⟩
      have short : h.length < T := by omega
      refine ⟨⟨h.length, short⟩, rfl, u h, by simpa using ok [] (by simpa using short),
        fun b => wins s g u n (h ++ [b]), fun b => (ih _ (below b) _).mpr ⟨u, fun t lt => ?_, rfl⟩,
        wins_succ u n rfl⟩
      have answer := ok (b :: t) (by simpa using lt)
      simpa using answer

end Spectrum

/-- A group is minimal at a table exactly if it succeeds and no removal of a single step does. -/
theorem minimalAt_iff (s : Fin T → V) (g : List V → Bool) (u : List V → V) (D : Finset (Fin T)) :
    MinimalAt s g u D ↔ PathAt s g u D ∧ ∀ i ∈ D, ¬ PathAt s g u (D.erase i) := by
  classical
  constructor
  · rintro ⟨pass, least⟩
    exact ⟨pass, fun i hi p => Finset.notMem_erase i D (least _ (Finset.erase_subset _ _) p hi)⟩
  · rintro ⟨pass, drop⟩
    refine ⟨pass, fun E sub p i hi => by_contra fun out => drop i hi ?_⟩
    obtain ⟨x, win, path⟩ := p
    exact ⟨x, win, fun j => (path j).imp_left fun hj =>
      Finset.mem_erase.mpr ⟨fun eq => out (eq ▸ hj), sub hj⟩⟩

/-- Only the answers at histories shorter than the run matter for a group. -/
theorem pathAt_congr {s : Fin T → V} {g : List V → Bool} {u w : List V → V}
    (same : ∀ h : List V, h.length < T → u h = w h) (E : Finset (Fin T)) :
    PathAt s g u E ↔ PathAt s g w E := by
  refine exists_congr fun x => and_congr_right fun _ => forall_congr' fun i => ?_
  rw [same _ ((length_before_nil x i).trans_lt i.isLt)]

/-- The pass finds the vectors of all tables, and the two tests can be read from them. -/
theorem spectrum_test : SpectrumTest := by
  have pass {V : Type} [Inhabited V] {T : ℕ} (A : List V → V → Prop) (s : Fin T → V)
      (g : List V → Bool) (w : Finset (Fin T) → Prop) : w ∈ spectra A s g T [] ↔
        ∃ u : List V → V, (∀ h : List V, h.length < T → A h (u h)) ∧
          w = fun E => PathAt s g u E := by
    rw [Spectrum.mem_iff T [] (Nat.zero_add T) w]
    refine exists_congr fun u => and_congr Iff.rfl ?_
    rw [show Spectrum.wins s g u T [] = fun E => PathAt s g u E from
      funext fun E => propext (Spectrum.wins_root u E)]
  refine ⟨pass, minimalAt_iff, fun {V _ T} K s g D => ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · rintro ⟨u, valid, minimal⟩
    exact ⟨_, (pass _ s g _).mpr ⟨u, valid.1, rfl⟩, (minimalAt_iff s g u D).mp minimal⟩
  · rintro ⟨w, mem, win, drop⟩
    obtain ⟨u, ok, rfl⟩ := (pass _ s g w).mp mem
    let v (h : List V) : V := if h.length < T then u h else default
    have same (h : List V) (lt : h.length < T) : v h = u h := ite_eq_left lt
    refine ⟨v, ⟨fun h lt => ?_, fun h le => ite_eq_right (not_lt.mpr le)⟩,
      (minimalAt_iff s g v D).mpr ⟨(pathAt_congr same D).mpr win, fun i hi small =>
        drop i hi ((pathAt_congr same _).mp small)⟩⟩
    rw [same h lt]
    exact ok h lt
  · rintro ⟨u, valid, minimal⟩
    exact ⟨_, (pass _ s g _).mpr ⟨u, valid, rfl⟩, (minimalAt_iff s g u D).mp minimal⟩
  · rintro ⟨w, mem, win, drop⟩
    obtain ⟨u, ok, rfl⟩ := (pass _ s g w).mp mem
    exact ⟨u, ok, (minimalAt_iff s g u D).mpr ⟨win, drop⟩⟩

end WhichStep.Joint
