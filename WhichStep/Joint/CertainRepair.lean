module

public import WhichStep.Joint.CertainRepairStatement
public import WhichStep.Joint.Certainty
public import WhichStep.Joint.NessRate
public import WhichStep.Replay.BlameCorollaries
public import WhichStep.Replay.Revival

/-! # A replay is certain exactly if fresh reruns are

If every supported continuation of the edited history has the same grade, so has every replay,
since a replay continues with supported answers. For the converse take a sampler on which the
chance of the replay equals the chance of fresh reruns.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Replay Structural

section Values

variable {V : Type} [Fintype V] {K : TokenKernel V}

/-- The chance of success is one, or zero, exactly if all supported continuations agree. -/
theorem value_eq_iff (hK : IsRowStochastic K) (g : List V → Bool) (n : ℕ) (h : List V)
    (b : Bool) : value K (indicator g) n h = asReal b ↔
      ∀ y : Fin n → V, 0 < traceMass K h n y → g (h ++ List.ofFn y) = b := by
  have law := isProbVec_traceMass hK h n
  have zero (c : Bool) : ∑ y : Fin n → V, traceMass K h n y *
      asReal (if g (h ++ List.ofFn y) = c then false else true) = 0 ↔
      ∀ y : Fin n → V, 0 < traceMass K h n y → g (h ++ List.ofFn y) = c := by
    rw [Finset.sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (law.nonneg y)
      (by unfold asReal; split <;> norm_num)]
    refine forall_congr' fun y => ?_
    simp only [Finset.mem_univ, true_implies, mul_eq_zero]
    constructor
    · rintro (h0 | h1) pos
      · exact absurd h0 pos.ne'
      · by_contra ne
        rw [ite_eq_right ne] at h1
        exact one_ne_zero h1
    · intro all
      rcases (law.nonneg y).eq_or_lt with h0 | pos
      · exact .inl h0.symm
      · exact .inr (by rw [ite_eq_left (all pos)]; rfl)
  rw [← zero b]
  change ∑ y : Fin n → V, traceMass K h n y * asReal (g (h ++ List.ofFn y)) = asReal b ↔ _
  cases b with
  | false =>
    refine iff_of_eq (congrArg (· = (0 : ℝ)) (Finset.sum_congr rfl fun y _ => ?_))
    cases g (h ++ List.ofFn y) <;> rfl
  | true =>
    have split : ∑ y : Fin n → V, traceMass K h n y * asReal (g (h ++ List.ofFn y)) +
        ∑ y : Fin n → V, traceMass K h n y *
          asReal (if g (h ++ List.ofFn y) = true then false else true) = 1 := by
      rw [← Finset.sum_add_distrib, ← law.sum_eq_one]
      refine Finset.sum_congr rfl fun y _ => ?_
      cases g (h ++ List.ofFn y) <;> simp [asReal]
    change _ = (1 : ℝ) ↔ _
    constructor <;> intro eq <;> linarith

end Values

variable {V : Type} {T : ℕ} {K : TokenKernel V} {s : Fin T → V}

/-- A replay after an edit continues with supported answers. -/
theorem replay_supported [Inhabited V] {Ω : Type} {f : List V → Ω → V} {w : Fin T → Ω}
    (valid : Legal K s (response f w)) (t : Fin T) (a : V) :
    0 < traceMass K (before [] s t ++ [a]) (T - (t + 1))
      (rollout f (before [] s t ++ [a]) (T - (t + 1)) fun i => w ⟨t + 1 + i, by omega⟩) := by
  rw [traceMass_prod]
  refine Finset.prod_pos fun i _ => ?_
  have len : (before (before [] s t ++ [a]) (rollout f (before [] s t ++ [a]) (T - (t + 1))
      fun i => w ⟨t + 1 + i, by omega⟩) i).length = t + 1 + i := by
    simp only [before, List.length_append, List.length_take, List.length_ofFn,
      List.length_singleton, List.length_nil]
    omega
  have short := i.isLt
  have own := (rollout_eq_iff f (before [] s t ++ [a]) (T - (t + 1))
    (fun i => w ⟨t + 1 + i, by omega⟩) _).mp rfl i
  have allowed := (valid.1 _ (len.trans_lt (by omega))).1
  rw [response, dite_eq_left (len.trans_lt (by omega))] at allowed
  rw [← own]
  convert allowed using 4
  exact Fin.ext len.symm

/-- Certainty of one replay, for every sampler and in every refinement. -/
theorem certain_repair : CertainRepair := by
  classical
  intro V _ _ T K hK s hs g t a ne b
  refine ⟨value_eq_iff hK g _ _ b, fun {ν W} N ref => ?_⟩
  constructor
  · intro sure
    obtain ⟨Ω, _, μ, f, _, hf, means⟩ := blameRangeAttained hK (indicator g) s hs
      (rerunBlame K (indicator g) s) fun r c _ => rerunBlame_mem hK _ hs r c
    rw [← means t a ne, ← same_mean ref μ f s t a]
    have pos : tapeLaw μ T {w | rollout f [] T w = s} ≠ 0 := by
      intro zero
      have mass := run_probability hf s
      rw [measureReal_def, zero, ENNReal.toReal_zero] at mass
      exact (Finset.prod_pos fun i _ => hs i).ne mass
    have := ProbabilityTheory.cond_isProbabilityMeasure (μ := tapeLaw μ T) pos
    rw [integral_congr_ae ((sure hf).mono fun w (h : N.solve (response f w)
      (extend (edit t a)) (.inl none) = b) => congrArg asReal h), integral_const, probReal_univ,
      one_smul]
  · intro same Ω _ μ _ f hf
    have all := (value_eq_iff hK g _ _ b).mp same
    filter_upwards [ae_legal (s := s) hf, ProbabilityTheory.ae_cond_mem
      (measurableFibres_rollout f hf.fibres [] T s)] with w valid run
    rw [same_edit ref, ofFn_rollout_changed run t a]
    exact all _ (replay_supported valid t a)

/-- An accepted edit of one step makes this step a final cause. -/
theorem certain_cause : CertainCause := by
  intro V _ _ T K s g fail t a win v Ω _ μ _ f hf
  refine (ae_legal hf).mono fun w valid => ?_
  refine (fixed_true v g {t} _).mpr ⟨Finset.card_singleton t, ?_⟩
  refine (pass_iff_edited valid fail {t}).mpr ⟨_, win, fun i changed => ?_⟩
  by_contra other
  exact changed.1 (Function.update_of_ne (by simpa using other) _ _)

/-- The refinement that blames every step rules out every final acquittal. -/
theorem never_spared : NeverSpared := by
  have all {V : Type} [Nontrivial V] {T : ℕ} (g : List V → Bool) :
      ∃ (ν : Type) (W : ν → Type)
        (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
        Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧
          ∀ u, AllLists N Finset.univ u := by
    obtain ⟨ν, W, N, ref, lists⟩ := list_refinement g fun _ => (Finset.univ : Finset (Fin T))
    refine ⟨ν, W, N, ref, fun u => (lists u).mpr ?_⟩
    have empty : group (Finset.univ : Finset (Fin T))ᶜ = fun _ => False := by
      funext x
      cases x <;> simp [group]
    rw [Pass, empty]
    exact passes_empty _ _ _ rfl
  refine ⟨all, fun {V _ _ _ T K} hK {s} hs g D ⟨i, mem⟩ v sure => ?_⟩
  obtain ⟨u, valid⟩ := exists_legal hK hs
  obtain ⟨ν, W, N, ref, lists⟩ := all (T := T) g
  rw [sure_iff hK] at sure
  exact sure u valid ν W N ref i mem (((lists u v).1 i).mpr (Finset.mem_univ i))

end WhichStep.Joint
