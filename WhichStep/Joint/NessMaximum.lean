module

public import WhichStep.Joint.NessRate
public import WhichStep.Replay.RankedAnswers

/-! # One priority sampler attains all NESS list bounds

At each depth, give the recorded token the initial interval of every row.
The joint event then uses the shortest required interval, at every depth.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability Structural
open Replay Basic.Sampling

variable {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {g : List V → Bool}
    {S : Finset (Fin T)} {K : TokenKernel V} {s : Fin T → V} {b : Fin T → ℝ}

/-- Put the observed answer first, independently of the history at that depth. -/
theorem priority_sampler (hK : IsRowStochastic K) (s : Fin T → V) :
    ∃ f : List V → ℝ → V, IsSampler K T uniformRank f ∧ ∀ i : Fin T,
      ∀ h : List V, h.length = i.val → ∀ z ∈ Set.Ico (0 : ℝ) (K h (s i)), f h z = s i := by
  classical
  let key (h : List V) := if lt : h.length < T then s ⟨h.length, lt⟩ else default
  let score (h : List V) (a : V) : ℝ := if a = key h then 1 else 0
  choose f ranked using fun h => Replay.exists_ranks (hK h) (score h)
  refine ⟨f, ⟨fun h => (ranked h).fibres, fun h _ => (ranked h).law⟩, ?_⟩
  intro i h len z hz
  have eq : key h = s i := by
    dsimp [key]
    rw [dite_eq_left (len.trans_lt i.isLt)]
    exact congrArg s (Fin.ext len)
  have high (a : V) : 1 ≤ score h a ↔ a = s i := by
    by_cases is : a = s i <;> simp [score, eq, is]
  have mass : eventMass (K h) {a | 1 ≤ score h a} = K h (s i) := by
    simp [eventMass_def, high]
  apply (high _).mp
  apply ((ranked h).reach z ⟨hz.1, hz.2.trans_le ((hK h).le_one _)⟩ 1).mpr
  rw [mass]
  exact hz.2

/-- The common sampler realizes the entire box of minimum required ranks. -/
theorem ness_rate_ge {f : List V → ℝ → V} (hK : IsRowStochastic K)
    (hf : IsSampler K T uniformRank f)
    (first : ∀ i : Fin T, ∀ h : List V, h.length = i.val →
      ∀ z ∈ Set.Ico (0 : ℝ) (K h (s i)), f h z = s i)
    (fail : g (List.ofFn s) = false) (minima : RowMinima K s S b)
    {ν : Type} {W : ν → Type}
    {N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)}
    (list : ∀ u, ClosedList g S u → NessList N S u) :
    nessCeiling K s g S b ≤ onRun uniformRank f s (NessList N S) := by
  classical
  unfold nessCeiling
  split
  case isFalse => exact measureReal_nonneg
  rename_i good
  let F := {w | rollout f [] T w = s}
  let law := ProbabilityTheory.cond (tapeLaw uniformRank T) F
  let E := {w : Fin T → ℝ | NessList N S (response f w)}
  let B := fun i => Set.Ico (0 : ℝ) (b i)
  choose h req eq least using minima
  have mass : (tapeLaw uniformRank T).real (Set.univ.pi B) = ∏ i, b i := by
    rw [tape_box]
    refine Finset.prod_congr rfl fun i _ => ?_
    change uniformRank.real (Set.Ico (0 : ℝ) (b i)) = b i
    rw [← eq, uniformRank_real_Ico le_rfl ((hK _).1 _) ((hK _).le_one _), sub_zero]
  have answer {w : Fin T → ℝ} (hw : w ∈ Set.univ.pi B) (i : Fin T)
      (k : List V) (want : Requested s S i k) : f k (w i) = s i := by
    have val : w i ∈ Set.Ico (0 : ℝ) (b i) := hw i (Set.mem_univ _)
    exact first i k want.length _ ⟨val.1, val.2.trans_le (least i k want)⟩
  have subset : Set.univ.pi B ⊆ F :=
    fun _ hw => (rollout_eq_iff _ _ _ _ _).mpr fun i => answer hw i _ (.inl rfl)
  have cover : Set.univ.pi B ≤ᵐ[law] E := by
    filter_upwards [ae_legal (s := s) hf] with w ok hw
    apply list
    refine (closed_iff_protects ok fail).mpr fun x agree => ⟨good x agree, ?_⟩
    intro i hi
    rw [response_at]
    exact answer hw i _ (.inr ⟨hi, x, agree, rfl⟩)
  calc
    _ = (tapeLaw uniformRank T).real (F ∩ Set.univ.pi B) / (tapeLaw uniformRank T).real F := by
      rw [Set.inter_eq_right.mpr subset, mass, show (tapeLaw uniformRank T).real F = _
        from run_probability hf s]
    _ = law.real (Set.univ.pi B) :=
      (measureReal_cond_eq_div _ (measurableFibres_rollout f hf.fibres [] T s) _).symm
    _ ≤ law.real E := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae cover)

/-- The posterior list probability has a sharp product formula. -/
theorem ness_maximum : NessMaximum := by
  intro V _ _ _ T K hK s _
  obtain ⟨f, hf, first⟩ := priority_sampler hK s
  refine ⟨f, hf, ?_⟩
  intro g fail S
  refine ⟨exists_row_minima K s S, fun b minima => ⟨?_, ?_⟩⟩
  · intro Ω inst μ prob d hd ν W M ref fin
    exact ness_rate_le hd fail minima ref fin
  obtain ⟨N, ref, fin, h⟩ := ness_list_refinement g S
  exact ⟨_, _, N, ref, fin, le_antisymm (ness_rate_le hf fail minima ref fin)
    (ness_rate_ge hK hf first fail minima fun u => (h u).1.mpr),
    fun u list => (h u).2 ((h u).1.mp list)⟩

end WhichStep.Joint
