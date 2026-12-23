module

public import WhichStep.Joint.NessExamplesStatement
public import WhichStep.Joint.NessGroupMaximum

/-! # Proofs for the two examples of NESS lists

The general part turns the sharp bounds for one list and for one group into greatest elements of
the set of attainable probabilities. The same holds for the agreement at one step. The examples
then only need the least probabilities at the requested histories.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Replay Basic.Sampling

section General

variable {V : Type} {T : ℕ} {K : TokenKernel V} {s : Fin T → V} {g : List V → Bool}
    {S : Finset (Fin T)} {i : Fin T} {h : List V}

/-- A step outside the list is asked for its recorded token only at the recorded history. -/
theorem requested_out (out : i ∉ S) : Requested s S i h ↔ h = before [] s i :=
  ⟨fun q => q.resolve_right fun q => out q.1, .inl⟩

/-- The least probability at a step is determined by one requested history that attains it. -/
theorem RowMinima.eq_of {b : Fin T → ℝ} {m : ℝ} (minima : RowMinima K s S b)
    (want : Requested s S i h) (val : K h (s i) = m)
    (least : ∀ k, Requested s S i k → m ≤ K k (s i)) : b i = m := by
  obtain ⟨k, req, eq, low⟩ := minima i
  exact le_antisymm ((low h want).trans_eq val) ((least k req).trans_eq eq)

/-- The recorded history is the only one that matters for a step outside the list. -/
theorem RowMinima.eq_out {b : Fin T → ℝ} (minima : RowMinima K s S b) (out : i ∉ S) :
    b i = K (before [] s i) (s i) :=
  minima.eq_of (.inl rfl) rfl fun k req => by rw [(requested_out out).mp req]

variable [Fintype V] [Inhabited V]

omit [Fintype V] in
/-- The conditional probability that step `i` repeats the recorded token at every requested
history. It is the mass of the common part of these events divided by the factual mass. -/
theorem keep_probability {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : List V → Ω → V} (hf : IsSampler K T μ f) (hs : Observed K s) (i : Fin T)
    (S : Finset (Fin T)) :
    onRun μ f s (fun u => ∀ h, Requested s (insert i S) i h → u h = s i) =
      keepRate μ s ∅ f i S := by
  classical
  let F := {w | rollout f [] T w = s}
  have obs : F = Set.univ.pi (factualRow s f) := by
    ext w
    simp only [F, factualRow, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
      rollout_eq_iff]
  have row : 0 < μ.real (factualRow s f i) := by
    rw [factual_mass hf]
    exact hs i
  have pos : 0 < (tapeLaw μ T).real F := by
    rw [show F = _ from obs, tape_box]
    exact Finset.prod_pos fun j _ => by rw [factual_mass hf]; exact hs j
  have eq : F ∩ {w | ∀ h, Requested s (insert i S) i h → response f w h = s i} =
      Set.univ.pi (Function.update (factualRow s f) i (keepRow s ∅ f i S)) := by
    ext w
    rw [mem_tape_update keepRow_subset, ← obs, Set.mem_inter_iff, ← keepRow_response]
    exact and_congr_right fun _ => ⟨fun a => ⟨Finset.notMem_empty i, a⟩, fun a => a.2⟩
  rw [onRun, measureReal_cond_eq_div _ (measurableFibres_rollout f hf.fibres [] T s)]
  apply (div_eq_iff pos.ne').mpr
  refine (congrArg (tapeLaw μ T).real eq).trans ?_
  rw [tape_update _ row, ← obs, mul_comm]
  rfl

/-- **The greatest agreement at one listed step.** It is the least probability of the recorded
token at a requested history, divided by the factual probability. -/
theorem agreement_greatest (hK : IsRowStochastic K) (hs : Observed K s) (mem : i ∈ S)
    {b : Finset (Fin T) → Fin T → ℝ} (minima : ∀ A, RowMinima K s A (b A)) :
    IsGreatest (attainable K s fun u => ∀ h, Requested s S i h → u h = s i)
      (b S i / K (before [] s i) (s i)) := by
  have eq : insert i S = S := Finset.insert_eq_of_mem mem
  have value : keepProb K s ∅ b i S = b S i / K (before [] s i) (s i) := by
    rw [keepProb, ite_eq_right (Finset.notMem_empty i), eq]
  obtain ⟨f, hf, first⟩ := priority_sampler hK s
  constructor
  · refine ⟨ℝ, inferInstance, uniformRank, f, inferInstance, hf, ?_⟩
    have h := keep_probability hf hs i S
    rw [eq] at h
    rw [h, priority_rate hK hf first minima, value]
  · rintro _ ⟨Ω, inst, μ, d, prob, hd, rfl⟩
    have h := keep_probability hd hs i S
    rw [eq] at h
    rw [h, ← value]
    exact keepRate_bound hd minima

variable [Nontrivial V]

/-- **The greatest probability of one complete list** over samplers and refinements. -/
theorem nessValues_list (hK : IsRowStochastic K) (hs : Observed K s)
    (fail : g (List.ofFn s) = false) {b : Fin T → ℝ} (minima : RowMinima K s S b) :
    IsGreatest (nessValues K s g fun N => NessList N S) (nessCeiling K s g S b) := by
  obtain ⟨f, hf, h⟩ := ness_maximum hK hs
  obtain ⟨upper, ν, W, N, ref, fin, eq, _⟩ := (h fail S).2 b minima
  refine ⟨⟨ν, W, N, ref, fin, ℝ, inferInstance, uniformRank, f, inferInstance, hf, eq⟩, ?_⟩
  rintro _ ⟨ν', W', N', ref', fin', Ω, inst, μ, d, prob, hd, rfl⟩
  exact upper hd ref' fin'

/-- **The greatest probability of clearing a group** over samplers and refinements. -/
theorem nessValues_clear (hK : IsRowStochastic K) (hs : Observed K s)
    (fail : g (List.ofFn s) = false) (D : Finset (Fin T))
    {b : Finset (Fin T) → Fin T → ℝ} (minima : ∀ A, RowMinima K s A (b A)) :
    IsGreatest (nessValues K s g fun N => NessClear N D)
      (clearChance s g (keepProb K s D b) (List.finRange T) ∅) := by
  obtain ⟨f, hf, h⟩ := ness_group_maximum hK hs
  obtain ⟨upper, N, ref, fin, eq⟩ := (h fail D).2 b minima
  refine ⟨⟨_, _, N, ref, fin, ℝ, inferInstance, uniformRank, f, inferInstance, hf, eq⟩, ?_⟩
  rintro _ ⟨ν', W', N', ref', fin', Ω, inst, μ, d, prob, hd, rfl⟩
  exact upper hd ref' fin'

/-- The empty list is impossible if some assignment succeeds. -/
theorem no_empty_list (hK : IsRowStochastic K) (hs : Observed K s)
    (fail : g (List.ofFn s) = false) {x : Fin T → V} (win : g (List.ofFn x) = true) :
    ¬ RealizesNess g (∅ : Finset (Fin T)) (PossibleOnRun K s) := by
  intro real
  have h := ((joint_ness_lists hK hs fail ∅).1.mp real x fun i hi =>
    absurd hi (Finset.notMem_empty i)).1
  rw [win] at h
  cases h

end General

/-! ### Three bits -/

section Three

variable {K : TokenKernel Bool}

/-- The histories before the three steps. -/
private theorem early (x : Fin 3 → Bool) :
    before [] x 0 = [] ∧ before [] x 1 = [x 0] ∧ before [] x 2 = [x 0, x 1] := ⟨rfl, rfl, rfl⟩

/-- The recorded run `0, 0, 0`. -/
private abbrev o : Fin 3 → Bool := fun _ => false

/-- The second step is asked at both histories of length one if it is on the list. -/
private theorem ask_one {S : Finset (Fin 3)} (mem : 1 ∈ S) (free : 0 ∉ S) (h : List Bool) :
    Requested o S 1 h ↔ h = [false] ∨ h = [true] := by
  constructor
  · rintro (rfl | ⟨_, x, _, rfl⟩)
    · exact .inl rfl
    · rw [(early x).2.1]
      cases x 0 <;> simp
  · rintro (rfl | rfl)
    · exact .inl rfl
    · refine .inr ⟨mem, ![true, false, false], fun j hj => ?_, rfl⟩
      fin_cases j
      · exact (free hj).elim
      · rfl
      · rfl

/-- With the second step on the list the third one is asked at two histories. -/
private theorem ask_two {S : Finset (Fin 3)} (one : 1 ∈ S) (mem : 2 ∈ S) (free : 0 ∉ S)
    (h : List Bool) : Requested o S 2 h ↔ h = [false, false] ∨ h = [true, false] := by
  constructor
  · rintro (rfl | ⟨_, x, agree, rfl⟩)
    · exact .inl rfl
    · rw [(early x).2.2, agree 1 one]
      cases x 0 <;> simp
  · rintro (rfl | rfl)
    · exact .inl rfl
    · refine .inr ⟨mem, ![true, false, false], fun j hj => ?_, rfl⟩
      fin_cases j
      · exact (free hj).elim
      · rfl
      · rfl

/-- Without the second step on the list the third one is asked at all four histories. -/
private theorem ask_all {S : Finset (Fin 3)} (one : 1 ∉ S) (mem : 2 ∈ S) (free : 0 ∉ S)
    (h : List Bool) : Requested o S 2 h ↔ ∃ a b, h = [a, b] := by
  constructor
  · rintro (rfl | ⟨_, x, _, rfl⟩)
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, (early x).2.2⟩
  · rintro ⟨a, b, rfl⟩
    refine .inr ⟨mem, ![a, b, false], fun j hj => ?_, rfl⟩
    fin_cases j
    · exact (free hj).elim
    · exact (one hj).elim
    · rfl

/-- The least probabilities if both later steps are listed. -/
private theorem both_minima (record : ∀ i, K (before [] o i) false = 2 / 3)
    (one : K [true] false = 1 / 3) (two : K [true, false] false = 1 / 3) {b : Fin 3 → ℝ}
    (minima : RowMinima K o {1, 2} b) : b 0 = 2 / 3 ∧ b 1 = 1 / 3 ∧ b 2 = 1 / 3 := by
  refine ⟨(minima.eq_out (by decide)).trans (record 0),
    minima.eq_of ((ask_one (by decide) (by decide) _).mpr (.inr rfl)) one fun k req => ?_,
    minima.eq_of ((ask_two (by decide) (by decide) (by decide) _).mpr (.inr rfl)) two
      fun k req => ?_⟩
  · rcases (ask_one (by decide) (by decide) _).mp req with rfl | rfl
    · exact le_of_le_of_eq (by norm_num) (record 1).symm
    · exact one.ge
  · rcases (ask_two (by decide) (by decide) (by decide) _).mp req with rfl | rfl
    · exact le_of_le_of_eq (by norm_num) (record 2).symm
    · exact two.ge

/-- The ceiling of a list that fixes the failure, for a record with three equal masses. -/
private theorem ceiling {g : List Bool → Bool} (record : ∀ i, K (before [] o i) false = 2 / 3)
    {S : Finset (Fin 3)} (fixes : FixesFailure o g S) (b : Fin 3 → ℝ) :
    nessCeiling K o g S b = b 0 * b 1 * b 2 / (8 / 27) := by
  rw [nessCeiling, ite_eq_left fixes, Fin.prod_univ_three, Fin.prod_univ_three, record 0,
    record 1, record 2]
  norm_num

/-- The recorded run has positive probability. -/
private theorem observed_three (record : ∀ i, K (before [] o i) false = 2 / 3) : Observed K o :=
  fun i => by
    change 0 < K (before [] o i) false
    rw [record i]
    norm_num

/-- The first example. -/
theorem ness_product : NessProduct := by
  intro K hK s g record one two
  have hs : Observed K s := observed_three record
  have fixes : FixesFailure s g {1, 2} := by
    intro x agree
    change (x 1 || x 2) = false
    rw [agree 1 (by decide), agree 2 (by decide)]
    rfl
  obtain ⟨b, minima⟩ := Classical.axiomOfChoice (exists_row_minima K s)
  obtain ⟨b0, b1, b2⟩ := both_minima record one two (minima {1, 2})
  refine ⟨fixes, ask_one (by decide) (by decide),
    ask_two (by decide) (by decide) (by decide), fun i hi => ?_, ?_⟩
  · have h := agreement_greatest hK hs hi minima
    have eq : b {1, 2} i / K (before [] s i) (s i) = 1 / 2 := by
      change b {1, 2} i / K (before [] s i) false = 1 / 2
      rw [record i]
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [b1]; norm_num
      · rw [Finset.mem_singleton.mp hi, b2]; norm_num
    rwa [eq] at h
  · have h := nessValues_list (g := g) hK hs rfl (minima {1, 2})
    rw [ceiling record fixes, b0, b1, b2] at h
    norm_num at h ⊢
    exact h

/-- The second example. -/
theorem ness_gain : NessGain := by
  intro K hK s g record eleven one zeroOne two
  have hs : Observed K s := observed_three record
  have fix1 : ∀ S : Finset (Fin 3), 1 ∈ S → FixesFailure s g S := by
    intro S mem x agree
    change (x 1 && x 2) = false
    rw [agree 1 mem]
    rfl
  have fix2 : ∀ S : Finset (Fin 3), 2 ∈ S → FixesFailure s g S := by
    intro S mem x agree
    change (x 1 && x 2) = false
    rw [agree 2 mem, Bool.and_comm]
    rfl
  have loose : ¬ FixesFailure s g ∅ := fun h => by
    have := h (fun _ => true) fun i hi => absurd hi (Finset.notMem_empty i)
    cases this
  have first {b : Fin 3 → ℝ} (minima : RowMinima K s {1} b) :
      b 0 = 2 / 3 ∧ b 1 = 1 / 3 ∧ b 2 = 2 / 3 := by
    refine ⟨(minima.eq_out (by decide)).trans (record 0),
      minima.eq_of ((ask_one (by decide) (by decide) _).mpr (.inr rfl)) one fun k req => ?_,
      (minima.eq_out (by decide)).trans (record 2)⟩
    rcases (ask_one (by decide) (by decide) _).mp req with rfl | rfl
    · exact le_of_le_of_eq (by norm_num) (record 1).symm
    · exact one.ge
  have second {b : Fin 3 → ℝ} (minima : RowMinima K s {2} b) :
      b 0 = 2 / 3 ∧ b 1 = 2 / 3 ∧ b 2 = 1 / 3 := by
    refine ⟨(minima.eq_out (by decide)).trans (record 0),
      (minima.eq_out (by decide)).trans (record 1),
      minima.eq_of ((ask_all (by decide) (by decide) (by decide) _).mpr ⟨true, false, rfl⟩) two
        fun k req => ?_⟩
    obtain ⟨a, b, rfl⟩ := (ask_all (by decide) (by decide) (by decide) _).mp req
    change 1 / 3 ≤ K [a, b] false
    cases a <;> cases b
    · exact le_of_le_of_eq (by norm_num) (record 2).symm
    · exact zeroOne.ge
    · exact two.ge
    · rw [eleven]; norm_num
  have keep (b : Finset (Fin 3) → Fin 3 → ℝ) (minima : ∀ S, RowMinima K s S (b S)) :
      keepProb K s {0} b 0 ∅ = 0 ∧ keepProb K s {0} b 1 ∅ = 1 / 2 ∧
        keepProb K s {0} b 2 ∅ = 1 / 2 := by
    have m1 : b (insert 1 ∅) 1 = 1 / 3 := (first (minima {1})).2.1
    have m2 : b (insert 2 ∅) 2 = 1 / 3 := (second (minima {2})).2.2
    have r1 : K (before [] s 1) (s 1) = 2 / 3 := record 1
    have r2 : K (before [] s 2) (s 2) = 2 / 3 := record 2
    refine ⟨by rw [keepProb, ite_eq_left (by decide)], ?_, ?_⟩
    · rw [keepProb, ite_eq_right (by decide), m1, r1]
      norm_num
    · rw [keepProb, ite_eq_right (by decide), m2, r2]
      norm_num
  obtain ⟨b, minima⟩ := Classical.axiomOfChoice (exists_row_minima K s)
  refine ⟨?_, ?_, ?_, no_empty_list hK hs rfl (x := fun _ => true) rfl, keep, fix1 {1} (by decide),
    fix2 {2} (by decide), ?_⟩
  · have h := nessValues_list (g := g) hK hs rfl (minima {1})
    obtain ⟨b0, b1, b2⟩ := first (minima {1})
    rw [ceiling record (fix1 {1} (by decide)), b0, b1, b2] at h
    norm_num at h ⊢
    exact h
  · have h := nessValues_list (g := g) hK hs rfl (minima {2})
    obtain ⟨b0, b1, b2⟩ := second (minima {2})
    rw [ceiling record (fix2 {2} (by decide)), b0, b1, b2] at h
    norm_num at h ⊢
    exact h
  · have h := nessValues_list (g := g) hK hs rfl (minima {1, 2})
    obtain ⟨b0, b1, b2⟩ := both_minima record one two (minima {1, 2})
    rw [ceiling record (fix1 {1, 2} (by decide)), b0, b1, b2] at h
    norm_num at h ⊢
    exact h
  · have h := nessValues_clear (g := g) hK hs rfl {0} minima
    obtain ⟨p0, p1, p2⟩ := keep b minima
    have last (S : Finset (Fin 3)) (good : FixesFailure s g S) (p) :
        clearChance s g p [] S = 1 := by rw [clearChance, ite_eq_left good]
    have none (p) : clearChance s g p [] ∅ = 0 := by rw [clearChance, ite_eq_right loose]
    have missed : clearChance s g (keepProb K s {0} b) [2] ∅ = 1 / 2 := by
      rw [clearChance, p2, last _ (fix2 _ (by decide)), none]
      ring
    have kept : clearChance s g (keepProb K s {0} b) [2] (insert 1 ∅) = 1 := by
      rw [clearChance, last _ (fix1 _ (by decide)), last _ (fix1 _ (by decide))]
      ring
    have later : clearChance s g (keepProb K s {0} b) [1, 2] ∅ = 3 / 4 := by
      rw [clearChance, p1, kept, missed]
      norm_num
    have scan : clearChance s g (keepProb K s {0} b) (List.finRange 3) ∅ = 3 / 4 := by
      rw [show List.finRange 3 = [0, 1, 2] from rfl, clearChance, p0, later]
      ring
    rwa [scan] at h

end Three

/-! ### Two steps that always give zero -/

/-- The third example. -/
theorem no_common_refinement : NoCommonRefinement := by
  unfold NoCommonRefinement
  intro s g K
  have hK : IsRowStochastic K := by
    intro h
    refine ⟨fun b => ?_, ?_⟩
    · change 0 ≤ if b = true then (0 : ℝ) else 1
      split <;> norm_num
    · rw [Fintype.sum_bool]
      norm_num [K]
  have hs : Observed K s := fun i => by norm_num [K, s]
  have empty := no_empty_list (g := g) hK hs rfl (x := fun _ => true) rfl
  have list (i j : Fin 2) (ne : i ≠ j) : RealizesNess g {j} (Sure K s) := by
    refine (joint_ness_lists hK hs rfl {j}).2.mpr fun x agree => ⟨?_, fun k _ b ok => ?_⟩
    · have low : x j = false := agree j (Finset.mem_singleton_self j)
      change (x 0 && x 1) = false
      fin_cases j
      · rw [show x 0 = false from low]; rfl
      · rw [show x 1 = false from low, Bool.and_comm]; rfl
    · cases b with
      | false => rfl
      | true => exact absurd ok.1 (by norm_num [K])
  refine ⟨fun i j ne => ⟨list i j ne, ?_⟩, empty, ?_⟩
  · obtain ⟨ν, W, N, ref, fin, sure⟩ := list i j ne
    refine ⟨ν, W, N, ref, fin, fun hf => (sure hf).mono fun w h => h.clears ?_⟩
    intro k hk
    rw [Finset.mem_singleton.mp hk]
    simpa using ne.symm
  · rintro ⟨ν, W, N, ref, fin, pos⟩
    obtain ⟨u, ok, clear⟩ := (possible_iff hK s _).mp pos
    obtain ⟨S, sub, eq⟩ := clear.list
    have none : S = ∅ := by simpa using sub
    rw [none] at eq
    exact empty ⟨ν, W, N, ref, fin, (possible_iff hK s _).mpr ⟨u, ok, eq⟩⟩

end WhichStep.Joint
