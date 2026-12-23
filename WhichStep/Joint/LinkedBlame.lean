module

public import WhichStep.Joint.LinkedBlameBlocks
public import WhichStep.Joint.LinkedBlameStatement
public import WhichStep.Replay.Revival

/-! # Blame and rescues when all steps may share randomness: proof

By `later_law` and `given_law` the later tokens of a run and of its replay have a joint law with the
two laws of the kernel as marginals, both over all noises and given the run up to the change. Every
such joint law occurs (`exists_linked_pair`): `looksRight_pair_iff` gives the later noises, and
`exists_first_steps` adds the first steps.

Hence both chances of `LinkedBlame` are masses of rectangles under an arbitrary joint law with these
marginals, and `rescue_mass_range` and `blame_mass_range` give their ranges.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence
open Basic.Probability (IsCoupling IsRowStochastic eventMass)
open Basic.Sampling (isCoupling_sharedNoiseTable sharedNoiseTable)
open Replay

namespace Linked

variable {V : Type} {k m : ℕ} {Ω : Type}

/-! ### All joint laws of a run and its replay -/

section Pairs

variable [Fintype V] {K : TokenKernel V}

/-- **The later tokens of a run and of its replay can have every joint law with the right
marginals.** One linked sampler gives them this joint law over all noises, and also given the run up
to the change. -/
theorem exists_linked_pair (hK : IsRowStochastic K) {x x' : Fin k → V}
    (ne : List.ofFn x ≠ List.ofFn x') {J : (Fin m → V) → (Fin m → V) → ℝ}
    (hJ : IsCoupling (traceMass K (List.ofFn x) m) (traceMass K (List.ofFn x') m) J) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure (Fin (k + m) → Ω)) (f : List V → Ω → V),
      IsProbabilityMeasure P ∧ LooksRight K 0 P f ∧
        sharedNoiseTable P (goOn f (List.ofFn x)) (goOn f (List.ofFn x')) = J ∧
        ((∀ r, 0 < K (before [] x r) (x r)) →
          sharedNoiseTable (ProbabilityTheory.cond P (start m f x)) (goOn f (List.ofFn x))
            (goOn f (List.ofFn x')) = J) := by
  obtain ⟨Ω', _, P', f', _, hP', table⟩ := (looksRight_pair_iff hK m (by simp) ne J).mpr hJ
  rw [List.length_ofFn] at hP'
  obtain ⟨Ω, inst, P, f, prob, hP, all, given⟩ := exists_first_steps hK hP'
  exact ⟨Ω, inst, P, f, prob, hP, (all _ _).trans table, fun pos => (given x pos _ _).trans table⟩

variable [MeasurableSpace Ω] {P : Measure (Fin (k + m) → Ω)} [IsProbabilityMeasure P]
  {f : List V → Ω → V}

/-- Over all noises the later tokens of a run and of its replay have the right marginals. -/
theorem isCoupling_later (hK : IsRowStochastic K) (hP : LooksRight K 0 P f) (x x' : Fin k → V) :
    IsCoupling (traceMass K (List.ofFn x) m) (traceMass K (List.ofFn x') m)
      (sharedNoiseTable P (goOn f (List.ofFn x)) (goOn f (List.ofFn x'))) := by
  have key := isCoupling_sharedNoiseTable (μ := P)
    (measurableFibres_goOn (k := k) (m := m) hP.fibres (List.ofFn x))
    (measurableFibres_goOn (k := k) (m := m) hP.fibres (List.ofFn x'))
  simpa only [later_law hK hP] using key

/-- Given the run up to the change the later tokens of a run and of its replay have the right
marginals. -/
theorem isCoupling_given (hK : IsRowStochastic K) (hP : LooksRight K 0 P f) {x x' : Fin k → V}
    (pos : ∀ r, 0 < K (before [] x r) (x r)) (same : ∀ r, before [] x' r = before [] x r) :
    IsCoupling (traceMass K (List.ofFn x) m) (traceMass K (List.ofFn x') m)
      (sharedNoiseTable (ProbabilityTheory.cond P (start m f x)) (goOn f (List.ofFn x))
        (goOn f (List.ofFn x'))) := by
  have key := isCoupling_sharedNoiseTable (μ := ProbabilityTheory.cond P (start m f x))
    (measurableFibres_goOn (k := k) (m := m) hP.fibres (List.ofFn x))
    (measurableFibres_goOn (k := k) (m := m) hP.fibres (List.ofFn x'))
  simpa only [given_law hK hP pos same, given_law hK hP pos fun _ => rfl] using key

end Pairs

/-! ### The run, its replay and the two blocks -/

section Cut

variable {f : List V → Ω → V} {n : ℕ}

/-- The noises give the first `k` tokens `x` exactly if the run starts with `x`. -/
theorem mem_start_iff (x : Fin k → V) (u : Fin (k + m) → Ω) :
    u ∈ start m f x ↔ ∀ r : Fin k, rollout f [] (k + m) u (Fin.castAdd m r) = x r := by
  have first (r : Fin k) : rollout f [] (k + m) u (Fin.castAdd m r) =
      rollout f [] k (fun i => u (Fin.castAdd m i)) r := by
    have key := rollout_prefix f [] (fun i => u (Fin.castAdd m i)) (fun i => u (Fin.natAdd k i)) r
    rwa [Fin.append_castAdd_natAdd] at key
  simp only [first, ← funext_iff]
  exact (rollout_eq_iff f [] k _ x).symm

/-- The run is `x` followed by the continuation of `x`, if it starts with `x`. -/
theorem ofFn_run {x : Fin k → V} {u : Fin (k + m) → Ω} (hu : u ∈ start m f x) :
    List.ofFn (rollout f [] (k + m) u) = List.ofFn x ++ List.ofFn (goOn f (List.ofFn x) u) := by
  have first : rollout f [] k (fun i => u (Fin.castAdd m i)) = x :=
    (rollout_eq_iff f [] k _ x).mpr hu
  have both := congrArg List.ofFn (rollout_append f [] (fun i => u (Fin.castAdd m i))
    fun i => u (Fin.natAdd k i))
  rwa [Fin.append_castAdd_natAdd, List.ofFn_fin_append, List.nil_append, first] at both

/-- The later noises can be listed from step `n + 1` on. -/
theorem ofFn_goOn (h : List V) (u : Fin (n + 1 + m) → Ω) {i : ℕ} (e : i = m)
    (hi : ∀ r : Fin i, n + 1 + r < n + 1 + m) :
    List.ofFn (rollout f h i fun r => u ⟨n + 1 + r, hi r⟩) = List.ofFn (goOn f h u) := by
  subst e
  rfl

/-- The replay is the changed history followed by its continuation. -/
theorem ofFn_replay {x x' : Fin (n + 1) → V} {a : V} (hn : n < n + 1 + m)
    (change : List.ofFn x' = (List.ofFn x).take n ++ [a]) {u : Fin (n + 1 + m) → Ω}
    (hu : u ∈ start m f x) :
    List.ofFn (rollout (changed f n a) [] (n + 1 + m) u) =
      List.ofFn x' ++ List.ofFn (goOn f (List.ofFn x') u) := by
  have past : before [] (rollout f [] (n + 1 + m) u) ⟨n, hn⟩ = (List.ofFn x).take n := by
    rw [before, List.nil_append, ofFn_run hu, List.take_append_of_le_length (by simp)]
  have key := ofFn_rollout_changed (f := f) (u := u) rfl ⟨n, hn⟩ a
  rw [past, ← change] at key
  exact key.trans (congrArg (List.ofFn x' ++ ·) (ofFn_goOn _ _ (Nat.add_sub_cancel_left _ _) _))

/-- The run is `x` followed by `c` exactly if it starts with `x` and the continuation is `c`. -/
theorem run_eq_append_iff (x : Fin k → V) (c : Fin m → V) (u : Fin (k + m) → Ω) :
    rollout f [] (k + m) u = Fin.append x c ↔ u ∈ start m f x ∧ goOn f (List.ofFn x) u = c := by
  rw [rollout_eq_iff, Fin.forall_fin_add]
  simp only [before_append_first, before_append_later, Fin.append_left, Fin.append_right, goOn,
    rollout_eq_iff]
  rfl

end Cut

end Linked

open Linked

/-- **Linked noises in all steps.** The later tokens of the run and of its replay can have every
joint law with the right marginals and no other. So the two chances have the ranges of the masses of
rectangles under such joint laws. -/
theorem linked_blame : LinkedBlame := by
  intro V _ T K hK g hg s t a ne stay change later
  obtain ⟨n, hn⟩ := t
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show n + 1 ≤ T from hn)
  -- the two histories after the step, and the later tokens of the run
  let x : Fin (n + 1) → V := fun r => s (Fin.castAdd m r)
  let c : Fin m → V := fun r => s (Fin.natAdd (n + 1) r)
  let x' : Fin (n + 1) → V := Function.update x (Fin.last n) a
  have run : Fin.append x c = s := Fin.append_castAdd_natAdd
  have takes (y : Fin (n + 1) → V) (same : ∀ r : Fin (n + 1), r.val < n → y r = x r) :
      List.ofFn y = before [] s ⟨n, hn⟩ ++ [y (Fin.last n)] := by
    apply List.ext_getElem
    · simp [before]
      omega
    · intro i hi hi'
      simp only [List.length_ofFn] at hi
      simp only [before, List.nil_append, List.getElem_ofFn, List.getElem_append, List.length_take,
        List.length_ofFn, List.getElem_take, List.getElem_singleton]
      split_ifs with early
      · exact same ⟨i, hi⟩ (early.trans_le (min_le_left _ _))
      · exact congrArg y (Fin.ext (by simp only [Fin.val_last]; omega))
  have stays : List.ofFn x = before [] s ⟨n, hn⟩ ++ [s ⟨n, hn⟩] := takes x fun _ _ => rfl
  have changes : List.ofFn x' = before [] s ⟨n, hn⟩ ++ [a] := by
    rw [takes x' fun r hr => Function.update_of_ne (Fin.ne_of_val_ne (by simpa using hr.ne)) a x]
    simp [x']
  have past : List.ofFn x' = (List.ofFn x).take n ++ [a] := by
    rw [changes, stays, List.take_append_of_le_length (by simp [before]; omega),
      List.take_of_length_le (by simp [before])]
  have differ : List.ofFn x ≠ List.ofFn x' := by
    rw [stays, changes]
    simpa using ne.symm
  have same (r : Fin (n + 1)) : before [] x' r = before [] x r :=
    before_congr [] x' x r fun i hi => Function.update_of_ne
      (Fin.ne_of_lt (hi.trans_le (Fin.le_last r))) a x
  have early (r : Fin (n + 1)) : before [] s (Fin.castAdd m r) = before [] x r := by
    rw [← run, before_append_first]
  have late (r : Fin m) : before [] s (Fin.natAdd (n + 1) r) = before (List.ofFn x) c r := by
    rw [← run, before_append_later]
  have steps : n + 1 + m - (n + 1) = m := Nat.add_sub_cancel_left _ _
  have hstay : stay = value K g m (List.ofFn x) := by
    rw [stays]
    exact congrArg (fun i => value K g i (before [] s ⟨n, hn⟩ ++ [s ⟨n, hn⟩])) steps
  have hchange : change = value K g m (List.ofFn x') := by
    rw [changes]
    exact congrArg (fun i => value K g i (before [] s ⟨n, hn⟩ ++ [a])) steps
  have hlater : later = traceMass K (List.ofFn x) m c := by
    rw [traceMass_prod]
    change ∏ r with (⟨n, hn⟩ : Fin (n + 1 + m)) < r, K (before [] s r) (s r) = _
    rw [Finset.prod_filter, Fin.prod_univ_add, Finset.prod_eq_one fun r _ => ite_eq_right (by
      rw [Fin.lt_def, Fin.val_castAdd]
      have := r.isLt
      simp only []
      omega), one_mul]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [ite_eq_left (by rw [Fin.lt_def, Fin.val_natAdd]; simp only []; omega), late]
  -- the two chances as masses of rectangles
  have rescue_all {Ω : Type} [MeasurableSpace Ω] {P : Measure (Fin (n + 1 + m) → Ω)}
      [IsProbabilityMeasure P] {f : List V → Ω → V} (hP : LooksRight K 0 P f) :
      laterRescue P f g s ⟨n, hn⟩ a =
        eventMass (Function.uncurry (sharedNoiseTable P (goOn f (List.ofFn x))
          (goOn f (List.ofFn x')))) ({y | g (List.ofFn x ++ List.ofFn y) = 0} ×ˢ
            {y | g (List.ofFn x' ++ List.ofFn y) = 1}) := by
    rw [← integral_rescues_eq_eventMass (measurableFibres_goOn hP.fibres _)
      (measurableFibres_goOn hP.fibres _) hg, laterRescue, stays, changes]
    refine integral_congr_ae (.of_forall fun u => ?_)
    exact congrArg₂ (rescues g) (congrArg (_ ++ ·) (ofFn_goOn _ _ steps _))
      (congrArg (_ ++ ·) (ofFn_goOn _ _ steps _))
  have rescue_given {Ω : Type} [MeasurableSpace Ω] {P : Measure (Fin (n + 1 + m) → Ω)}
      [IsProbabilityMeasure P] {f : List V → Ω → V} (hP : LooksRight K 0 P f) :
      linkedRescue P f g s ⟨n, hn⟩ a =
        eventMass (Function.uncurry (sharedNoiseTable (ProbabilityTheory.cond P (start m f x))
          (goOn f (List.ofFn x)) (goOn f (List.ofFn x')))) ({y | g (List.ofFn x ++ List.ofFn y) = 0}
            ×ˢ {y | g (List.ofFn x' ++ List.ofFn y) = 1}) := by
    have event : {u | ∀ r ≤ (⟨n, hn⟩ : Fin (n + 1 + m)), rollout f [] (n + 1 + m) u r = s r} =
        start m f x := by
      ext u
      rw [mem_start_iff]
      constructor
      · intro h r
        exact h _ (by rw [Fin.le_def, Fin.val_castAdd]; exact Nat.lt_succ_iff.mp r.isLt)
      · intro h r hr
        exact h ⟨r, Nat.lt_succ_iff.mpr hr⟩
    rw [← integral_rescues_eq_eventMass (measurableFibres_goOn hP.fibres _)
      (measurableFibres_goOn hP.fibres _) hg, linkedRescue, event]
    refine integral_congr_ae ?_
    filter_upwards [ProbabilityTheory.ae_cond_mem (measurableSet_start hP.fibres x)] with u hu
    exact congrArg₂ (rescues g) (ofFn_run hu) (ofFn_replay hn past hu)
  have blame_given {Ω : Type} [MeasurableSpace Ω] {P : Measure (Fin (n + 1 + m) → Ω)}
      [IsProbabilityMeasure P] {f : List V → Ω → V} (hP : LooksRight K 0 P f)
      (pos : ∀ r, 0 < K (before [] x r) (x r)) :
      linkedBlame P f g s ⟨n, hn⟩ a =
        eventMass (Function.uncurry (sharedNoiseTable (ProbabilityTheory.cond P (start m f x))
          (goOn f (List.ofFn x)) (goOn f (List.ofFn x')))) ({c} ×ˢ
            {y | g (List.ofFn x' ++ List.ofFn y) = 1}) / traceMass K (List.ofFn x) m c := by
    have event : {u | rollout f [] (n + 1 + m) u = s} =
        start m f x ∩ {u | goOn f (List.ofFn x) u = c} := by
      ext u
      rw [← run]
      exact run_eq_append_iff x c u
    have fibre := measurableFibres_goOn (k := n + 1) (m := m) hP.fibres (List.ofFn x) c
    have begin := measurableSet_start (m := m) hP.fibres x
    rw [← given_law hK hP pos (fun _ => rfl) c, ← integral_given_run_eq_eventMass_div
      (measurableFibres_goOn hP.fibres _) (measurableFibres_goOn hP.fibres _) hg,
      ProbabilityTheory.cond_cond_eq_cond_inter begin fibre, linkedBlame, event]
    refine integral_congr_ae ?_
    filter_upwards [ProbabilityTheory.ae_cond_mem (begin.inter fibre)] with u hu
    exact congrArg g (ofFn_replay hn past hu.1)
  refine ⟨?_, fun pos => ?_, fun pos => ?_⟩
  · rw [hstay, hchange, ← rescue_mass_range hK hg]
    ext p
    constructor
    · rintro ⟨Ω, _, P, f, _, hP, rfl⟩
      exact ⟨_, isCoupling_later hK hP x x', (rescue_all hP).symm⟩
    · rintro ⟨J, hJ, rfl⟩
      obtain ⟨Ω, inst, P, f, prob, hP, all, -⟩ := exists_linked_pair hK differ hJ
      exact ⟨Ω, inst, P, f, prob, hP, (rescue_all hP).trans (by rw [all])⟩
  · have pos' (r : Fin (n + 1)) : 0 < K (before [] x r) (x r) := by
      rw [← early]
      exact pos _ (by rw [Fin.le_def, Fin.val_castAdd]; exact Nat.lt_succ_iff.mp r.isLt)
    rw [hstay, hchange, ← rescue_mass_range hK hg]
    ext p
    constructor
    · rintro ⟨Ω, _, P, f, _, hP, rfl⟩
      exact ⟨_, isCoupling_given hK hP pos' same, (rescue_given hP).symm⟩
    · rintro ⟨J, hJ, rfl⟩
      obtain ⟨Ω, inst, P, f, prob, hP, -, given⟩ := exists_linked_pair hK differ hJ
      exact ⟨Ω, inst, P, f, prob, hP, (rescue_given hP).trans (by rw [given pos'])⟩
  · have pos' (r : Fin (n + 1)) : 0 < K (before [] x r) (x r) := by
      rw [← early]
      exact pos _
    have mass : 0 < traceMass K (List.ofFn x) m c := by
      rw [traceMass_prod]
      exact Finset.prod_pos fun r _ => by
        rw [← late]
        exact pos _
    rw [hchange, hlater, ← blame_mass_range hK hg _ _ mass]
    ext p
    constructor
    · rintro ⟨Ω, _, P, f, _, hP, rfl⟩
      exact ⟨_, isCoupling_given hK hP pos' same, (blame_given hP pos').symm⟩
    · rintro ⟨J, hJ, rfl⟩
      obtain ⟨Ω, inst, P, f, prob, hP, -, given⟩ := exists_linked_pair hK differ hJ
      exact ⟨Ω, inst, P, f, prob, hP, (blame_given hP pos').trans (by rw [given pos'])⟩

end WhichStep.Joint
