module

public import WhichStep.Joint.BackwardPassVectors
public import WhichStep.Joint.EarlyDefaultsStatement
public import WhichStep.Joint.PassEnvelope

/-! # Restoring nearly certain answers on a common exception

A single exceptional event suffices for all the forced answers of one depth. Its
probability controls the error of any test of the whole row, including a test which
examines every history at that depth.
-/

@[expose] public section

namespace WhichStep.Joint.EarlyDefaults

open Basic.Sequence Basic.Probability
open scoped Classical

variable {V : Type} [Fintype V] {T : ℕ} {K : TokenKernel V} {s : Fin T → V}
  {r : Fin T} {q : StepRow V r → ℝ} {A : Finset (Fin r → V)} {d : StepRow V r} {δ : ℝ}

/-- Each marked history takes its default with high probability under any admissible law. -/
theorem SmallExceptions.mass (small : SmallExceptions K s r A d δ) (hs : Observed K s)
    (nn : 0 ≤ δ) (post : PosteriorRow K s r q) {h} (mem : h ∈ A) :
    1 - δ ≤ pushMass (fun z => z h) q (d h) := by
  let p := pushMass (fun z => z h) q
  have law : IsProbVec p := ⟨pushMass_nonneg _ post.law.nonneg,
    (pushMass_sum _ _).trans post.law.sum_eq_one⟩
  suffices (∑ b ∈ Finset.univ.erase (d h), p b) ≤ δ by
    have total := Finset.sum_erase_add _ p (Finset.mem_univ (d h))
    change 1 - δ ≤ p (d h)
    linarith [law.sum_eq_one]
  rcases small h mem with ⟨rfl, fact⟩ | bound
  · refine le_trans (le_of_eq (Finset.sum_eq_zero fun b hb => ?_)) nn
    unfold p pushMass
    refine Finset.sum_eq_zero fun z _ => ?_
    split
    · next eq =>
      by_contra ne
      exact Finset.ne_of_mem_erase hb (eq.symm.trans ((post.recorded z ne).trans fact.symm))
    · rfl
  · refine le_trans (Finset.sum_le_sum fun b _ => le_min ?_ ?_) bound
    · exact (Finset.single_le_sum (fun i _ => law.nonneg i)
        (Finset.mem_univ b)).trans_eq law.sum_eq_one
    · rw [le_div_iff₀ (hs r), mul_comm]
      have cap := post.cap h b
      rwa [Finset.sum_filter] at cap

/-- The law after restoration can keep the original marginal at every history. The
exceptional part can correlate all restored answers. -/
theorem restore (small : SmallExceptions K s r A d δ) (hs : Observed K s)
    (nn : 0 ≤ δ) (le : δ ≤ 1) (post : PosteriorRow K s r q)
    (v : StepRow V r → ℝ) (range : ∀ z, v z ∈ Set.Icc (0 : ℝ) 1) :
    ∃ p, PosteriorRow K s r p ∧ rowExpect p v ≤ rowExpect q (v ∘ force A d) + δ := by
  let f := force A d
  let m (h : Fin r → V) := pushMass (fun z => z h) q
  let y (z : StepRow V r) (h : Fin r → V) (b : V) :=
    if f z h = b then (1 - δ) * q z else 0
  have pos (z h b) : 0 ≤ y z h b := by
    unfold y
    split
    · exact mul_nonneg (sub_nonneg.mpr le) (post.law.nonneg _)
    · exact le_rfl
  have cap (h b) : ∑ z, y z h b ≤ m h b := by
    by_cases mem : h ∈ A
    · by_cases eq : d h = b
      · subst b
        simpa [y, f, force, mem, ← Finset.mul_sum, post.law.sum_eq_one] using
          small.mass hs nn post mem
      · simpa [y, f, force, mem, eq, m] using
          pushMass_nonneg (fun z => z h) post.law.nonneg b
    · unfold m pushMass
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases eq : z h = b
      · simpa [y, f, force, mem, eq] using
          mul_le_of_le_one_left (post.law.nonneg z) (sub_le_self 1 nn)
      · simp [y, f, force, mem, eq]
  let w : Option (StepRow V r) → ℝ
    | none => δ
    | some z => (1 - δ) * q z
  let x : Option (StepRow V r) → (Fin r → V) → V → ℝ
    | none => fun h b => m h b - ∑ z, y z h b
    | some z => y z
  let fits (h : Fin r → V) (b : V) (e : Option (StepRow V r)) :=
    ∀ z, e = some z → f z h = b
  have xnn (e h b) : 0 ≤ x e h b := by
    cases e with
    | none => exact sub_nonneg.mpr (cap h b)
    | some z => exact pos z h b
  have marg (h b) : ∑ e, x e h b = m h b := by simp [Fintype.sum_option, x]
  have lp : EnvelopeLP K s r fits w x := by
    refine ⟨⟨?_, ?_⟩, xnn, ?_, ?_, ?_, ?_⟩
    · intro e
      cases e with
      | none => exact nn
      | some z => exact mul_nonneg (sub_nonneg.mpr le) (post.law.nonneg z)
    · simp [Fintype.sum_option, w, ← Finset.mul_sum, post.law.sum_eq_one]
    · intro e h
      have yz (z) : ∑ b, y z h b = (1 - δ) * q z := by simp [y]
      cases e with
      | some z => exact yz z
      | none =>
        change (∑ b, (m h b - ∑ z, y z h b)) = δ
        rw [Finset.sum_sub_distrib, Finset.sum_comm, show ∑ b, m h b = 1 from
          (pushMass_sum _ _).trans post.law.sum_eq_one]
        simp [yz, ← Finset.mul_sum, post.law.sum_eq_one]
    · intro e b ne
      apply le_antisymm _ (xnn _ _ _)
      refine (Finset.single_le_sum (fun i _ => xnn i (past s r) b)
        (Finset.mem_univ e)).trans ?_
      rw [marg]
      unfold m pushMass
      refine le_of_eq (Finset.sum_eq_zero fun z _ => ?_)
      split
      · next eq => exact by_contra fun nz => ne (eq.symm.trans (post.recorded z nz))
      · rfl
    · intro h b
      rw [marg]
      have := post.cap h b
      rwa [Finset.sum_filter] at this
    · intro e h b no
      cases e with
      | none => exact (no (by simp [fits])).elim
      | some z =>
        have ne : f z h ≠ b := by simpa [fits] using no
        simp [x, y, ne]
  let area : Option (StepRow V r) → ℝ
    | none => 1
    | some z => v (f z)
  have cost (z e) (all : ∀ h, fits h (z h) e) : v z ≤ area e := by
    cases e with
    | none => exact (range z).2
    | some a => exact le_of_eq (congrArg v (funext fun h => (all h a rfl).symm))
  obtain ⟨p, hp, bound⟩ := lp.realize v area cost
  refine ⟨p, hp, bound.trans ?_⟩
  rw [Fintype.sum_option, add_comm]
  simp only [w, area, mul_one, rowExpect, Function.comp_apply]
  refine add_le_add ?_ le_rfl
  exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (post.law.nonneg z) (sub_le_self 1 nn)) (range _).1

section Several

variable {g : List V → Bool} {D : Finset (Fin T)}
  {A : (i : Fin T) → Finset (Fin i → V)} {d : (i : Fin T) → StepRow V i}
  {I : Finset (Fin T)} {q : (i : Fin T) → StepRow V i → ℝ}

theorem wins_iff (z : (i : Fin T) → StepRow V i) :
    z ∈ wins s g D A d I ↔
      Succeeds s g D (fun i => if i ∈ I then force (A i) (d i) (z i) else z i)
        0 {Fin.elim0} := by
  simp [wins, Succeeds, mem_nextTokens]

private theorem wins_insert (hr : r ∉ I) (z : (i : Fin T) → StepRow V i)
    (w : StepRow V r) :
    Function.update z r w ∈ wins s g D A d (insert r I) ↔
      Function.update z r (force (A r) (d r) w) ∈ wins s g D A d I := by
  rw [wins_iff, wins_iff]
  apply succeeds_congr
  intro i _
  by_cases eq : i = r
  · subst i; simp [hr]
  · simp [eq]

private theorem freeze_fiber (hr : r ∉ I) (hs : Observed K s)
    (post : PosteriorRow K s r (q r))
    (small : SmallExceptions K s r (A r) (d r) δ) (nn : 0 ≤ δ)
    (z : (i : Fin T) → StepRow V i) :
    eventMass (q r) {w | Function.update z r w ∈ wins s g D A d (insert r I)} ≤
      eventMass (q r) {w | Function.update z r w ∈ wins s g D A d I} + δ := by
  let E (J : Finset (Fin T)) := {w | Function.update z r w ∈ wins s g D A d J}
  by_cases sub : E (insert r I) ⊆ E I
  · exact (eventMass_mono post.law.nonneg sub).trans (le_add_of_nonneg_right nn)
  obtain ⟨w, hw, old⟩ := Set.not_subset.mp sub
  obtain ⟨x, good, path⟩ := (wins_insert hr z w).mp hw
  have keep (v : StepRow V r) (eq : v (past x r) = force (A r) (d r) w (past x r)) :
      v ∈ E I := by
    refine ⟨x, good, fun i => ?_⟩
    specialize path i
    by_cases e : i = r
    · subst i
      simpa only [Function.update_self, ite_eq_right hr, mem_nextTokens, eq] using path
    · simpa only [Function.update_of_ne e] using path
  have mem : past x r ∈ A r := by
    by_contra ne
    exact old (keep w (by simp [force, ne]))
  have lower : 1 - δ ≤ eventMass (q r) (E I) := by
    have inc : {v : StepRow V r | v (past x r) = d r (past x r)} ⊆ E I :=
      fun v hv => keep v (by simpa [force, mem] using hv)
    apply le_trans _ (eventMass_mono post.law.nonneg inc)
    simpa only [eventMass_def, Set.mem_ofPred_eq, pushMass] using small.mass hs nn post mem
  exact (eventMass_le_one post.law _).trans (sub_le_iff_le_add.mp lower)

private theorem fiber_mean (r : Fin T) (h : ∀ i, PosteriorRow K s i (q i))
    (E : Set ((i : Fin T) → StepRow V i)) :
    eventMass (tensor q) E =
      ∑ z, tensor q z * eventMass (q r) {w | Function.update z r w ∈ E} := by
  rw [eventMass_tensor_update q r (h r).law.sum_eq_one E]
  simp only [eventMass_def, Set.mem_ofPred_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => by
    split <;> simp [mul_comm]

private theorem freeze_step (hr : r ∉ I) (hs : Observed K s)
    (h : ∀ i, PosteriorRow K s i (q i))
    (small : SmallExceptions K s r (A r) (d r) δ) (nn : 0 ≤ δ) :
    eventMass (tensor q) (wins s g D A d (insert r I)) ≤
      eventMass (tensor q) (wins s g D A d I) + δ := by
  have law := isProbVec_tensor (fun i => (h i).law)
  rw [fiber_mean r h, fiber_mean r h (wins s g D A d I)]
  calc
    _ ≤ ∑ z, tensor q z *
        (eventMass (q r) {w | Function.update z r w ∈ wins s g D A d I} + δ) :=
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
        (freeze_fiber hr hs (h r) small nn z) (law.nonneg _)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, law.sum_eq_one, one_mul]

private theorem thaw_step (hr : r ∉ I) (hs : Observed K s)
    (h : ∀ i, PosteriorRow K s i (q i))
    (small : SmallExceptions K s r (A r) (d r) δ) (nn : 0 ≤ δ) (le : δ ≤ 1) :
    ∃ p : (i : Fin T) → StepRow V i → ℝ, (∀ i, PosteriorRow K s i (p i)) ∧
      eventMass (tensor p) (wins s g D A d I) ≤
        eventMass (tensor q) (wins s g D A d (insert r I)) + δ := by
  let v (w : StepRow V r) :=
    eventMass (tensor q) {z | Function.update z r w ∈ wins s g D A d I}
  have law := isProbVec_tensor (fun i => (h i).law)
  obtain ⟨p, hp, cost⟩ := restore small hs nn le (h r) v
    (fun _ => ⟨eventMass_nonneg law.nonneg _, eventMass_le_one law _⟩)
  refine ⟨Function.update q r p, fun i => ?_, ?_⟩
  · by_cases e : i = r
    · subst i; simpa using hp
    · rw [Function.update_of_ne e]; exact h i
  rw [eventMass_tensor_update_row q r p (h r).law.sum_eq_one,
    eventMass_tensor_update q r (h r).law.sum_eq_one (wins s g D A d (insert r I))]
  simpa only [rowExpect, Function.comp_apply, v, wins_insert hr] using cost

/-- No charges for the number of affected histories. At a given depth the
same budget suffices for every collection of incoming and outgoing paths. -/
theorem freeze (hs : Observed K s) (h : ∀ i, PosteriorRow K s i (q i))
    {ε : Fin T → ℝ}
    (bud : ∀ i ∈ I, ε i ∈ Set.Icc (0 : ℝ) 1 ∧ SmallExceptions K s i (A i) (d i) (ε i)) :
    eventMass (tensor q) (wins s g D A d I) ≤
      eventMass (tensor q) (wins s g D A d ∅) + ∑ i ∈ I, ε i := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    obtain ⟨⟨nn, _⟩, small⟩ := bud i (Finset.mem_insert_self i I)
    have old := ih (fun j hj => bud j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, add_comm (ε i), ← add_assoc]
    exact (freeze_step hi hs h small nn).trans (add_le_add_left old _)

/-- Simultaneous restoration at all selected depths yields genuine posterior rows. -/
theorem thaw (hs : Observed K s) (h : ∀ i, PosteriorRow K s i (q i))
    {ε : Fin T → ℝ}
    (bud : ∀ i ∈ I, ε i ∈ Set.Icc (0 : ℝ) 1 ∧ SmallExceptions K s i (A i) (d i) (ε i)) :
    ∃ p : (i : Fin T) → StepRow V i → ℝ, (∀ i, PosteriorRow K s i (p i)) ∧
      eventMass (tensor p) (wins s g D A d ∅) ≤
        eventMass (tensor q) (wins s g D A d I) + ∑ i ∈ I, ε i := by
  induction I using Finset.induction_on generalizing q with
  | empty => exact ⟨q, h, by simp⟩
  | @insert i I hi ih =>
    obtain ⟨⟨nn, le⟩, small⟩ := bud i (Finset.mem_insert_self i I)
    obtain ⟨p, hp, new⟩ := thaw_step (g := g) (D := D) hi hs h small nn le
    obtain ⟨u, hu, old⟩ := ih hp (fun j hj => bud j (Finset.mem_insert_of_mem hj))
    refine ⟨u, hu, old.trans ?_⟩
    rw [Finset.sum_insert hi, ← add_assoc]
    exact add_le_add_left new _

/-- Minimum for any fixed set of defaults, as an optimization over the original rows. -/
theorem least [Inhabited V] (hK : IsRowStochastic K) (hs : Observed K s)
    (E : Set ((r : Fin T) → StepRow V r)) :
    ∃ q : (i : Fin T) → StepRow V i → ℝ, (∀ i, PosteriorRow K s i (q i)) ∧
      ∀ p : (i : Fin T) → StepRow V i → ℝ, (∀ i, PosteriorRow K s i (p i)) →
        eventMass (tensor q) E ≤ eventMass (tensor p) E := by
  let Q (r : Fin T) : Set (StepRow V r → ℝ) := {p | PosteriorRow K s r p}
  let c := fun z => if z ∈ E then (1 : ℝ) else 0
  obtain ⟨a, ha⟩ := exists_posteriorRow hK hs
  obtain ⟨q, hq, opt⟩ := Basic.Compatibility.tape_min_vertices Q
    (fun _ => isCompact_posteriorRow) (fun i => ⟨a i, ha i⟩) c
  refine ⟨q, fun i => (hq i).1, fun p hp => ?_⟩
  simpa [eventMass_def, tensor, Basic.Compatibility.tapeCost, c] using opt p hp

theorem wins_empty [Inhabited V] (hs : Observed K s)
    (h : ∀ i, PosteriorRow K s i (q i)) (fail : g (List.ofFn s) = false) :
    eventMass (tensor q) (wins s g D A d ∅) = rowMean q (Pass g D) := by
  rw [rowMean_pass hs h fail, successVector]
  congr 1
  ext z
  simp [wins_iff]

end Several

theorem earlyDefaultPass : EarlyDefaultPass := by
  intro V _ _ T K hK s hs g fail D A d I δ bud
  let E := wins s g D A d
  let mass := fun q J => eventMass (tensor q) (E J)
  dsimp only
  rw [attainable_eq_image hK hs]
  obtain ⟨p, hp, low⟩ := least hK hs (E ∅)
  obtain ⟨q, hq, high⟩ := least hK hs (E I)
  constructor
  · refine ⟨mass p ∅, mass q I, ⟨⟨p, hp, (wins_empty hs hp fail).symm⟩, ?_⟩,
      ⟨⟨q, hq, rfl⟩, ?_⟩, abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact (low u hu).trans_eq (wins_empty hs hu fail)
    · rintro _ ⟨u, hu, rfl⟩
      exact high u hu
    · obtain ⟨v, hv, bound⟩ := thaw (g := g) (D := D) hs hq bud
      exact sub_le_iff_le_add'.mpr ((low v hv).trans bound)
    · exact sub_le_iff_le_add'.mpr ((high p hp).trans (freeze hs hp bud))
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨v, hv, bound⟩ := thaw (g := g) (D := D) hs hu bud
    exact ⟨mass v ∅, ⟨v, hv, (wins_empty hs hv fail).symm⟩, bound⟩

end WhichStep.Joint.EarlyDefaults
