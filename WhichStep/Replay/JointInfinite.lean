module

public import WhichStep.Replay.JointInfiniteStatement
public import WhichStep.Replay.JointProcess

/-! # When the laws of an infinite family force the whole process

The law of a process is determined by the finite queries. If the finite tests fail
at some accuracy, the witnesses for larger and larger finite lists can be put on one
compact space. All the constraints are closed there. Their intersection gives two
exact stable samplers with a gap on the original query.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Sampling (IsCalibratedOn MeasurableFibres)

namespace JointInfinite

variable {n : ℕ} {F G H : Set (Fin (n + 3) → ℝ)}

private theorem from_tests (ok : FiniteAnswerTests F) : JointLawIsForced.{0} F := by
  classical
  intro Ω Ω' _ _ μ μ' _ _ S S' fib fib' cal cal' stab stab'
  let X := fun ω (p : F) => S p ω
  let Y := fun ω (p : F) => S' p ω
  have mx : Measurable X := .of_eval fun p => (fib p).measurable
  have my : Measurable Y := .of_eval fun p => (fib' p).measurable
  let P := fun I : Finset F => (μ.map X).map I.restrict
  refine IsProjectiveLimit.unique (P := P) (fun _ => rfl) ?_
  intro I
  unfold P
  rw [Measure.map_map (Finset.measurable_restrict _) my,
    Measure.map_map (Finset.measurable_restrict _) mx]
  symm
  apply Measure.ext_of_singleton
  intro t
  rw [Measure.map_apply ((Finset.measurable_restrict _).comp mx) (measurableSet_singleton _),
    Measure.map_apply ((Finset.measurable_restrict _).comp my) (measurableSet_singleton _)]
  let G := Subtype.val '' (I : Set F)
  have sub : G ⊆ F := by rintro _ ⟨p, -, rfl⟩; exact p.property
  let y := fun p => if h : p ∈ F then
      if k : (⟨p, h⟩ : F) ∈ I then t ⟨⟨p, h⟩, k⟩ else 0
    else 0
  have yf (p : I) : y p.val.val = t p := by simp [y, p.val.property, p.property]
  have eq {Ω : Type} (S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)) :
      (I.restrict ∘ (fun ω (p : F) => S p ω)) ⁻¹' {t} = {ω | ∀ p ∈ G, S p ω = y p} := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, funext_iff, Function.comp_apply,
      Finset.restrict_def, mem_ofPred_eq]
    constructor
    · rintro h _ ⟨p, hp, rfl⟩
      exact (h ⟨p, hp⟩).trans (yf ⟨p, hp⟩).symm
    · intro h p
      exact (h _ ⟨p.val, p.property, rfl⟩).trans (yf p)
  rw [eq, eq]
  rw [← measureReal_eq_measureReal_iff]
  by_contra ne
  obtain ⟨H, _, incl, _, bound⟩ := ok G sub (I.finite_toSet.image _) y _
    (abs_pos.mpr (sub_ne_zero.mpr ne))
  exact (lt_irrefl _) (bound fib fib' (fun p hp => cal p (incl hp))
    (fun p hp => cal' p (incl hp)) (fun p hp q hq => stab p (incl hp) q (incl hq))
    (fun p hp q hq => stab' p (incl hp) q (incl hq)))

private theorem clopen_mass {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [CompactSpace X] [OpensMeasurableSpace X] {E : Set X} (h : IsClopen E) :
    Continuous fun μ : ProbabilityMeasure X => (μ : Measure X).real E := by
  let f : C(X, ℝ) := ⟨E.indicator (fun _ => 1), h.continuous_indicator continuous_const⟩
  have eq (μ : ProbabilityMeasure X) : ∫ x, f x ∂(μ : Measure X) = (μ : Measure X).real E := by
    change ∫ x, E.indicator (fun _ => (1 : ℝ)) x ∂(μ : Measure X) = _
    rw [integral_indicator h.2.measurableSet, setIntegral_const]
    simp
  simp_rw [← eq]
  exact ProbabilityMeasure.continuous_integral_continuousMap f

/- The product topology is compact. We use its Borel sigma algebra here to put the
finite witnesses on one space, then compare only events on finite coordinates. -/
private def Board (n : ℕ) := (Fin (n + 3) → ℝ) → Fin (n + 3)

private instance : TopologicalSpace (Board n) :=
  inferInstanceAs (TopologicalSpace ((Fin (n + 3) → ℝ) → Fin (n + 3)))
private instance : T2Space (Board n) :=
  inferInstanceAs (T2Space ((Fin (n + 3) → ℝ) → Fin (n + 3)))
private instance : CompactSpace (Board n) :=
  inferInstanceAs (CompactSpace ((Fin (n + 3) → ℝ) → Fin (n + 3)))
private instance : MeasurableSpace (Board n) := borel _
private instance : BorelSpace (Board n) := ⟨rfl⟩

private def read (p : Fin (n + 3) → ℝ) (z : Board n) : Fin (n + 3) := z p

private theorem cell (p : Fin (n + 3) → ℝ) (a : Fin (n + 3)) :
    IsClopen {z | read p z = a} := by
  have h : Continuous (read p) := continuous_apply p
  exact IsClopen.preimage ⟨isClosed_singleton, isOpen_discrete _⟩ h

private theorem query (fin : G.Finite) (t : (Fin (n + 3) → ℝ) → Fin (n + 3)) :
    IsClopen {z | ∀ p ∈ G, read p z = t p} := by
  simp only [ofPred_forall]
  exact fin.isClopen_biInter fun p _ => cell p _

private def fits (H : Set (Fin (n + 3) → ℝ)) (μ : ProbabilityMeasure (Board n)) : Prop :=
  IsCalibratedOn H μ read ∧ IsStableOn H μ read

private theorem fits_closed (H : Set (Fin (n + 3) → ℝ)) :
    IsClosed {μ | fits H μ} := by
  unfold fits IsCalibratedOn Basic.Sampling.IsCalibrated IsStableOn
  rw [ofPred_and]
  apply IsClosed.inter
  · simp only [ofPred_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_iInter fun a =>
      isClosed_eq (clopen_mass (cell p a)) continuous_const
  · simp only [ofPred_forall]
    refine isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_iInter fun q =>
      isClosed_iInter fun _ => isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    convert isClosed_eq (clopen_mass ((cell p i).inter (cell q j)))
      (continuous_const (y := (0 : ℝ))) using 1
    ext μ
    exact (measureReal_eq_zero_iff (μ := (μ : Measure (Board n)))
      (s := {z | read p z = i ∧ read q z = j})).symm

private theorem project {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
    {μ : Measure Ω} {S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)}
    {R : (Fin (n + 3) → ℝ) → Z → Fin (n + 3)} {X : Ω → Z}
    (cal : IsCalibratedOn H μ S) (stab : IsStableOn H μ S) (fin : H.Finite)
    (mx : Measurable X) (fib : ∀ p, MeasurableFibres (R p))
    (copy : ∀ p ∈ H, ∀ ω, R p (X ω) = S p ω) :
    IsCalibratedOn H (μ.map X) R ∧ IsStableOn H (μ.map X) R ∧
      ∀ G ⊆ H, ∀ t : (Fin (n + 3) → ℝ) → Fin (n + 3),
        (μ.map X).real {z | ∀ p ∈ G, R p z = t p} = μ.real {ω | ∀ p ∈ G, S p ω = t p} := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp a
    rw [map_measureReal_apply mx (fib p a)]
    simpa only [preimage_ofPred_eq, copy p hp] using cal p hp a
  · intro p hp q hq i j ne h
    rw [ofPred_and, Measure.map_apply mx ((fib p i).inter (fib q j)), ← ofPred_and]
    simpa only [preimage_ofPred_eq, copy p hp, copy q hq] using stab p hp q hq i j ne h
  · intro G sub t
    have me : MeasurableSet {z | ∀ p ∈ G, R p z = t p} := by
      simp only [ofPred_forall]
      exact .biInter (fin.subset sub).countable fun p _ => fib p _
    rw [map_measureReal_apply mx me]
    congr 1
    ext ω
    simp only [mem_preimage, mem_ofPred_eq]
    exact forall₂_congr fun p hp => by rw [copy p (sub hp)]

/-- Each sampler in a finite test can be replaced by a probability vector on the finite
set of answer tables. The replacement just reads the named entry. It preserves all the
constraints and all the query probabilities at once. -/
theorem finiteAnswerTable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)}
    (fib : ∀ p, MeasurableFibres (S p)) (cal : IsCalibratedOn H μ S)
    (stab : IsStableOn H μ S) (fin : H.Finite) :
    ∃ (ν : ProbabilityMeasure (H → Fin (n + 3)))
      (R : (Fin (n + 3) → ℝ) → (H → Fin (n + 3)) → Fin (n + 3)),
      (∀ p (hp : p ∈ H) z, R p z = z ⟨p, hp⟩) ∧ (∀ p, MeasurableFibres (R p)) ∧
      IsCalibratedOn H ν R ∧ IsStableOn H ν R ∧
      ∀ G ⊆ H, ∀ t : (Fin (n + 3) → ℝ) → Fin (n + 3),
        (ν : Measure _).real {z | ∀ p ∈ G, R p z = t p} = μ.real {ω | ∀ p ∈ G, S p ω = t p} := by
  classical
  let := fin.to_subtype
  let X := fun ω (p : H) => S p ω
  let R := fun p (z : H → Fin (n + 3)) => if hp : p ∈ H then z ⟨p, hp⟩ else 0
  have mx : Measurable X := .of_eval fun p => (fib p).measurable
  have mf (p) : MeasurableFibres (R p) := fun _ => Set.to_countable _ |>.measurableSet
  have read_entry (p) (hp : p ∈ H) (z) : R p z = z ⟨p, hp⟩ := by simp [R, hp]
  exact ⟨⟨μ.map X, (Measure.isProbabilityMeasure_map_iff mx.aemeasurable).mpr inferInstance⟩,
    R, read_entry, mf, project cal stab fin mx mf fun p hp ω => read_entry p hp (X ω)⟩

private theorem put_on_board {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)}
    (fib : ∀ p, MeasurableFibres (S p)) (cal : IsCalibratedOn H μ S)
    (stab : IsStableOn H μ S) (fin : H.Finite) (sub : G ⊆ H)
    (t : (Fin (n + 3) → ℝ) → Fin (n + 3)) :
    ∃ ν : ProbabilityMeasure (Board n), fits H ν ∧
      (ν : Measure (Board n)).real {z | ∀ p ∈ G, read p z = t p} =
        μ.real {ω | ∀ p ∈ G, S p ω = t p} := by
  classical
  let := fin.to_subtype
  let r := fun ω (p : H) => S p ω
  let fill := fun u : H → Fin (n + 3) =>
    (show Board n from fun p => if hp : p ∈ H then u ⟨p, hp⟩ else 0)
  let X := fill ∘ r
  have mr : Measurable r := .of_eval fun p => (fib p).measurable
  have mx : Measurable X := (measurable_of_countable fill).comp mr
  have copy (p) (hp : p ∈ H) (ω) : read p (X ω) = S p ω := by
    change (if h : p ∈ H then S (⟨p, h⟩ : H) ω else 0) = S p ω
    rw [dite_eq_left hp]
  obtain ⟨ca, st, mass⟩ := project cal stab fin mx
    (fun p a => (cell p a).2.measurableSet) copy
  exact ⟨⟨μ.map X, (Measure.isProbabilityMeasure_map_iff mx.aemeasurable).mpr inferInstance⟩,
    ⟨ca, st⟩, mass G sub t⟩

private theorem equal_query (h : JointLawIsForced.{0} F) (sub : G ⊆ F) (fin : G.Finite)
    (t : (Fin (n + 3) → ℝ) → Fin (n + 3))
    {μ ν : ProbabilityMeasure (Board n)} (a : fits F μ) (b : fits F ν) :
    (μ : Measure (Board n)).real {z | ∀ p ∈ G, read p z = t p} =
    (ν : Measure (Board n)).real {z | ∀ p ∈ G, read p z = t p} := by
  let := fin.to_subtype
  let X := fun z (p : F) => read p.val z
  have fib (p : Fin (n + 3) → ℝ) : MeasurableFibres (read p) := fun i => (cell p i).2.measurableSet
  have mx : Measurable X := .of_eval fun p => (fib p).measurable
  let π := fun (x : F → Fin (n + 3)) (p : G) => x ⟨p, sub p.property⟩
  have mp : Measurable π := .of_eval fun _ => measurable_pi_apply _
  let E := π ⁻¹' {fun p : G => t p}
  have me : MeasurableSet E := mp (measurableSet_singleton _)
  have eq : X ⁻¹' E = {z | ∀ p ∈ G, read p z = t p} := by
    ext z
    simp [E, π, X, funext_iff]
  rw [← eq, ← map_measureReal_apply mx me, ← map_measureReal_apply mx me]
  exact congrArg (fun m : Measure (F → Fin (n + 3)) => m.real E)
    (h fib fib a.1 b.1 a.2 b.2)

private theorem tests_of_forced (h : JointLawIsForced.{0} F) : FiniteAnswerTests F := by
  intro G sub fin t ε pos
  by_contra no
  simp only [not_exists, not_and, not_forall, not_lt] at no
  let I := {H : Set (Fin (n + 3) → ℝ) // G ⊆ H ∧ H ⊆ F ∧ H.Finite}
  let := (⟨⟨G, subset_rfl, sub, fin⟩⟩ : Nonempty I)
  let mass := fun μ : ProbabilityMeasure (Board n) =>
    (μ : Measure (Board n)).real {z | ∀ p ∈ G, read p z = t p}
  let family := fun i : I =>
    {x : ProbabilityMeasure (Board n) × ProbabilityMeasure (Board n) |
      fits i.val x.1 ∧ fits i.val x.2 ∧ ε ≤ |mass x.1 - mass x.2|}
  have closed (i) : IsClosed (family i) := by
    have cm : Continuous mass := clopen_mass (query fin t)
    exact ((fits_closed i.val).preimage continuous_fst).inter
      (((fits_closed i.val).preimage continuous_snd).inter
        (isClosed_le continuous_const ((cm.comp continuous_fst).sub (cm.comp continuous_snd)).abs))
  have exists_pair (i : I) : (family i).Nonempty := by
    obtain ⟨Ω, Ω', m, m', μ, ν, pm, pn, S, R, fib, fib', ca, cb, sa, sb, gap⟩ :=
      no i.val i.property.1 i.property.2.1 i.property.2.2
    obtain ⟨a, ha, ea⟩ := put_on_board fib ca sa i.property.2.2 i.property.1 t
    obtain ⟨b, hb, eb⟩ := put_on_board fib' cb sb i.property.2.2 i.property.1 t
    exact ⟨(a, b), ha, hb, by simpa only [mass, ea, eb] using gap⟩
  have mono {H K : Set (Fin (n + 3) → ℝ)} (le : H ⊆ K) {a} (ok : fits K a) : fits H a :=
    ⟨fun p hp => ok.1 p (le hp), fun p hp q hq => ok.2 p (le hp) q (le hq)⟩
  have dir : Directed (· ⊇ ·) family := by
    intro i j
    refine ⟨⟨i.val ∪ j.val, i.property.1.trans subset_union_left,
      union_subset i.property.2.1 j.property.2.1, i.property.2.2.union j.property.2.2⟩, ?_, ?_⟩
    · exact fun _ x => ⟨mono subset_union_left x.1, mono subset_union_left x.2.1, x.2.2⟩
    · exact fun _ x => ⟨mono subset_union_right x.1, mono subset_union_right x.2.1, x.2.2⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    family dir exists_pair (fun i => (closed i).isCompact) closed
  have all := mem_iInter.mp hx
  have both (p) (hp : p ∈ F) (q) (hq : q ∈ F) : fits ({p, q} : Set _) x.1 ∧ fits {p, q} x.2 := by
    let i : I := ⟨insert p (insert q G), (subset_insert _ _).trans (subset_insert _ _),
      insert_subset hp (insert_subset hq sub), (fin.insert q).insert p⟩
    have le : ({p, q} : Set _) ⊆ i.val := insert_subset (mem_insert _ _)
      (singleton_subset_iff.mpr (mem_insert_of_mem _ (mem_insert _ _)))
    exact ⟨mono le (all i).1, mono le (all i).2.1⟩
  have full (a) (each : ∀ p ∈ F, ∀ q ∈ F, fits {p, q} a) : fits F a :=
    ⟨fun p hp => (each p hp p hp).1 _ (mem_insert _ _), fun p hp q hq =>
      (each p hp q hq).2 p (mem_insert _ _) q (mem_insert_of_mem _ (mem_singleton _))⟩
  have eq : mass x.1 = mass x.2 := equal_query h sub fin t
    (full _ fun p hp q hq => (both p hp q hq).1) (full _ fun p hp q hq => (both p hp q hq).2)
  have gap := (all ⟨G, subset_rfl, sub, fin⟩).2.2
  rw [eq, sub_self, abs_zero] at gap
  exact pos.not_ge gap

end JointInfinite

theorem jointLawIsForcedIffTests : JointLawIsForcedIffTests :=
  fun _ => ⟨JointInfinite.tests_of_forced, JointInfinite.from_tests⟩

open Basic.Transformer

/-- The whole law of the decoder's responses is forced iff each finite query can be
settled to arbitrary accuracy on all histories up to some finite horizon. -/
theorem servedLaws_jointLawIsForced_iff_tests {n d h r f l : ℕ} {U B S Ω : Type*}
    [MeasurableSpace Ω] {R : DecoderRun (Fin (n + 3)) d h r f l U B S Ω}
    {u : U} {first : Fin (n + 3)} {tail : List (Fin (n + 3))} :
    JointLawIsForced.{0} (range (R.kernel u first tail)) ↔
      ∀ G ⊆ range (R.kernel u first tail), G.Finite →
        ∀ (t : (Fin (n + 3) → ℝ) → Fin (n + 3)) (ε : ℝ), 0 < ε →
        ∃ T, G ⊆ servedLaws R u first tail T ∧
          ∀ {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
            [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
            {a : (Fin (n + 3) → ℝ) → X → Fin (n + 3)}
            {b : (Fin (n + 3) → ℝ) → Y → Fin (n + 3)},
            (∀ p, MeasurableFibres (a p)) → (∀ p, MeasurableFibres (b p)) →
            IsCalibratedOn (servedLaws R u first tail T) μ a →
            IsCalibratedOn (servedLaws R u first tail T) ν b →
            IsStableOn (servedLaws R u first tail T) μ a →
            IsStableOn (servedLaws R u first tail T) ν b →
            |μ.real {x | ∀ p ∈ G, a p x = t p} - ν.real {y | ∀ p ∈ G, b p y = t p}| < ε := by
  rw [jointLawIsForcedIffTests (range (R.kernel u first tail))]
  constructor
  · intro test G sub fin t ε pos
    obtain ⟨H, inc, within, hf, close⟩ := test G sub fin t ε pos
    obtain ⟨T, ht⟩ := servedLaws_cover_finite within hf
    refine ⟨T, inc.trans ht, ?_⟩
    intro X Y _ _ μ ν _ _ a b fa fb ca cb sa sb
    exact close fa fb (fun p hp => ca p (ht hp)) (fun p hp => cb p (ht hp))
      (fun p hp q hq => sa p (ht hp) q (ht hq)) (fun p hp q hq => sb p (ht hp) q (ht hq))
  · intro test G sub fin t ε pos
    obtain ⟨T, inc, close⟩ := test G sub fin t ε pos
    exact ⟨_, inc, image_subset_range _ _, servedLaws_finite T, close⟩

end WhichStep.Replay
