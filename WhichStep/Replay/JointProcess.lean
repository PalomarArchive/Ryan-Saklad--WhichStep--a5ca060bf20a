module

public import WhichStep.Replay.DecoderPairingOnLaws
public import WhichStep.Replay.JointPairing
public import WhichStep.Replay.JointProcessStatement

/-! # Passing from finite lists of laws to the whole process of answers

A query can involve any finite number of laws. More laws may be needed to force the
answers to those queries. If we can always find a finite list that suffices, then the
finite-dimensional laws agree. Uniqueness of the projective limit gives the result.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Sampling (MeasurableFibres)

universe u

variable {n : ℕ} {F : Set (Fin (n + 3) → ℝ)}

private theorem tableAtom {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)} (fib : ∀ p, MeasurableFibres (S p))
    (ct : F.Countable) (t : (Fin (n + 3) → ℝ) → Fin (n + 3)) :
    (μ.map fun ω (p : F) => S p ω) {fun p : F => t p} = μ {ω | ∀ p ∈ F, S p ω = t p} := by
  let := ct.to_subtype
  have meas : Measurable (fun ω (p : F) => S p ω) := .of_eval fun p => (fib p).measurable
  rw [Measure.map_apply meas (measurableSet_singleton _)]
  congr 1
  ext
  simp [funext_iff]

/-- On a countable family, equality in law gives equality at every complete table. -/
theorem JointLawIsForced.jointIsForced (h : JointLawIsForced.{u} F) (ct : F.Countable) :
    JointIsForced.{u} F := by
  intro Ω Ω' _ _ μ μ' _ _ S S' fib fib' cal cal' stab stab' t
  rw [← tableAtom μ fib ct, ← tableAtom μ' fib' ct, h fib fib' cal cal' stab stab']

/-- On finite lists the product-law test agrees with the table test. -/
theorem jointLawIsForced_iff (fin : F.Finite) :
    JointLawIsForced.{u} F ↔ JointIsForced.{u} F := by
  classical
  refine ⟨fun h => h.jointIsForced fin.countable, ?_⟩
  intro h Ω Ω' _ _ μ μ' _ _ S S' fib fib' cal cal' stab stab'
  let := fin.to_subtype
  apply Measure.ext_of_singleton
  intro t
  let a := fun p => if hp : p ∈ F then t ⟨p, hp⟩ else 0
  have eq : t = fun p : F => a p := by funext p; simp [a, p.property]
  rw [eq, tableAtom μ fib fin.countable, tableAtom μ' fib' fin.countable]
  exact h fib fib' cal cal' stab stab' a

/-- The finite list that settles the queries may depend on the queries. -/
theorem jointLawIsForced_of_finite_lists
    (cover : ∀ G ⊆ F, G.Finite → ∃ H, G ⊆ H ∧ H ⊆ F ∧ H.Finite ∧ JointIsForced.{u} H) :
    JointLawIsForced.{u} F := by
  intro Ω Ω' _ _ μ μ' _ _ S S' fib fib' cal cal' stab stab'
  let X := fun ω (p : F) => S p ω
  let Y := fun ω (p : F) => S' p ω
  have mx : Measurable X := Measurable.of_eval fun p => (fib p).measurable
  have my : Measurable Y := Measurable.of_eval fun p => (fib' p).measurable
  let P := fun I : Finset F => (μ.map X).map I.restrict
  refine IsProjectiveLimit.unique (P := P) (fun _ => rfl) ?_
  intro I
  obtain ⟨H, sub, incl, fin, h⟩ := cover (Subtype.val '' (I : Set F))
    (by rintro _ ⟨p, -, rfl⟩; exact p.property) (I.finite_toSet.image _)
  have eq := (jointLawIsForced_iff fin).mpr h fib fib'
    (fun p hp => cal p (incl hp)) (fun p hp => cal' p (incl hp))
    (fun p hp q hq => stab p (incl hp) q (incl hq))
    (fun p hp q hq => stab' p (incl hp) q (incl hq))
  let π := fun (t : H → Fin (n + 3)) (p : I) =>
    t ⟨p.val.val, sub ⟨p.val, p.property, rfl⟩⟩
  have mp : Measurable π := Measurable.of_eval fun _ => measurable_pi_apply _
  have small := congrArg (Measure.map π) eq
  have m₁ : Measurable (fun ω (p : H) => S p ω) := .of_eval fun p => (fib p).measurable
  have m₂ : Measurable (fun ω (p : H) => S' p ω) := .of_eval fun p => (fib' p).measurable
  rw [Measure.map_map mp m₁, Measure.map_map mp m₂] at small
  unfold P
  rw [Measure.map_map (Finset.measurable_restrict _) my,
    Measure.map_map (Finset.measurable_restrict _) mx]
  exact small.symm

theorem jointLawFromFiniteLists : JointLawFromFiniteLists.{u} := by
  intro n F laws
  refine ⟨jointLawIsForced_of_finite_lists, ?_⟩
  rintro ⟨c, hc, low⟩
  apply jointLawIsForced_of_finite_lists
  intro G sub fin
  have incl : insert c G ⊆ F := insert_subset hc sub
  refine ⟨insert c G, subset_insert _ _, incl, fin.insert c, ?_⟩
  apply (jointIsForced_iff_lowersOne (fin.insert c) (fun p hp => laws p (incl hp))).mpr
  exact fun p hp q hq => .inr (.inr ⟨c, mem_insert _ _, low p (incl hp), low q (incl hq)⟩)

open Basic.Transformer

/-- Every finite query about the decoder's next-token laws fits in some finite horizon. -/
theorem servedLaws_cover_finite {d h r f l : ℕ} {U B S Ω : Type*}
    [MeasurableSpace Ω] {R : DecoderRun (Fin (n + 3)) d h r f l U B S Ω}
    {u : U} {first : Fin (n + 3)} {tail : List (Fin (n + 3))}
    {G : Set (Fin (n + 3) → ℝ)} (sub : G ⊆ range (R.kernel u first tail)) (fin : G.Finite) :
    ∃ T, G ⊆ servedLaws R u first tail T := by
  have mono : Monotone (servedLaws R u first tail) :=
    fun _ _ le => image_mono fun _ lt => Nat.lt_of_lt_of_le lt le
  induction G, fin using Set.Finite.induction_on with
  | empty => exact ⟨0, empty_subset _⟩
  | @insert p G _ _ ih =>
    obtain ⟨T, ht⟩ := ih ((subset_insert _ _).trans sub)
    obtain ⟨o, rfl⟩ := sub (mem_insert p G)
    exact ⟨max (o.length + 1) T,
      insert_subset ⟨o, Nat.lt_of_succ_le (le_max_left _ _), rfl⟩
        (ht.trans (mono (le_max_right _ _)))⟩

/-- If arbitrarily long finite horizons force the decoder's whole table of answers, then
the law of its answers after all finite histories is unique. The horizons in between need
not themselves force the answers, since later histories can supply missing laws. -/
theorem servedLaws_jointLawIsForced_of_unbounded {d h r f l : ℕ} {U B S Ω : Type*}
    [MeasurableSpace Ω] {R : DecoderRun (Fin (n + 3)) d h r f l U B S Ω}
    {u : U} {first : Fin (n + 3)} {tail : List (Fin (n + 3))}
    (many : ∀ T : ℕ, ∃ L ≥ T, JointIsForced.{u} (servedLaws R u first tail L)) :
    JointLawIsForced.{u} (range (R.kernel u first tail)) := by
  apply jointLawIsForced_of_finite_lists
  intro G sub fin
  have mono : Monotone (servedLaws R u first tail) :=
    fun _ _ le => image_mono fun _ lt => Nat.lt_of_lt_of_le lt le
  obtain ⟨T, ht⟩ := servedLaws_cover_finite sub fin
  obtain ⟨L, le, hL⟩ := many T
  exact ⟨_, ht.trans (mono le), image_subset_range _ _, servedLaws_finite L, hL⟩

end WhichStep.Replay
