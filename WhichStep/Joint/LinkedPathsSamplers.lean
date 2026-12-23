module

public import WhichStep.Joint.LinkedPathsMarks
public import WhichStep.Joint.Support

/-! # Linked samplers are laws of the whole table

A linked sampler draws a random table of natural answers, and the law of this table obeys the chain
condition (`chained_tableLaw`). Every law with the chain condition comes from a linked sampler:
every step reads its own copy of one random table (`exists_sampler_of_law`). So questions about
linked samplers are questions about laws on a finite set of tables.
-/

@[expose] public section

namespace WhichStep.Joint.Linked

open MeasureTheory Basic.Sequence Basic.Probability
open Basic.Sampling (MeasurableFibres measureReal_mem_eq_eventMass)
open Replay

variable {V : Type} {T n : ℕ}

/-! ### Response tables and finite tables -/

/-- The answers of a response table in the subtree of `h` with `n` steps left. -/
def tableOf (u : List V → V) : (n : ℕ) → List V → Table V n
  | 0, _ => ()
  | n + 1, h => node (u h) fun a => tableOf u n (h ++ [a])

/-- The answer of a finite table at a history that is shorter than its number of steps. -/
def look [Inhabited V] : {n : ℕ} → Table V n → List V → V
  | 0, _, _ => default
  | _ + 1, t, [] => t.1
  | _ + 1, t, a :: h => look (t.2 a) h

/-- Along a path the finite table gives the answers of the response table. -/
theorem along_tableOf (u : List V → V) (n : ℕ) (h : List V) (x : Fin n → V) :
    along (tableOf u n h) x = fun r => u (before h x r) := by
  induction n generalizing h with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [tableOf, along_node, ih]
    funext r
    refine Fin.cases ?_ (fun r => ?_) r
    · simp [before_zero]
    · simp [before_succ]

/-- A finite table is known from its answers at all histories. -/
theorem tableOf_eq [Inhabited V] {n : ℕ} (t : Table V n) {u : List V → V} {h : List V}
    (same : ∀ g, g.length < n → u (h ++ g) = look t g) : tableOf u n h = t := by
  induction n generalizing h with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    have root : u h = t.1 := by simpa [look] using same [] (by simp)
    have rest (a : V) : tableOf u n (h ++ [a]) = t.2 a := ih (t.2 a) fun g hg => by
      simpa [look] using same (a :: g) (by simpa using hg)
    rw [tableOf, root, funext rest]
    rfl

/-- Two ways to read a finite table along a path. -/
theorem look_before [Inhabited V] (t : Table V n) (x : Fin n → V) (r : Fin n) :
    look t (before [] x r) = along t x r := by
  have same := along_tableOf (look t) n [] x
  rw [tableOf_eq t fun g _ => by simp] at same
  exact (congrFun same r).symm

/-- The failing event in words: all recorded answers at `h` and below it are given, and no
transcript through `h` satisfies the question. -/
theorem tableOf_mem_fails [Inhabited V] (u : List V → V) (s : Fin T → V)
    (Q : (Fin T → V) → (Fin T → V) → Prop) (n : ℕ) (h z : List V) (len : h.length + n = T) :
    tableOf u n h ∈ Fails s Q n h z ↔
      (∀ i, h <+: before [] s i → u (before [] s i) = s i) ∧
        ∀ x : Fin n → V, ¬ Q (string (h ++ List.ofFn x))
          (string (z ++ List.ofFn fun r => u (before h x r))) := by
  induction n generalizing h z with
  | zero =>
    have none (i : Fin T) : ¬ h <+: before [] s i := fun p => by
      have := p.length_le
      rw [length_before_nil] at this
      omega
    simp [Fails, none]
  | succ n ih =>
    change (u h ∈ agreeing s h ∧
      ∀ a, tableOf u n (h ++ [a]) ∈ Fails s Q n (h ++ [a]) (z ++ [u h])) ↔ _
    have split (a : V) := ih (h ++ [a]) (z ++ [u h]) (by simp; omega)
    simp only [split, forall_and, Fin.forall_fin_succ_pi, ← and_assoc]
    refine and_congr ⟨fun all i on => ?_, fun all => ⟨fun i e => ?_, fun a i on => ?_⟩⟩ ?_
    · obtain ⟨l, hl⟩ := on
      cases l with
      | nil =>
        rw [List.append_nil] at hl
        rw [← hl]
        exact all.1 i hl
      | cons a l => exact all.2 a i ⟨l, by simpa using hl⟩
    · rw [e]
      exact all i (e ▸ List.prefix_rfl)
    · exact all i ((List.prefix_append h [a]).trans on)
    · refine forall_congr' fun a => forall_congr' fun x => ?_
      simp [List.ofFn_succ, before_zero, before_succ]

/-- A transcript is recovered from its list of tokens. -/
theorem string_ofFn [Inhabited V] (x : Fin T → V) : string (List.ofFn x) = x := by
  funext i
  simp [string]

/-- At the root the failing event says that the table produces the recorded run and has no
transcript that satisfies the question. -/
theorem tableOf_mem_fails_root [Inhabited V] (u : List V → V) (s : Fin T → V)
    (Q : (Fin T → V) → (Fin T → V) → Prop) :
    tableOf u T [] ∈ Fails s Q T [] [] ↔ (∀ i, u (before [] s i) = s i) ∧ ¬ SomePath Q u := by
  rw [tableOf_mem_fails u s Q T [] [] (by simp)]
  change _ ↔ _ ∧ ¬ ∃ x, Q x fun r => u (before [] x r)
  simp [string_ofFn]

/-! ### From a linked sampler to a law of tables -/

variable [Inhabited V] {Ω : Type} [MeasurableSpace Ω] {P : Measure (Fin T → Ω)}
  {f : List V → Ω → V} {K : TokenKernel V}

/-- Every natural answer is a random variable. -/
theorem measurableFibres_response (fibres : ∀ h, MeasurableFibres (f h)) (h : List V) :
    MeasurableFibres fun w : Fin T → Ω => response f w h := by
  intro a
  unfold response
  by_cases lt : h.length < T
  · simp only [lt, dite_true]
    have eval : Measurable fun w : Fin T → Ω => w ⟨h.length, lt⟩ := measurable_pi_apply _
    exact eval (fibres h a)
  · simp only [lt, dite_false]
    exact MeasurableSet.const _

/-- The law of the table of all natural answers. -/
noncomputable def tableLaw (P : Measure (Fin T → Ω)) (f : List V → Ω → V) (t : Table V T) : ℝ :=
  P.real {w | tableOf (response f w) T [] = t}

variable [Fintype V]

/-- The table of all natural answers is a random variable. -/
theorem measurableFibres_tableOf (fibres : ∀ h, MeasurableFibres (f h)) (n : ℕ) (h : List V) :
    MeasurableFibres fun w : Fin T → Ω => tableOf (response f w) n h := by
  induction n generalizing h with
  | zero => exact fun t => by simp [Subsingleton.elim _ t]
  | succ n ih =>
    intro t
    have eq : {w : Fin T → Ω | tableOf (response f w) (n + 1) h = t} =
        {w | response f w h = t.1} ∩ ⋂ a, {w | tableOf (response f w) n (h ++ [a]) = t.2 a} := by
      ext w
      simp only [tableOf, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, ← funext_iff]
      exact Prod.ext_iff
    rw [eq]
    exact (measurableFibres_response fibres h t.1).inter
      (MeasurableSet.iInter fun a => ih (h ++ [a]) (t.2 a))

variable [DecidableEq V]

/-- The chance that the random table has a property is the mass of this property. -/
theorem real_tableOf_mem [IsFiniteMeasure P] (fibres : ∀ h, MeasurableFibres (f h))
    (S : Set (Table V T)) :
    P.real {w | tableOf (response f w) T [] ∈ S} = eventMass (tableLaw P f) S :=
  measureReal_mem_eq_eventMass P (measurableFibres_tableOf fibres T []) S

/-- The random table of a linked sampler obeys the chain condition. -/
theorem chained_tableLaw [IsFiniteMeasure P] (hP : LooksRight K 0 P f) :
    Chained K [] 1 (tableLaw P f) where
  nonneg _ := measureReal_nonneg
  law x y := by
    rw [one_mul, ← hP.law [] rfl x y, ← real_tableOf_mem hP.fibres]
    congr 1
    ext w
    simp [along_tableOf, funext_iff, response_at]

/-- Every property of the table of natural answers is an event. -/
theorem measurableSet_tableOf (fibres : ∀ h, MeasurableFibres (f h)) (S : Set (Table V T)) :
    MeasurableSet {w : Fin T → Ω | tableOf (response f w) T [] ∈ S} := by
  have eq : {w : Fin T → Ω | tableOf (response f w) T [] ∈ S} =
      ⋃ t ∈ S, {w | tableOf (response f w) T [] = t} := by
    ext w
    simp
  rw [eq]
  exact MeasurableSet.biUnion (Set.to_countable _) fun t _ =>
    measurableFibres_tableOf fibres T [] t

omit [Fintype V] [DecidableEq V] [Inhabited V] in
/-- Whether there is a successful path can be read off the finite table. -/
theorem somePath_iff (Q : (Fin T → V) → (Fin T → V) → Prop) (u : List V → V) :
    SomePath Q u ↔ tableOf u T [] ∈ {t : Table V T | ∃ x, Q x (along t x)} := by
  simp only [Set.mem_ofPred_eq, along_tableOf]
  rfl

/-- That there is a successful path is an event. -/
theorem measurableSet_somePath (fibres : ∀ h, MeasurableFibres (f h))
    (Q : (Fin T → V) → (Fin T → V) → Prop) :
    MeasurableSet {w : Fin T → Ω | SomePath Q (response f w)} := by
  simp only [somePath_iff]
  exact measurableSet_tableOf fibres _

omit [Fintype V] [DecidableEq V] [Inhabited V] in
/-- The mass `m_∅` at the root is the probability of the recorded run. -/
theorem run_mass (hP : LooksRight K 0 P f) (s : Fin T → V) :
    P.real {w | rollout f [] T w = s} = recordMass K s [] := by
  rw [hP.run_law rfl, traceMass_prod, recordMass_nil]

omit [Fintype V] [DecidableEq V] [Inhabited V] in
/-- Under every linked sampler `m_h` is the probability of all recorded answers at `h` and below. -/
theorem _root_.WhichStep.Joint.linked_masses : LinkedMasses := by
  intro V _ _ T K hK Ω _ P _ f hP s
  classical
  refine ⟨fun h => ?_, run_mass hP s⟩
  by_cases on : h <+: List.ofFn s
  · let y (w : Fin T → Ω) (r : Fin T) : V := f (before [] s r) (w r)
    have fibres : MeasurableFibres y := by
      intro x
      have box : {w | y w = x} = Set.univ.pi fun r => {z | f (before [] s r) z = x r} := by
        ext w
        simp [y, funext_iff]
      rw [box]
      exact MeasurableSet.univ_pi fun r => hP.fibres _ _
    have law : (fun x => P.real {w | y w = x}) = tensor fun r => K (before [] s r) := by
      funext x
      simp only [y, funext_iff]
      exact hP.law [] rfl s x
    have below (i : Fin T) : h <+: before [] s i ↔ h.length ≤ i.val := by
      constructor
      · exact fun p => p.length_le.trans_eq (length_before_nil s i)
      · exact fun le => List.prefix_of_prefix_length_le on (recorded_prefix s i)
          (le.trans_eq (length_before_nil s i).symm)
    let S (r : Fin T) : Set V := if h.length ≤ r.val then {s r} else Set.univ
    have same : {w | ∀ i, h <+: before [] s i → response f w (before [] s i) = s i} =
        {w | y w ∈ {x | ∀ r, x r ∈ S r}} := by
      ext w
      refine forall_congr' fun i => ?_
      rw [below, response_at]
      by_cases le : h.length ≤ i.val <;> simp [S, le, y]
    rw [same, measureReal_mem_eq_eventMass P fibres, law, eventMass_tensor_pi, recordMass,
      ite_eq_left on, Finset.prod_filter]
    refine Finset.prod_congr rfl fun r _ => ?_
    by_cases le : h.length ≤ r.val
    · simp [S, le, eventMass_singleton]
    · simp [S, le, eventMass_def, (hK _).sum_eq_one]
  · have none (i : Fin T) : ¬ h <+: before [] s i := fun p => on (p.trans (recorded_prefix s i))
    simp [none, recordMass_off on]

/-- The chance of a successful path given the run is what the failing event leaves of the mass of
the run. -/
theorem onLinkedRun_eq [IsFiniteMeasure P] (hP : LooksRight K 0 P f) (s : Fin T → V)
    (Q : (Fin T → V) → (Fin T → V) → Prop) :
    onLinkedRun P f s (SomePath Q) =
      (recordMass K s [] - eventMass (tableLaw P f) (Fails s Q T [] [])) /
        recordMass K s [] := by
  have meas := measurableFibres_rollout f hP.fibres [] T s
  have split := measureReal_inter_add_sdiff (μ := P) (s := {w | rollout f [] T w = s})
    (measurableSet_somePath hP.fibres Q)
  have rest : {w | rollout f [] T w = s} \ {w | SomePath Q (response f w)} =
      {w : Fin T → Ω | tableOf (response f w) T [] ∈ Fails s Q T [] []} := by
    ext w
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, tableOf_mem_fails_root, rollout_eq_iff,
      response_at]
  rw [rest, run_mass hP, real_tableOf_mem hP.fibres] at split
  rw [onLinkedRun, measureReal_cond_eq_div _ meas, run_mass hP, ← split]
  congr 1
  ring

omit [Fintype V] [DecidableEq V] [Inhabited V] in
/-- Conditioning on a run of positive probability gives a probability measure. -/
theorem isProbabilityMeasure_onRun [IsFiniteMeasure P] (hP : LooksRight K 0 P f)
    {s : Fin T → V} (hs : Observed K s) :
    IsProbabilityMeasure (ProbabilityTheory.cond P {w | rollout f [] T w = s}) := by
  apply ProbabilityTheory.cond_isProbabilityMeasure
  intro zero
  have pos := recordMass_pos hs []
  rw [← run_mass hP, measureReal_def, zero] at pos
  exact lt_irrefl _ pos

/-- The chances of success and of failure add up to one. -/
theorem onLinkedRun_not [IsFiniteMeasure P] (hP : LooksRight K 0 P f) {s : Fin T → V}
    (hs : Observed K s) (Q : (Fin T → V) → (Fin T → V) → Prop) :
    onLinkedRun P f s (fun u => ¬ SomePath Q u) = 1 - onLinkedRun P f s (SomePath Q) := by
  have _ := isProbabilityMeasure_onRun hP hs
  exact probReal_compl_eq_one_sub (measurableSet_somePath hP.fibres Q)

/-! ### From a law of tables to a linked sampler -/

omit [Fintype V] [DecidableEq V] in
/-- **One random table for all steps.** Every step reads the row of its history in its own copy of
one random table. If the answers along every chain are independent and have the laws of the kernel,
this is a linked sampler. -/
theorem _root_.WhichStep.Joint.shared_table : SharedTable := by
  intro V _ T K Ω _ P _ u fibres chain
  have copy : Measurable fun (w : Ω) (_ : Fin T) => w :=
    measurable_pi_iff.mpr fun _ => measurable_id
  refine ⟨⟨fibres, fun h hh x y => ?_⟩, fun w h lt => by simp [response, lt]⟩
  obtain rfl : h = [] := List.length_eq_zero_iff.mp hh
  have box : {w : Fin T → Ω | ∀ r, u (before [] x r) (w r) = y r} =
      Set.univ.pi fun r => {w | u (before [] x r) w = y r} := by
    ext w
    simp
  rw [← chain x y, map_measureReal_apply copy (box ▸ MeasurableSet.univ_pi fun r => fibres _ _)]
  rfl

/-- **Every law with the chain condition occurs.** Draw one table from this law and give every step
its own copy of it. -/
theorem exists_sampler_of_law (hK : IsRowStochastic K) {M : Table V T → ℝ}
    (hM : Chained K [] 1 M) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure (Fin T → Ω)) (f : List V → Ω → V),
      IsProbabilityMeasure P ∧ LooksRight K 0 P f ∧ tableLaw P f = M := by
  let _ : MeasurableSpace (Table V T) := ⊤
  have _ : MeasurableSingletonClass (Table V T) := ⟨fun _ => trivial⟩
  have prob := hM.isProbVec hK
  have fibres (h : List V) : MeasurableFibres fun t : Table V T => look t h := fun _ => trivial
  have copy : Measurable fun (t : Table V T) (_ : Fin T) => t := measurable_from_top
  obtain ⟨looks, rows⟩ := shared_table (P := toMeasure M prob) (K := K) fibres fun x y => by
    rw [toMeasure_real, ← one_mul (∏ r, _), ← hM.law x y]
    congr 1
    ext t
    simp [look_before, funext_iff]
  refine ⟨Table V T, ⊤, _, _, (Measure.isProbabilityMeasure_map_iff copy.aemeasurable).mpr
    inferInstance, looks, funext fun t => ?_⟩
  have same (t' : Table V T) : tableOf (response (fun h t => look t h) fun _ => t') T [] = t' :=
    tableOf_eq t' fun g hg => rows t' g hg
  rw [tableLaw, map_measureReal_apply copy (measurableFibres_tableOf fibres T [] t), toMeasure_real]
  simp only [Set.preimage, Set.mem_ofPred_eq, same]
  exact eventMass_singleton M t

end WhichStep.Joint.Linked
