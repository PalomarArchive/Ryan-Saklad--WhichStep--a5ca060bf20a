module

public import WhichStep.Parents.TwoVariablesStatement

/-! # Inequalities between probabilities of counterfactuals encode colourings with two variables

The demands of a graph only concern the variable `B` after the variable `A` is set to a vertex. In
every model they hold if and only if, for almost every noise, the answers of `B` to the vertices are
a proper colouring with three colours (`satisfies_colouringDemands_iff`). So a model gives a
colouring, whatever the order of its variables. A colouring gives a model without randomness, in
which `A` comes before `B` (`colourModel`). If `B` comes before `A`, then `B` does not react to `A`
(`value_eq_of_before`). All vertices get the same answer, and this is a proper colouring only if the
graph has no edge.
-/

@[expose] public section

namespace WhichStep.Parents

open MeasureTheory
open scoped Finset
open Basic.Execution (Prefix Program restrict)
open Basic.Sampling (MeasurableFibres)
open Basic.Sequence (Intervention clamp clamp_step eval_clamp_of_none eval_clamp_of_some)

universe u v

/-! ### Values and events -/

section Values

variable {n : ℕ} {D : Type u} {Ω : Type v}

/-- If the equations of a program with countably many values are measurable functions of the noise,
then so are the values of its variables. -/
theorem measurableFibres_eval [Countable D] [MeasurableSpace Ω] (p : Program Ω fun _ : Fin n => D)
    (hp : ∀ i before, MeasurableFibres (p.step i before)) (i : Fin n) :
    MeasurableFibres fun ω => p.eval ω i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro x
    have split : {ω | p.eval ω i = x} =
        ⋃ before : Prefix (fun _ : Fin n => D) i,
          (⋂ (j) (h : j < i), {ω | p.eval ω j = before j h}) ∩ {ω | p.step i before ω = x} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · intro h
        exact ⟨restrict (p.eval ω) i, fun _ _ => rfl, by rw [← p.eval_eq]; exact h⟩
      · rintro ⟨before, same, h⟩
        rw [p.eval_eq, show restrict (p.eval ω) i = before from
          funext fun j => funext fun hj => same j hj]
        exact h
    rw [split]
    exact .iUnion fun before =>
      (MeasurableSet.iInter fun j => .iInter fun hj => ih j hj (before j hj)).inter (hp i before x)

/-- The value at a place depends only on the settings at this place and before it. -/
theorem eval_clamp_congr (p : Program Ω fun _ : Fin n => D) {d d' : Intervention fun _ : Fin n => D}
    (ω : Ω) (i : Fin n) (h : ∀ j ≤ i, d j = d' j) :
    (clamp p d).eval ω i = (clamp p d').eval ω i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [Program.eval_eq, Program.eval_eq, clamp_step, clamp_step, h i le_rfl]
    congr 2
    funext j hj
    exact ih j hj fun l hl => h l (hl.trans hj.le)

namespace SharedNoiseModel

variable (M : SharedNoiseModel.{u, v} n D)

/-- The value of a variable after a setting is a measurable function of the noise. -/
theorem measurableFibres_value [Countable D] (setting : Intervention fun _ : Fin n => D)
    (X : Fin n) : MeasurableFibres (M.value setting X) := by
  refine measurableFibres_eval _ (fun i before x => ?_) _
  rcases h : setting (M.place.symm i) with _ | a
  · simpa only [clamp_step, h, Option.getD_none] using M.fibres i before x
  · simp only [clamp_step, h, Option.getD_some, MeasurableSet.const]

/-- Every event about the model is a measurable set of noises. -/
theorem measurableSet_happens [Countable D] (e : CounterfactualEvent n D) :
    MeasurableSet {ω | M.Happens ω e} := by
  induction e with
  | after setting X x => exact M.measurableFibres_value setting X x
  | not e he => exact he.compl
  | and e f he hf => exact he.inter hf

/-- An event has probability at least one if and only if it happens for almost every noise. -/
theorem one_le_chance_iff [Countable D] (e : CounterfactualEvent n D) :
    1 ≤ M.chance e ↔ ∀ᵐ ω ∂M.law, M.Happens ω e := by
  change 1 ≤ M.law.real {ω | M.Happens ω e} ↔ {ω | M.Happens ω e} ∈ ae M.law
  rw [mem_ae_iff_prob_eq_one (M.measurableSet_happens e), ← ENNReal.toReal_eq_one_iff]
  exact ⟨fun h => le_antisymm measureReal_le_one h, fun h => h.ge⟩

/-- An event has probability at most zero if and only if it fails for almost every noise. -/
theorem chance_le_zero_iff (e : CounterfactualEvent n D) :
    M.chance e ≤ 0 ↔ ∀ᵐ ω ∂M.law, ¬ M.Happens ω e := by
  change M.law.real {ω | M.Happens ω e} ≤ 0 ↔ ∀ᵐ ω ∂M.law, ω ∉ {ω | M.Happens ω e}
  rw [← measure_eq_zero_iff_ae_notMem, ← measureReal_eq_zero_iff]
  exact ⟨fun h => le_antisymm h measureReal_nonneg, fun h => h.le⟩

/-- At least one of two events happens. -/
theorem happens_or (ω : M.Noise) (e f : CounterfactualEvent n D) :
    M.Happens ω (e.or f) ↔ M.Happens ω e ∨ M.Happens ω f := by
  simp only [CounterfactualEvent.or, Happens, not_and_or, not_not]

/-- A variable that comes before `X` does not react if only `X` is set. -/
theorem value_eq_of_before {X Y : Fin n} (before : M.place Y < M.place X)
    {s s' : Intervention fun _ : Fin n => D} (same : ∀ Z, Z ≠ X → s Z = s' Z) (ω : M.Noise) :
    M.value s Y ω = M.value s' Y ω := by
  refine eval_clamp_congr _ _ _ fun j hj => same _ ?_
  rintro rfl
  rw [Equiv.apply_symm_apply] at before
  exact absurd hj (not_le.mpr before)

end SharedNoiseModel

end Values

/-! ### What the demands say -/

section Demands

variable {n : ℕ} (M : SharedNoiseModel.{0, v} 2 (Fin (n + 3)))

/-- The demand of a vertex holds if and only if almost every noise answers the vertex with a
colour. -/
theorem satisfies_vertexDemand_iff (v : Fin n) :
    M.Satisfies (vertexDemand v) ↔
      ∀ᵐ ω ∂M.law, ∃ c, M.value (setVertex v) 1 ω = colourValue n c := by
  have unfolded : M.Satisfies (vertexDemand v) ↔
      1 ≤ M.chance ((hasColour v 0).or ((hasColour v 1).or (hasColour v 2))) := by
    simp [SharedNoiseModel.Satisfies, vertexDemand]
  rw [unfolded, M.one_le_chance_iff]
  refine Filter.eventually_congr (.of_forall fun ω => ?_)
  rw [M.happens_or, M.happens_or]
  constructor
  · rintro (h | h | h)
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  · rintro ⟨c, h⟩
    fin_cases c
    exacts [.inl h, .inr (.inl h), .inr (.inr h)]

/-- The demand of an edge and a colour holds if and only if almost no noise answers both ends of the
edge with this colour. -/
theorem satisfies_edgeDemand_iff (v w : Fin n) (c : Fin 3) :
    M.Satisfies (edgeDemand v w c) ↔
      ∀ᵐ ω ∂M.law, ¬ (M.value (setVertex v) 1 ω = colourValue n c ∧
        M.value (setVertex w) 1 ω = colourValue n c) := by
  have unfolded : M.Satisfies (edgeDemand v w c) ↔
      M.chance ((hasColour v c).and (hasColour w c)) ≤ 0 := by
    simp [SharedNoiseModel.Satisfies, edgeDemand]
  rw [unfolded, M.chance_le_zero_iff]
  rfl

/-- A property of all demands is a property of the demands of the vertices and of the demands of the
edges. -/
theorem forall_mem_colouringDemands {E : List (Fin n × Fin n)}
    {p : CounterfactualInequality 2 (Fin (n + 3)) → Prop} :
    (∀ I ∈ colouringDemands E, p I) ↔
      (∀ v, p (vertexDemand v)) ∧ ∀ e ∈ E, ∀ c, p (edgeDemand e.1 e.2 c) := by
  constructor
  · intro h
    refine ⟨fun v => h _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange v))),
      fun e he c => h _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, ?_⟩))⟩
    exact List.mem_map_of_mem (List.mem_finRange c)
  · rintro ⟨vertices, edges⟩ I hI
    rcases List.mem_append.mp hI with hI | hI
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hI
      exact vertices v
    · obtain ⟨e, he, hI⟩ := List.mem_flatMap.mp hI
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hI
      exact edges e he c

/-- **The models of the demands.** A model with either order satisfies the demands of the graph with
the edges `E` if and only if, for almost every noise, the answers of `B` to the vertices are colours
and the two ends of an edge get different colours. -/
theorem satisfies_colouringDemands_iff (E : List (Fin n × Fin n)) :
    (∀ I ∈ colouringDemands E, M.Satisfies I) ↔
      ∀ᵐ ω ∂M.law, ∃ χ : Fin n → Fin 3, (∀ e ∈ E, χ e.1 ≠ χ e.2) ∧
        ∀ v, M.value (setVertex v) 1 ω = colourValue n (χ v) := by
  rw [forall_mem_colouringDemands]
  simp only [satisfies_vertexDemand_iff, satisfies_edgeDemand_iff]
  constructor
  · rintro ⟨vertices, edges⟩
    have all : ∀ᵐ ω ∂M.law, ∀ e : Fin n × Fin n, e ∈ E → ∀ c,
        ¬ (M.value (setVertex e.1) 1 ω = colourValue n c ∧
          M.value (setVertex e.2) 1 ω = colourValue n c) :=
      ae_all_iff.mpr fun e => ae_all_iff.mpr fun he => ae_all_iff.mpr fun c => edges e he c
    filter_upwards [ae_all_iff.mpr vertices, all] with ω colours different
    choose χ hχ using colours
    exact ⟨χ, fun e he same => different e he (χ e.1) ⟨hχ e.1, by rw [hχ e.2, same]⟩, hχ⟩
  · intro h
    refine ⟨fun v => ?_, fun e he c => ?_⟩
    · filter_upwards [h] with ω ⟨χ, _, hχ⟩ using ⟨χ v, hχ v⟩
    · filter_upwards [h] with ω ⟨χ, proper, hχ⟩ ⟨first, second⟩
      rw [hχ, colourValue, colourValue, Fin.natAdd_inj] at first second
      exact proper e he (first.trans second.symm)

end Demands

/-! ### A model without randomness -/

section Model

variable {n : ℕ}

/-- The colour of a vertex as a value. A value that is a colour stays the same. -/
def colourAnswer (χ : Fin n → Fin 3) : Fin (n + 3) → Fin (n + 3) :=
  Fin.addCases (fun v => colourValue n (χ v)) (colourValue n)

/-- The model without randomness in which `A` and `B` have the places `π 0` and `π 1`. A variable
that comes after `A` is the colour of the vertex `A`. A variable that does not come after `A` is
always the first colour. -/
noncomputable def colourModel (π : Equiv.Perm (Fin 2)) (χ : Fin n → Fin 3) :
    SharedNoiseModel.{0, v} 2 (Fin (n + 3)) where
  Noise := PUnit
  law := Measure.dirac PUnit.unit
  place := π
  equations :=
    ⟨fun i before _ => if h : π 0 < i then colourAnswer χ (before (π 0) h) else colourValue n 0⟩
  fibres _ _ _ := .of_discrete

/-- If `A` comes before `B`, then `B` answers a vertex with its colour. -/
theorem colourModel_value (π : Equiv.Perm (Fin 2)) (χ : Fin n → Fin 3) (first : π 0 < π 1)
    (v : Fin n) (ω : (colourModel.{v} π χ).Noise) :
    (colourModel.{v} π χ).value (setVertex v) 1 ω = colourValue n (χ v) := by
  let d : Intervention fun _ : Fin 2 => Fin (n + 3) := fun i => setVertex v (π.symm i)
  have set : d (π 0) = some (vertexValue v) := by simp [d, setVertex]
  have free : d (π 1) = none := by simp [d, setVertex]
  refine (eval_clamp_of_none (colourModel.{v} π χ).equations d ω free).trans ?_
  refine (dite_eq_left first).trans ?_
  refine (congrArg (colourAnswer χ) (eval_clamp_of_some _ d ω set)).trans ?_
  rw [colourAnswer, vertexValue, Fin.addCases_left]

/-- If `B` comes before `A`, then `B` answers every vertex with the first colour. -/
theorem colourModel_value_of_lt (π : Equiv.Perm (Fin 2)) (χ : Fin n → Fin 3) (first : π 1 < π 0)
    (v : Fin n) (ω : (colourModel.{v} π χ).Noise) :
    (colourModel.{v} π χ).value (setVertex v) 1 ω = colourValue n 0 := by
  let d : Intervention fun _ : Fin 2 => Fin (n + 3) := fun i => setVertex v (π.symm i)
  have free : d (π 1) = none := by simp [d, setVertex]
  exact (eval_clamp_of_none (colourModel.{v} π χ).equations d ω free).trans
    (dite_eq_right first.asymm)

end Model

/-! ### The edges of a graph -/

section Edges

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The pairs in the list of edges. -/
theorem mem_edgeList {e : Fin n × Fin n} : e ∈ edgeList G ↔ e.1 < e.2 ∧ G.Adj e.1 e.2 := by
  obtain ⟨v, w⟩ := e
  simp [edgeList]

/-- The list has one entry for each edge. -/
theorem length_edgeList : (edgeList G).length = #G.edgeFinset := by
  have nodup : (edgeList G).Nodup :=
    ((List.nodup_finRange n).product (List.nodup_finRange n)).filter _
  have mem {e : Fin n × Fin n} : e ∈ (edgeList G).toFinset ↔ e.1 < e.2 ∧ G.Adj e.1 e.2 := by
    rw [List.mem_toFinset, mem_edgeList]
  rw [← List.toFinset_card_of_nodup nodup]
  refine Finset.card_nbij (fun e => s(e.1, e.2)) (fun e he => ?_) ?_ ?_
  · exact SimpleGraph.mem_edgeFinset.mpr (mem.mp he).2
  · rintro ⟨a, b⟩ first ⟨c, d⟩ second same
    rcases Sym2.eq_iff.mp same with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd (mem.mp first).1 (mem.mp second).1.asymm
  · intro e he
    induction e with
    | _ v w =>
      have adj : G.Adj v w := SimpleGraph.mem_edgeFinset.mp he
      rcases lt_or_gt_of_ne adj.ne with lt | lt
      · exact ⟨(v, w), mem.mpr ⟨lt, adj⟩, rfl⟩
      · exact ⟨(w, v), mem.mpr ⟨lt, adj.symm⟩, Sym2.eq_swap⟩

/-- A map gives the two ends of each listed edge different colours if and only if it is a proper
colouring. -/
theorem forall_mem_edgeList_ne_iff {χ : Fin n → Fin 3} :
    (∀ e ∈ edgeList G, χ e.1 ≠ χ e.2) ↔ ∀ ⦃v w⦄, G.Adj v w → χ v ≠ χ w := by
  constructor
  · intro h v w adj
    rcases lt_or_gt_of_ne adj.ne with lt | lt
    · exact h (v, w) ((mem_edgeList G).mpr ⟨lt, adj⟩)
    · exact (h (w, v) ((mem_edgeList G).mpr ⟨lt, adj.symm⟩)).symm
  · exact fun h e he => h ((mem_edgeList G).mp he).2

end Edges

/-! ### The two theorems -/

/-- The models of the demands of a graph are the random proper colourings. With `B` before `A` they
exist only if the graph has no edge. -/
theorem twoVariablesOrder : TwoVariablesOrder.{v} := by
  intro n G _
  have models (M : SharedNoiseModel.{0, v} 2 (Fin (n + 3))) :
      (∀ I ∈ colouringDemands (edgeList G), M.Satisfies I) ↔
        ∀ᵐ ω ∂M.law, ∃ χ : G.Coloring (Fin 3),
          ∀ v, M.value (setVertex v) 1 ω = colourValue n (χ v) := by
    rw [satisfies_colouringDemands_iff]
    refine Filter.eventually_congr (.of_forall fun ω => ⟨?_, ?_⟩)
    · rintro ⟨χ, proper, hχ⟩
      exact ⟨.mk χ fun {_ _} adj => (forall_mem_edgeList_ne_iff G).mp proper adj, hχ⟩
    · rintro ⟨χ, hχ⟩
      exact ⟨χ, (forall_mem_edgeList_ne_iff G).mpr fun _ _ adj => χ.valid adj, hχ⟩
  refine ⟨models, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨M, -, h⟩
    obtain ⟨_, χ, -⟩ := ((models M).mp h).exists
    exact ⟨χ⟩
  · rintro ⟨χ⟩
    have first : Equiv.refl (Fin 2) 0 < Equiv.refl (Fin 2) 1 := by decide
    exact ⟨colourModel (Equiv.refl _) χ, first, (models _).mpr (.of_forall fun ω =>
      ⟨χ, fun v => colourModel_value _ χ first v ω⟩)⟩
  · rintro ⟨M, first, h⟩
    obtain ⟨ω, χ, hχ⟩ := ((models M).mp h).exists
    refine SimpleGraph.eq_bot_iff_forall_not_adj.mpr fun v w adj => χ.valid adj ?_
    have same : M.value (setVertex v) 1 ω = M.value (setVertex w) 1 ω := by
      refine M.value_eq_of_before first (fun Z hZ => ?_) ω
      rw [Fin.eq_one_of_ne_zero Z hZ]
      rfl
    rwa [hχ, hχ, colourValue, colourValue, Fin.natAdd_inj] at same
  · rintro rfl
    have first : Equiv.swap (0 : Fin 2) 1 1 < Equiv.swap (0 : Fin 2) 1 0 := by decide
    exact ⟨colourModel (Equiv.swap 0 1) fun _ => 0, first, (models _).mpr (.of_forall fun ω =>
      ⟨.mk (fun _ => 0) fun {_ _} adj => absurd adj id,
        fun v => colourModel_value_of_lt _ _ first v ω⟩)⟩

/-- The demands of a graph have a common model with two variables if and only if the graph has a
proper colouring with three colours. -/
theorem twoVariablesEncodeColourings : TwoVariablesEncodeColourings := by
  intro n G _
  obtain ⟨models, first, -⟩ := twoVariablesOrder.{0} n G
  refine ⟨⟨?_, fun h => ?_⟩, ?_, ?_⟩
  · rintro ⟨M, h⟩
    obtain ⟨_, χ, -⟩ := ((models M).mp h).exists
    exact ⟨χ⟩
  · obtain ⟨M, -, hM⟩ := first.mpr h
    exact ⟨M, hM⟩
  · simp [colouringDemands, List.length_flatMap, length_edgeList, mul_comm]
  · exact forall_mem_colouringDemands.mpr ⟨fun v => ⟨_, .inl rfl⟩, fun e _ c => ⟨_, .inr rfl⟩⟩

end WhichStep.Parents
