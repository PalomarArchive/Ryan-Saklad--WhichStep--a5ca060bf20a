module

public import WhichStep.Replay.BlameRangeAttained
public import WhichStep.Replay.PairsOfRuns
public import WhichStep.Replay.RescueLawOnlyStatement
public import WhichStep.Replay.RescueVersions

/-! # Colourings and rescues for samplers that read only the next-token law

Many samplers are one function of the next-token law and the noise. With such a sampler two
histories with the same law get the same answer. The kernel of `RescueVersions.lean` is built from a
graph, and its laws tell all vertices and all edges apart. So the sampler for a colouring is a
function of the law and the noise, up to a noise that it does not use (`exists_law_extension`).

* `le_version_rescue`: for every sampler the change saves the run with probability at least
  `b / (q ^ 2 n ^ 3 k)`, if every colouring leaves at least `b` edges with two ends of the same
  colour. The versions of the colours do not help, because the last two steps do not read them.
* `mem_lawValues_of_colouring`: for every colouring some sampler that reads only the next-token law
  attains the number that belongs to it.
* `lawRescueEncodesColourings`: with five or more later steps, the range for these samplers encodes
  whether three colours are enough for a graph.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open scoped Finset
open Basic.Probability (IsRowStochastic isProbVec_uniformVec pushMass pushMass_integral toMeasure
  uniformVec uniformVec_apply)
open Basic.Sampling (MeasurableFibres sharedNoiseTable)
open Basic.Sequence (TokenKernel)

universe u v

/-- A sampler that reads only the next-token law is a sampler. So every value that a question has
under such samplers is a value under some sampler. -/
theorem lawValues_subset_pairValues {V : Type u} [Fintype V] {K : TokenKernel V}
    (hK : IsRowStochastic K) (c : List V → List V → ℝ) (m : ℕ) (h h' : List V) :
    lawValues K c m h h' ⊆ pairValues K c m h h' := by
  rintro r ⟨U, _, μ, S, _, fibres, exact, eq⟩
  exact ⟨U, _, μ, fun g => S (K g), inferInstance,
    ⟨fun g => fibres _, fun g _ => exact _ (hK g)⟩, eq⟩

variable {n q e : ℕ}

open ColourToken

/-! ### The outcomes -/

/-- The outcome that is `1` if the sixth token is the bit `1`. It does not read the versions. -/
def versionBit (h : List (ColourToken n q (Fin e) × Bool)) : ℝ :=
  sixthBit (h.map Prod.fst)

/-- The outcome with the opposite meaning after the change. It does not read the versions. -/
def oppositeVersionBit (h : List (ColourToken n q (Fin e) × Bool)) : ℝ :=
  oppositeSixthBit (h.map Prod.fst)

/-- For a transcript that starts with six tokens `w`, the outcome reads only `w`. -/
private theorem versionBit_append {w : List (ColourToken n q (Fin e) × Bool)}
    (x : List (ColourToken n q (Fin e) × Bool)) (hw : w.length = 6) :
    versionBit (w ++ x) = versionBit w := by
  have here := sixthBit_append [] (w := w.map Prod.fst) (by simpa using hw)
  rw [versionBit, versionBit, List.map_append, sixthBit_append _ (by simpa using hw), ← here,
    List.append_nil]

/-- The steps after the fifth do not change the chance that the change saves the run. -/
private theorem pairMean_versionBit {U : Type v} [MeasurableSpace U] {μ : Measure U}
    [IsProbabilityMeasure μ]
    {f : List (ColourToken n q (Fin e) × Bool) → U → ColourToken n q (Fin e) × Bool}
    (fibres : ∀ h, MeasurableFibres (f h)) {x y : ColourToken n q (Fin e) × Bool} (k : ℕ) :
    pairMean μ f (rescues versionBit) (k + 5) [x] [y] =
      pairMean μ f (rescues versionBit) 5 [x] [y] := by
  rw [Nat.add_comm k 5]
  exact pairMean_add_of_readsFirst fibres (readsFirst_rescues
    (fun _ z hw => versionBit_append z hw) fun _ z hw => versionBit_append z hw) k

/-- The outcome lies in the interval `[0, 1]`. -/
private theorem versionBit_mem_Icc (h : List (ColourToken n q (Fin e) × Bool)) :
    versionBit h ∈ Icc (0 : ℝ) 1 := by
  rcases sixthBit_eq_zero_or_one (h.map Prod.fst) with eq | eq <;> simp [versionBit, eq]

/-! ### Every sampler -/

section Sampler

variable {first second : Fin e → Fin n} {U : Type v} [MeasurableSpace U] {μ : Measure U}
  [IsProbabilityMeasure μ]
  {f : List (ColourToken n q (Fin e) × Bool) → U → ColourToken n q (Fin e) × Bool}

/-- The run after two later steps. It drew the vertex `v`. -/
private abbrev versionRun (v : Fin n) : List (ColourToken n q (Fin e) × Bool) :=
  [(bit false, true), (vertex v, true), (blank, true)]

/-- The replay after two later steps. It drew the edge `i`. -/
private abbrev versionReplay (i : Fin e) : List (ColourToken n q (Fin e) × Bool) :=
  [(bit true, true), (blank, true), (edge i, true)]

/-- The first three later steps. They draw a vertex in the run and, independently, an edge in the
replay. Then one noise gives every vertex and every edge its answer. -/
private theorem mean_vertex_edge (hf : IsSampler (versionKernel first second) 6 μ f)
    (c : List (ColourToken n q (Fin e) × Bool) → List (ColourToken n q (Fin e) × Bool) → ℝ) :
    pairMean μ f c 5 [(bit false, true)] [(bit true, true)] =
      (∫ z, ∑ v, ∑ i, pairMean μ f c 2 (versionRun v ++ [f (versionRun v) z])
        (versionReplay i ++ [f (versionReplay i) z]) ∂μ) / (n * e) := by
  have third (v : Fin n) (i : Fin e) :=
    integrable_pairMean (μ := μ) hf.fibres c 2 (versionRun v) (versionReplay i)
  rw [pairMean_draw_first hf (X := Fin n) (e := fun v => (vertex v, true)) (p := uniformVec (Fin n))
      (b := (blank, true)) (by simp) (by simp) rfl rfl,
    integral_finsetSum _ fun v _ => integrable_finsetSum _ fun i _ => third v i, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pairMean_draw_second hf (X := Fin e) (e := fun i => (edge i, true)) (p := uniformVec (Fin e))
      (b := (blank, true)) (by simp) (by simp) rfl rfl,
    integral_finsetSum _ fun i _ => third v i, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pairMean_succ hf.fibres, uniformVec_apply, uniformVec_apply, Fintype.card_fin,
    Fintype.card_fin]
  simp only [List.cons_append, List.nil_append]
  ring

/-- The chance of success with one token left, for a history whose next token is a bit. -/
private theorem value_success (g : List (ColourToken n q (Fin e) × Bool)) (len : g.length = 5)
    {p : Fin n × Fin q} {b : Bool}
    (row : colourRow first second (g.map Prod.fst) = .success (finProdFinEquiv p + b.toNat)) :
    value (versionKernel first second) versionBit 1 g =
      ((finProdFinEquiv p : ℕ) + b.toNat : ℝ) / (n * q : ℕ) := by
  have le : (finProdFinEquiv p : ℕ) + b.toNat ≤ n * q := by
    have := b.toNat_le
    have := (finProdFinEquiv p).isLt
    omega
  have law := congrFun (pushMass_rank_lt finProdFinEquiv (finProdFinEquiv p).pos le) true
  rw [Basic.Probability.bernoulliVec_apply_true, pushMass] at law
  have read (x : ColourToken n q (Fin e) × Bool) :
      versionBit (g ++ [x]) = if x.1 = bit true then 1 else 0 := by
    have here := sixthBit_append [] (w := g.map Prod.fst ++ [x.1]) (by simp [len])
    rw [List.append_nil, lastIs_append] at here
    rw [versionBit, List.map_append]
    exact here
  rw [value_one_step]
  simp only [value_at_end, read]
  rw [versionKernel, row, rowLaw, pushMass_integral]
  push_cast at law ⊢
  rw [← law]
  exact Finset.sum_congr rfl fun p _ => by simp

/-- The last two steps, for every sampler. The versions `b` and `b'` of the colours do not
matter. -/
private theorem marks_le_version (hf : IsSampler (versionKernel first second) 6 μ f) (v : Fin n)
    (i : Fin e) (x : Fin q) (y : Fin q × Fin q) (b b' : Bool) :
    (marks first second v i x y : ℝ) / (n * q) ^ 2 ≤
      pairMean μ f (rescues versionBit) 2 (versionRun v ++ [(colour x, b)])
        (versionReplay i ++ [(colours y, b')]) := by
  rw [pairMean_eq_coupledTrace_mean hf.fibres, ← Nat.cast_mul]
  exact card_div_sq_le_lastTwo (K := versionKernel first second) versionBit_mem_Icc
    finProdFinEquiv (pick := fun p => (pair p, true))
    (φ := colourMark first second (vertex v) blank (colour x))
    (φ' := colourMark first second blank (edge i) (colours y))
    (J := fun g g' => sharedNoiseTable μ (f g) (f g')) rfl rfl
    (fun u => value_success _ rfl rfl) (fun u => value_success _ rfl rfl)
    ((hf.law _ (by simp)).isCoupling (hf.law _ (by simp)) (hf.fibres _) (hf.fibres _))
    fun a a' => (hf.law _ (by simp)).isCoupling (hf.law _ (by simp)) (hf.fibres _) (hf.fibres _)

/-- **Every sampler.** If every colouring of the vertices with `q` colours leaves at least `b` edges
with two ends of the same colour, then for every sampler with the kernel `versionKernel` the change
saves the run with probability at least `b / (q ^ 2 n ^ 3 k)`, where `k` is the number of edges. -/
theorem le_version_rescue (hf : IsSampler (versionKernel first second) 6 μ f) {b : ℕ}
    (bad : ∀ χ : Fin n → Fin q, b ≤ badEdges first second χ) :
    (b : ℝ) / (q ^ 2 * n ^ 3 * e) ≤
      pairMean μ f (rescues versionBit) 5 [(bit false, true)] [(bit true, true)] := by
  have bound : ∀ᵐ z ∂μ, (b : ℝ) / (n * q) ^ 2 ≤
      ∑ v, ∑ i, pairMean μ f (rescues versionBit) 2 (versionRun v ++ [f (versionRun v) z])
        (versionReplay i ++ [f (versionReplay i) z]) := by
    filter_upwards [
      ae_all_iff.mpr fun v : Fin n => ae_exists_draw (e := fun z : Fin n × Fin q =>
        (colour z.2, decide (z.1 < v))) (hf.law (versionRun v) (by simp)),
      ae_all_iff.mpr fun i : Fin e => ae_exists_draw
        (e := fun z : Fin e × {y : Fin q × Fin q // y.1 ≠ y.2} => (colours z.2.1, decide (z.1 < i)))
        (hf.law (versionReplay i) (by simp))] with z hz hz'
    choose x hx using hz
    choose y hy using hz'
    have count : b ≤ ∑ v, ∑ i, marks first second v i (x v).2 (y i).2.1 := by
      rw [Finset.sum_comm]
      refine (bad fun v => (x v).2).trans ?_
      rw [badEdges, Finset.card_filter]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with h
      · exact one_le_sum_marks (fun v => (x v).2) i (y i).2.2 h
      · exact Nat.zero_le _
    calc (b : ℝ) / (n * q) ^ 2
        ≤ (∑ v, ∑ i, (marks first second v i (x v).2 (y i).2.1 : ℝ)) / (n * q) ^ 2 := by
          gcongr
          exact_mod_cast count
      _ = ∑ v, ∑ i, (marks first second v i (x v).2 (y i).2.1 : ℝ) / (n * q) ^ 2 := by
          simp only [Finset.sum_div]
      _ ≤ _ := Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun i _ => by
          rw [hx, hy]
          exact marks_le_version hf v i _ _ _ _
  have mean := integral_mono_ae (integrable_const _) (integrable_finsetSum _ fun v _ =>
    integrable_finsetSum _ fun i _ =>
      integrable_pairMean hf.fibres _ 2 (versionRun v) (versionReplay i)) bound
  rw [integral_const, probReal_univ, one_smul] at mean
  rw [mean_vertex_edge hf]
  calc (b : ℝ) / (q ^ 2 * n ^ 3 * e) = b / (n * q) ^ 2 / (n * e) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right mean (by positivity)

end Sampler

/-! ### Samplers that read only the next-token law -/

variable {first second : Fin e → Fin n}

/-- **One colouring.** Let there be an edge and at least two colours. For every colouring `χ` of the
vertices some sampler that reads only the next-token law makes the change save the run with
probability exactly `b / (q ^ 2 n ^ 3 k)`, where `k` is the number of edges and `b` the number of
edges whose two ends have the same colour. The number `k + 5` of later steps is any number from five
on. -/
theorem mem_lawValues_of_colouring [Nontrivial (Fin q)] [Nonempty (Fin e)] (χ : Fin n → Fin q)
    (k : ℕ) :
    (badEdges first second χ : ℝ) / (q ^ 2 * n ^ 3 * e) ∈
      lawValues (versionKernel (q := q) first second) (rescues versionBit) (k + 5)
        [(bit false, true)] [(bit true, true)] := by
  have _ : Nonempty (Fin n) := ⟨first (Classical.arbitrary _)⟩
  let _ : MeasurableSpace (ColourNoise n q (Fin e)) := ⊤
  have _ : MeasurableSingletonClass (ColourNoise n q (Fin e)) := ⟨fun _ => trivial⟩
  have hK := isRowStochastic_versionKernel (q := q) (first := first) (second := second)
  have choice (i : Fin e) : ∃ y : {y : Fin q × Fin q // y.1 ≠ y.2}, y.1.1 = χ (first i) ∧
      (y.1.2 = χ (second i) ↔ χ (first i) ≠ χ (second i)) := by
    by_cases h : χ (first i) = χ (second i)
    · obtain ⟨c, hc⟩ := exists_ne (χ (first i))
      exact ⟨⟨(χ (first i), c), hc.symm⟩, rfl, fun eq => (hc (eq.trans h.symm)).elim,
        fun ne => (ne h).elim⟩
    · exact ⟨⟨(χ (first i), χ (second i)), h⟩, rfl, fun _ => h, fun _ => rfl⟩
  choose ψ right right' using choice
  let ν := toMeasure (uniformVec (ColourNoise n q (Fin e))) isProbVec_uniformVec
  have fin (h) : MeasurableFibres (versionSampler first second χ ψ h) :=
    fun _ => (Set.toFinite _).measurableSet
  have sampler : IsSampler (versionKernel first second) 6 ν (versionSampler first second χ ψ) :=
    ⟨fin, fun h _ => rowAnswer_calibrated _⟩
  -- the versions do not change the chance
  have mean : pairMean ν (versionSampler first second χ ψ) (rescues versionBit) 5
      [(bit false, true)] [(bit true, true)] = badEdges first second χ / (q ^ 2 * n ^ 3 * e) := by
    have old := isSampler_colourSampler (first := first) (second := second) (χ := χ) (ψ := ψ)
    have same := pairMean_map (μ := ν) Prod.fst old.fibres fin fst_versionSampler (rescues sixthBit)
      5 (h := [(bit false, true)]) (h' := [(bit true, true)]) (by simp) (by simp)
    have reads := pairMean_add_of_readsFirst (μ := ν) old.fibres (m := 5) (h := [bit false])
      (h' := [bit true]) (readsFirst_rescues (fun _ x hw => sixthBit_append x hw)
        fun _ x hw => sixthBit_append x hw) 0
    have value := rescue_colourSampler right right'
    rw [Fintype.card_fin] at value
    exact same.trans (reads.trans value)
  obtain ⟨U, _, μ, S, noise, _, fibres, exact, preserve, read⟩ :=
    exists_law_extension hK sampler fun h h' _ _ eq => rowAnswer_congr eq
  refine ⟨U, inferInstance, μ, S, inferInstance, fibres, exact, ?_⟩
  rw [pairMean_versionBit fun h => fibres _, ← mean]
  exact pairMean_comp_noise preserve fin (fun h => fibres _) read _ 5 (by simp) (by simp)

/-- **The least value.** Let there be an edge and at least two colours. Among the samplers that read
only the next-token law, and also among all samplers, the least probability with which the change
saves the run is the least number of edges with two ends of the same colour, over all colourings
with `q` colours, divided by `q ^ 2 n ^ 3 k`. Here `k` is the number of edges. -/
theorem isLeast_version_rescue [Nontrivial (Fin q)] [Nonempty (Fin e)] (k : ℕ) :
    IsLeast (lawValues (versionKernel (q := q) first second) (rescues versionBit) (k + 5)
        [(bit false, true)] [(bit true, true)])
      ((⨅ χ : Fin n → Fin q, badEdges first second χ : ℕ) / (q ^ 2 * n ^ 3 * e)) ∧
    IsLeast (pairValues (versionKernel (q := q) first second) (rescues versionBit) (k + 5)
        [(bit false, true)] [(bit true, true)])
      ((⨅ χ : Fin n → Fin q, badEdges first second χ : ℕ) / (q ^ 2 * n ^ 3 * e)) := by
  have _ : Nonempty (Fin n) := ⟨first (Classical.arbitrary _)⟩
  have sub := lawValues_subset_pairValues
    (isRowStochastic_versionKernel (q := q) (first := first) (second := second))
    (rescues versionBit) (k + 5) [(bit false, true)] [(bit true, true)]
  have attained : ((⨅ χ : Fin n → Fin q, badEdges first second χ : ℕ) / (q ^ 2 * n ^ 3 * e) : ℝ) ∈
      lawValues (versionKernel (q := q) first second) (rescues versionBit) (k + 5)
        [(bit false, true)] [(bit true, true)] := by
    obtain ⟨χ, hχ⟩ := exists_eq_ciInf_of_finite
      (f := fun χ : Fin n → Fin q => badEdges first second χ)
    rw [← hχ]
    exact mem_lawValues_of_colouring χ k
  have low (r : ℝ) (hr : r ∈ pairValues (versionKernel (q := q) first second) (rescues versionBit)
      (k + 5) [(bit false, true)] [(bit true, true)]) :
      ((⨅ χ : Fin n → Fin q, badEdges first second χ : ℕ) / (q ^ 2 * n ^ 3 * e) : ℝ) ≤ r := by
    obtain ⟨U, _, μ, f, _, hf, rfl⟩ := hr
    rw [pairMean_versionBit hf.fibres]
    exact le_version_rescue (hf.mono (by simp; omega)) fun χ => ciInf_le (OrderBot.bddBelow _) χ
  exact ⟨⟨attained, fun r hr => low r (sub hr)⟩, ⟨sub attained, low⟩⟩

/-- **Saving no run.** Let there be an edge and at least two colours. Some sampler that reads only
the next-token law makes the change save the run with probability zero, if and only if some
colouring gives the two ends of every edge different colours. -/
theorem zero_mem_lawValues_iff_colouring [Nontrivial (Fin q)] [Nonempty (Fin e)] (k : ℕ) :
    (0 : ℝ) ∈ lawValues (versionKernel (q := q) first second) (rescues versionBit) (k + 5)
        [(bit false, true)] [(bit true, true)] ↔
      ∃ χ : Fin n → Fin q, ∀ i, χ (first i) ≠ χ (second i) := by
  constructor
  · intro zero
    by_contra! none
    have low := (isLeast_version_rescue k).1.2 zero
    have one : 1 ≤ ⨅ χ : Fin n → Fin q, badEdges first second χ := by
      refine le_ciInf fun χ => ?_
      obtain ⟨i, hi⟩ := none χ
      exact Finset.card_pos.mpr ⟨i, by simpa using hi⟩
    have hn : 0 < n := (first (Classical.arbitrary _)).pos
    have hq : 0 < q := (Classical.arbitrary (Fin q)).pos
    have he : 0 < e := (Classical.arbitrary (Fin e)).pos
    exact absurd low (not_le.mpr (by positivity))
  · rintro ⟨χ, proper⟩
    have none : badEdges first second χ = 0 := by simpa [badEdges] using proper
    simpa [none] using mem_lawValues_of_colouring (first := first) (second := second) χ k

/-- **Saving all failed runs.** For every sampler the chances for the two outcomes add up to the
chance that the run fails. So some sampler that reads only the next-token law makes the change save
all failed runs for the outcome `oppositeVersionBit`, if and only if some such sampler makes it save
no run for the outcome `versionBit`. -/
theorem saves_all_mem_lawValues_iff [Nontrivial (Fin q)] [Nonempty (Fin e)] (k : ℕ) :
    1 - value (versionKernel (q := q) first second) oppositeVersionBit (k + 5)
        [(bit false, true)] ∈
      lawValues (versionKernel (q := q) first second) (rescues oppositeVersionBit) (k + 5)
        [(bit false, true)] [(bit true, true)] ↔
    (0 : ℝ) ∈ lawValues (versionKernel (q := q) first second) (rescues versionBit) (k + 5)
        [(bit false, true)] [(bit true, true)] := by
  have _ : Nonempty (Fin n) := ⟨first (Classical.arbitrary _)⟩
  have hK := isRowStochastic_versionKernel (q := q) (first := first) (second := second)
  refine exists_congr fun U => exists_congr fun _ => exists_congr fun μ => exists_congr fun S =>
    and_congr_right fun _ => and_congr_right fun fibres => and_congr_right fun exact => ?_
  have hf : IsSampler (versionKernel (q := q) first second) (k + 6) μ
      fun g => S (versionKernel first second g) := ⟨fun g => fibres _, fun g _ => exact _ (hK g)⟩
  have sum := pairMean_rescues_add_opposite hf (g := oppositeVersionBit) (g' := versionBit) (k + 5)
    (h := [(bit false, true)]) (h' := [(bit true, true)]) (by simp; omega)
    (fun w => by simp [oppositeVersionBit, versionBit, oppositeSixthBit])
    fun w => by simp [oppositeVersionBit, versionBit, oppositeSixthBit]
  constructor <;> intro h <;> linarith

/-- **Samplers that read only the next-token law: the range encodes colourings with three colours.**
The kernel is `versionKernel` for the ends of the listed edges, and the outcomes are `versionBit`
and `oppositeVersionBit`. -/
theorem lawRescueEncodesColourings : LawRescueEncodesColourings := by
  intro k n e pos
  have _ : Nonempty (Fin e) := ⟨⟨0, pos⟩⟩
  refine ⟨ColourToken n 3 (Fin e) × Bool, inferInstance, inferInstance,
    fun G => versionKernel (fun i => (G i).1) fun i => (G i).2, versionBit, oppositeVersionBit,
    (bit false, true), (bit true, true), ?_, by simp, fun h => sixthBit_eq_zero_or_one _,
    fun h => oppositeSixthBit_eq_zero_or_one _, fun G => ⟨?_, fun h c => ?_⟩, fun h => ?_,
    fun G => ⟨zero_mem_lawValues_iff_colouring k,
      (saves_all_mem_lawValues_iff k).trans (zero_mem_lawValues_iff_colouring k), ?_⟩⟩
  · rw [Fintype.card_prod, card_colourToken, Fintype.card_fin, Fintype.card_bool]
    ring
  · have _ : Nonempty (Fin n) := ⟨(G ⟨0, pos⟩).1⟩
    exact isRowStochastic_versionKernel
  · obtain ⟨j, hj, eq⟩ := exists_versionKernel_eq_div (q := 3) pos (fun i => (G i).1)
      (fun i => (G i).2) h c
    refine ⟨j, hj.trans (le_of_eq (by ring)), eq.trans ?_⟩
    push_cast
    ring_nf
  · obtain ⟨i, same⟩ := versionKernel_congr_edge (n := n) (q := 3) h
    exact ⟨i, fun G G' eq => same _ _ _ _ (congrArg Prod.fst eq) (congrArg Prod.snd eq)⟩
  · have least := isLeast_version_rescue (q := 3) (first := fun i => (G i).1)
      (second := fun i => (G i).2) k
    have nine : ((3 : ℕ) : ℝ) ^ 2 * n ^ 3 * e = 9 * n ^ 3 * e := by norm_num
    rw [nine] at least
    exact least

end WhichStep.Replay
