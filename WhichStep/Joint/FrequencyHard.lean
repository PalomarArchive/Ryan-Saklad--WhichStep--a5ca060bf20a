module

public import WhichStep.Joint.FourSteps
public import WhichStep.Joint.HardAgent
public import WhichStep.Joint.Rates
public import WhichStep.Joint.RowRange
public import WhichStep.Joint.Staircase
public import WhichStep.Replay.RescueThreeColours

/-! # The smallest probability of a pass can encode a graph

By `rowMean_four` the probability that step 1 passes is a mean over three independent draws, one for
each of the steps 2, 3 and 4.

Lower bound (`le_mean_reaches`). Fix the answers of step 2: a colour for every vertex and a pair of
colours for every edge. After each vertex and each edge the third token is a uniform triple, and the
chance of success grows with its number. So `staircase_le_mean` applies, and the claims of all
histories together are at least `2 k + b` triples.

Upper bound (`mean_reaches_le`). Step 2 takes the best colouring and permutes the three colours at
random. Step 3 gives the same uniform triple after every history. In step 4 one uniform number
decides about all successes.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Replay Structural
open scoped Finset
open HardToken

section Bounds

variable {n N : ℕ} {E : Type} [Fintype E] [DecidableEq E] {first second : E → Fin n}
  {rank : EndColour E ≃ Fin N}

/-! ### The lower bound -/

/-- The triple in a token. Tokens of other kinds give some fixed triple. -/
noncomputable def tripleOf [Nonempty E] : HardToken n E → EndColour E
  | triple t => t
  | _ => Classical.arbitrary _

/-- An answer that occurs has positive probability. -/
theorem answer_pos {Z V : Type} [Fintype Z] [DecidableEq V] {q : Z → ℝ} (law : IsProbVec q)
    {f : Z → V} {p : V → ℝ} (eq : pushMass f q = p) {z : Z} (hz : q z ≠ 0) : 0 < p (f z) := by
  rw [← eq]
  exact (lt_of_le_of_ne (law.nonneg z) hz.symm).trans_le (le_pushMass_apply law.nonneg f z)

open Classical in
/-- **The lower bound.** Let the steps 2, 3 and 4 answer with independent draws `z₁`, `z₂` and `z₃`,
and let every single answer have the law that the kernel gives. If every colouring has at least `b`
bad edges, then step 1 passes with at least the stated probability. -/
theorem le_mean_reaches [Nonempty E] {b : ℕ}
    (least : ∀ χ : Fin n → Fin 3, b ≤ badEdges first second χ)
    {Z₁ Z₂ Z₃ : Type} {_ : Fintype Z₁} {_ : Fintype Z₂} {_ : Fintype Z₃}
    {q₁ : Z₁ → ℝ} {q₂ : Z₂ → ℝ} {q₃ : Z₃ → ℝ}
    (h₁ : IsProbVec q₁) (h₂ : IsProbVec q₂) (h₃ : IsProbVec q₃)
    {f₁ : Z₁ → HardToken n E → HardToken n E}
    {f₂ : Z₂ → HardToken n E → HardToken n E → HardToken n E}
    {f₃ : Z₃ → HardToken n E → HardToken n E → HardToken n E → HardToken n E}
    (law₁ : ∀ a, pushMass (fun z => f₁ z a) q₁ = hardKernel first second rank [a])
    (law₂ : ∀ a b, pushMass (fun z => f₂ z a b) q₂ = hardKernel first second rank [a, b])
    (law₃ : ∀ a b d, pushMass (fun z => f₃ z a b d) q₃ = hardKernel first second rank [a, b, d]) :
    (N - 1) / (2 * N) + (2 * Fintype.card E + b : ℕ) / (N : ℝ) ^ 2 ≤
      ∑ z₁, q₁ z₁ * ∑ z₂, q₂ z₂ * ∑ z₃, q₃ z₃ *
        if Reaches zero success (f₁ z₁) (f₂ z₂) (f₃ z₃) then 1 else 0 := by
  refine le_trans ?_ (Finset.sum_le_sum (f := fun z₁ => q₁ z₁ *
    ((N - 1) / (2 * N) + (2 * Fintype.card E + b : ℕ) / (N : ℝ) ^ 2)) fun z₁ _ => ?_)
  · rw [← Finset.sum_mul, h₁.sum_eq_one, one_mul]
  by_cases hz₁ : q₁ z₁ = 0
  · simp [hz₁]
  refine mul_le_mul_of_nonneg_left ?_ (h₁.nonneg z₁)
  -- the answers of step 2
  have vertices (v : Fin n) : ∃ x, colour x = f₁ z₁ (vertex v) := by
    obtain ⟨x, -, eq⟩ := (pushMass_apply_pos_iff isProbVec_uniformVec.nonneg _ _).mp
      (answer_pos h₁ (law₁ (vertex v)) hz₁)
    exact ⟨x, eq⟩
  have edges (e : E) : ∃ y, colours y = f₁ z₁ (edge e) := by
    obtain ⟨y, -, eq⟩ := (pushMass_apply_pos_iff (fun _ => by simp) _ _).mp
      (answer_pos h₁ (law₁ (edge e)) hz₁)
    exact ⟨y, eq⟩
  choose χ hχ using vertices
  choose y hy using edges
  have answers (i : Fin n ⊕ E) : answerToken χ y i = f₁ z₁ (startToken i) := by
    cases i with
    | inl v => exact hχ v
    | inr e => exact hy e
  have third (i : Fin n ⊕ E) : hardKernel first second rank [startToken i, answerToken χ y i] =
      pushMass triple (uniformVec (EndColour E)) := by
    cases i <;> rfl
  -- after each vertex and each edge the third token is a uniform triple
  let draw (i : Fin n ⊕ E) (z₂ : Z₂) : EndColour E :=
    tripleOf (f₂ z₂ (startToken i) (answerToken χ y i))
  have uniform (i : Fin n ⊕ E) : pushMass (draw i) q₂ = uniformVec (EndColour E) := by
    have comp := pushMass_comp (fun z => f₂ z (startToken i) (answerToken χ y i)) tripleOf q₂
    rw [law₂, third, pushMass_comp] at comp
    exact comp.symm.trans (pushMass_id _)
  have _ : Nonempty (Fin n ⊕ E) := ⟨.inr (Classical.arbitrary E)⟩
  refine le_trans ?_ (staircase_le_mean rank h₂.nonneg uniform (claims first second χ y)
    (v := fun z₂ => ∑ z₃, q₃ z₃ * if Reaches zero success (f₁ z₁) (f₂ z₂) (f₃ z₃) then 1 else 0)
    fun i z₂ hz₂ => ?_)
  · have := (Nat.add_le_add_left (least χ) (2 * Fintype.card E)).trans (le_card_claims χ y)
    gcongr
  obtain ⟨t, -, ht⟩ := (pushMass_apply_pos_iff isProbVec_uniformVec.nonneg _ _).mp
    (answer_pos h₂ ((law₂ _ _).trans (third i)) hz₂)
  have name : draw i z₂ = t := by simp only [draw, ← ht, tripleOf]
  rw [name]
  calc ((rank t : ℕ) + if t ∈ claims first second χ y i then 1 else 0 : ℝ) / N
      = pushMass (fun z => f₃ z (startToken i) (answerToken χ y i) (triple t)) q₃ success := by
        rw [law₃, hardKernel_success]
        rfl
    _ ≤ ∑ z₃, q₃ z₃ * if Reaches zero success (f₁ z₁) (f₂ z₂) (f₃ z₃) then 1 else 0 := by
        refine Finset.sum_le_sum fun z₃ _ => ?_
        by_cases win : f₃ z₃ (startToken i) (answerToken χ y i) (triple t) = success
        · rw [ite_eq_left win, ite_eq_left ⟨_, _, _, .inr (answers i), .inr ht, win⟩, mul_one]
        · rw [ite_eq_right win]
          exact mul_nonneg (h₃.nonneg z₃) (by split_ifs <;> norm_num)

/-! ### The best sampler -/

/-- The noise of one step: a triple and a permutation of the three colours, both uniform. -/
abbrev HardNoise (E : Type) : Type := EndColour E × Equiv.Perm (Fin 3)

/-- The answers of the best sampler, for the noise `ω` of the step.

* Step 2 permutes the colouring `χ` and the pairs `y` with the permutation in `ω`.
* Step 3 gives the triple in `ω` after all histories.
* Step 4 succeeds if the number of the triple in `ω` is below `r + φ`. -/
def hardTable (first second : E → Fin n) (rank : EndColour E ≃ Fin N) (χ : Fin n → Fin 3)
    (y : E → Fin 2 ↪ Fin 3) : List (HardToken n E) → HardNoise E → HardToken n E
  | [vertex v], ω => colour (ω.2 (χ v))
  | [edge e], ω => colours (ω.2 • y e)
  | [vertex _, colour _], ω => triple ω.1
  | [edge _, colours _], ω => triple ω.1
  | [a, b, triple t], ω =>
    if (rank ω.1 : ℕ) < rank t + (if t ∈ claimed first second a b then 1 else 0) then success
    else zero
  | _, _ => zero

variable (χ : Fin n → Fin 3) (y : E → Fin 2 ↪ Fin 3)

/-- Every single answer of the best sampler has the law that the kernel gives. -/
theorem pushMass_hardTable [Nonempty E] (h : List (HardToken n E)) :
    pushMass (hardTable first second rank χ y h) (uniformVec (HardNoise E)) =
      hardKernel first second rank h := by
  have _ := isPretransitive_embeddings (Fin 2) (Fin 3)
  have pos : 0 < N := (rank (Classical.arbitrary _)).pos
  have constant : pushMass (fun _ : HardNoise E => (zero : HardToken n E))
      (uniformVec (HardNoise E)) = Pi.single zero 1 := by
    funext a
    have total := (isProbVec_uniformVec (α := HardNoise E)).sum_eq_one
    by_cases ha : zero = a
    · subst ha
      simpa only [pushMass, ite_true, Pi.single_eq_same] using total
    · simp only [pushMass, ha, ite_false, Finset.sum_const_zero, Pi.single_eq_of_ne (Ne.symm ha)]
  unfold hardKernel
  split
  · exact pushMass_part (π := fun ω : HardNoise E => ω.2 (χ _))
      (pushMass_part pushMass_snd_uniformVec (pushMass_perm _)) rfl
  · exact pushMass_part (π := fun ω : HardNoise E => ω.2 • y _)
      (pushMass_part pushMass_snd_uniformVec (pushMass_smul_uniformVec _)) rfl
  · exact pushMass_part (π := fun ω : HardNoise E => ω.1) pushMass_fst_uniformVec rfl
  · exact pushMass_part (π := fun ω : HardNoise E => ω.1) pushMass_fst_uniformVec rfl
  · next a b t =>
    have below := pushMass_part (A := HardNoise E) pushMass_fst_uniformVec
      (pushMass_rank_lt rank pos (rank_add_mark_le rank (claimed first second a b) t))
    rw [mark_cast] at below
    rw [← below, pushMass_comp]
    refine congrArg (pushMass · _) (funext fun ω => ?_)
    simp [hardTable]
  · refine Eq.trans (congrArg (pushMass · _) (funext fun ω => ?_)) constant
    unfold hardTable
    split <;> simp_all

/-- The best sampler repeats the recorded tokens. -/
theorem hardTable_replicate (m : ℕ) (ω : HardNoise E) :
    hardTable first second rank χ y (List.replicate m zero) ω = zero := by
  match m with
  | 0 | 1 | 2 | 3 => rfl
  | m + 4 =>
    unfold hardTable
    split <;> simp_all [List.replicate_succ]

variable {χ y}

/-- Step 3 gives a triple only after a vertex and a colour, or an edge and a pair. -/
theorem of_hardTable_two {a b : HardToken n E} {ω : HardNoise E} {t : EndColour E}
    (h : hardTable first second rank χ y [a, b] ω = triple t) :
    t = ω.1 ∧ ((∃ v x, a = vertex v ∧ b = colour x) ∨ ∃ e p, a = edge e ∧ b = colours p) := by
  rcases a with _ | v | e | _ | _ | _ | _ <;> rcases b with _ | _ | _ | x | p | _ | _ <;> first
    | exact absurd (show (zero : HardToken n E) = triple t from h) (by simp)
    | exact ⟨(triple.inj (show triple ω.1 = triple t from h)).symm, .inl ⟨v, x, rfl, rfl⟩⟩
    | exact ⟨(triple.inj (show triple ω.1 = triple t from h)).symm, .inr ⟨e, p, rfl, rfl⟩⟩

/-- Step 4 succeeds only after a triple, and if its own triple has a number below `r + φ`. -/
theorem of_hardTable_three {a b d : HardToken n E} {ω : HardNoise E}
    (h : hardTable first second rank χ y [a, b, d] ω = success) :
    ∃ t, d = triple t ∧
      (rank ω.1 : ℕ) < rank t + if t ∈ claimed first second a b then 1 else 0 := by
  cases d with
  | triple t =>
    refine ⟨t, rfl, ?_⟩
    rw [hardTable] at h
    by_contra no
    rw [ite_eq_right no] at h
    cases h
  | _ => simp [hardTable] at h

/-- What a success of the best sampler needs. The number of the triple of step 4 is below the number
of the triple of step 3, or it equals this number and some history claims the triple. -/
theorem rank_lt_of_reaches {ω₁ ω₂ ω₃ : HardNoise E}
    (h : Reaches zero success (fun a => hardTable first second rank χ y [a] ω₁)
      (fun a b => hardTable first second rank χ y [a, b] ω₂)
      fun a b d => hardTable first second rank χ y [a, b, d] ω₃) :
    (rank ω₃.1 : ℕ) < rank ω₂.1 + if ω₂.1 ∈ Finset.univ.biUnion
      (claims first second (fun v => ω₁.2 (χ v)) fun e => ω₁.2 • y e) then 1 else 0 := by
  obtain ⟨a, b, d, hb, hd, win⟩ := h
  obtain ⟨t, rfl, lt⟩ := of_hardTable_three win
  obtain ⟨rfl, kind⟩ := of_hardTable_two (hd.resolve_left (by simp)).symm
  have claim : claimed first second a b ⊆ Finset.univ.biUnion
      (claims first second (fun v => ω₁.2 (χ v)) fun e => ω₁.2 • y e) := by
    rcases kind with ⟨v, x, rfl, rfl⟩ | ⟨e, p, rfl, rfl⟩
    · obtain rfl : x = ω₁.2 (χ v) := colour.inj (hb.resolve_left (by simp))
      exact Finset.subset_biUnion_of_mem (claims first second (fun v => ω₁.2 (χ v))
        fun e => ω₁.2 • y e) (Finset.mem_univ (.inl v))
    · obtain rfl : p = ω₁.2 • y e := colours.inj (hb.resolve_left (by simp))
      exact Finset.subset_biUnion_of_mem (claims first second (fun v => ω₁.2 (χ v))
        fun e => ω₁.2 • y e) (Finset.mem_univ (.inr e))
  refine lt.trans_le (Nat.add_le_add_left ?_ _)
  by_cases mem : ω₂.1 ∈ claimed first second a b
  · rw [ite_eq_left mem, ite_eq_left (claim mem)]
  · rw [ite_eq_right mem]
    exact Nat.zero_le _

open Classical in
/-- **The upper bound.** The best sampler lets step 1 pass with at most the stated probability. -/
theorem mean_reaches_le [Nonempty E] {m : ℕ}
    (size : #(Finset.univ.biUnion (claims first second χ y)) = m) :
    (∑ ω₁, uniformVec (HardNoise E) ω₁ * ∑ ω₂, uniformVec (HardNoise E) ω₂ *
      ∑ ω₃, uniformVec (HardNoise E) ω₃ *
        if Reaches zero success (fun a => hardTable first second rank χ y [a] ω₁)
          (fun a b => hardTable first second rank χ y [a, b] ω₂)
          (fun a b d => hardTable first second rank χ y [a, b, d] ω₃) then 1 else 0) ≤
      (N - 1) / (2 * N) + m / (N : ℝ) ^ 2 := by
  have pos : 0 < N := (rank (Classical.arbitrary _)).pos
  have law : IsProbVec (uniformVec (HardNoise E)) := isProbVec_uniformVec
  -- fix the noise of step 2
  have each (ω₁ : HardNoise E) : (∑ ω₂, uniformVec (HardNoise E) ω₂ *
      ∑ ω₃, uniformVec (HardNoise E) ω₃ *
        if Reaches zero success (fun a => hardTable first second rank χ y [a] ω₁)
          (fun a b => hardTable first second rank χ y [a, b] ω₂)
          (fun a b d => hardTable first second rank χ y [a, b, d] ω₃) then 1 else 0) ≤
      (N - 1) / (2 * N) + m / (N : ℝ) ^ 2 := by
    let S := Finset.univ.biUnion (claims first second (fun v => ω₁.2 (χ v)) fun e => ω₁.2 • y e)
    have chance (ω₂ : HardNoise E) : (∑ ω₃, uniformVec (HardNoise E) ω₃ *
        if Reaches zero success (fun a => hardTable first second rank χ y [a] ω₁)
          (fun a b => hardTable first second rank χ y [a, b] ω₂)
          (fun a b d => hardTable first second rank χ y [a, b, d] ω₃) then 1 else 0) ≤
        ((rank ω₂.1 : ℕ) + if ω₂.1 ∈ S then 1 else 0 : ℝ) / N := by
      have below := congrFun (pushMass_part (A := HardNoise E) pushMass_fst_uniformVec
        (pushMass_rank_lt rank pos (rank_add_mark_le rank S ω₂.1))) true
      rw [mark_cast, bernoulliVec_apply_true] at below
      rw [← below, pushMass]
      refine Finset.sum_le_sum fun ω₃ _ => ?_
      by_cases h : Reaches zero success (fun a => hardTable first second rank χ y [a] ω₁)
          (fun a b => hardTable first second rank χ y [a, b] ω₂)
          fun a b d => hardTable first second rank χ y [a, b, d] ω₃
      · rw [ite_eq_left h, ite_eq_left (decide_eq_true (rank_lt_of_reaches h)), mul_one]
      · rw [ite_eq_right h, mul_zero]
        exact ite_nonneg (law.nonneg _) le_rfl
    calc _ ≤ ∑ ω₂, uniformVec (HardNoise E) ω₂ *
          (((rank ω₂.1 : ℕ) + if ω₂.1 ∈ S then 1 else 0 : ℝ) / N) :=
        Finset.sum_le_sum fun ω₂ _ => mul_le_mul_of_nonneg_left (chance ω₂) (law.nonneg _)
      _ = ∑ t, uniformVec (EndColour E) t *
          (((rank t : ℕ) + if t ∈ S then 1 else 0 : ℝ) / N) := by
        rw [← pushMass_fst_uniformVec (α := EndColour E) (β := Equiv.Perm (Fin 3)),
          pushMass_integral]
      _ = _ := by rw [mean_staircase, card_claims_perm, size]
  calc _ ≤ ∑ ω₁, uniformVec (HardNoise E) ω₁ * ((N - 1) / (2 * N) + m / (N : ℝ) ^ 2) :=
        Finset.sum_le_sum fun ω₁ _ => mul_le_mul_of_nonneg_left (each ω₁) (law.nonneg _)
    _ = _ := by rw [← Finset.sum_mul, law.sum_eq_one, one_mul]

/-- The recorded tokens are certain. -/
theorem hardKernel_recorded {T : ℕ} (i : Fin T) :
    hardKernel first second rank (before [] (fun _ : Fin T => zero) i) zero = 1 := by
  rw [before_const, hardKernel_replicate, Pi.single_eq_same]

end Bounds

/-! ### The theorems -/

/-- A run of at least four tokens succeeds exactly if its fourth token is `success`. -/
theorem hardGrade_ofFn {n j : ℕ} {E : Type} [DecidableEq E] (x : Fin (j + 4) → HardToken n E) :
    hardGrade (List.ofFn x) = true ↔ x ⟨3, by omega⟩ = success := by
  have fourth : (List.ofFn x)[3]? = some (x ⟨3, by omega⟩) := by
    rw [List.getElem?_ofFn, dite_eq_left (by omega)]
  rw [hardGrade, fourth, decide_eq_true_eq, Option.some_inj]

/-- A pair of different colours that starts with `a`, and ends with `b` if `b` is a different
colour. -/
theorem exists_pair (a b : Fin 3) : ∃ p : Fin 2 ↪ Fin 3, p 0 = a ∧ (p 1 = b ↔ a ≠ b) := by
  obtain ⟨c, ne, hc⟩ : ∃ c, a ≠ c ∧ (c = b ↔ a ≠ b) := by
    revert a b
    decide
  refine ⟨⟨![a, c], fun i j eq => ?_⟩, rfl, hc⟩
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd eq ne | exact absurd eq.symm ne

/-- **The smallest probability of a pass encodes a graph.** -/
theorem frequency_hard : FrequencyHard := by
  intro n E _ _ _ first second rank j k K s
  have hK : IsRowStochastic K := isRowStochastic_hardKernel
  have certain (i : Fin (j + 4)) : K (before [] s i) (s i) = 1 := hardKernel_recorded i
  have hs : Observed K s := fun i => by rw [certain]; exact one_pos
  have differ : (zero : HardToken n E) ≠ success := by simp
  have fail : hardGrade (List.ofFn s) = false := by
    rw [← Bool.not_eq_true, hardGrade_ofFn]
    exact differ
  obtain ⟨χ, best⟩ := Finite.exists_min (badEdges (q := 3) first second)
  refine ⟨card_hardToken, hK, hardKernel_fraction rank, fun _ => hardKernel_zero, certain, fail,
    badEdges first second χ, ⟨⟨χ, rfl⟩, Set.forall_mem_range.mpr best⟩, ?_⟩
  have ne : (k : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have value : (1 / 2 - 1 / (36 * k) + badEdges first second χ / (36 * k ^ 2) : ℝ) =
      ((6 * k : ℕ) - 1) / (2 * (6 * k : ℕ)) +
        (2 * k + badEdges first second χ : ℕ) / ((6 * k : ℕ) : ℝ) ^ 2 := by
    push_cast
    field_simp
    ring
  rw [attainable_eq_image hK hs, value]
  constructor
  · choose y right right' using fun e => exists_pair (χ (first e)) (χ (second e))
    have law : IsProbVec (uniformVec (HardNoise E)) := isProbVec_uniformVec
    obtain ⟨q, hq, mean⟩ := exists_rows_of_table (j := j) (K := K) differ hardGrade_ofFn certain
      law (f := hardTable first second rank χ y)
      (fun h => (pushMass_decEq _ _ _ _).trans (pushMass_hardTable χ y h)) (hardTable_replicate χ y)
    exact ⟨q, hq, mean.trans (le_antisymm (mean_reaches_le (card_claims_eq right right'))
      (le_mean_reaches best law law law (fun a => pushMass_hardTable χ y [a])
        (fun a b => pushMass_hardTable χ y [a, b]) fun a b d => pushMass_hardTable χ y [a, b, d]))⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨law₁, law₂, law₃⟩ := answers_of_rows hK certain hq
    exact (le_mean_reaches best (hq ⟨1, by omega⟩).law (hq ⟨2, by omega⟩).law
      (hq ⟨3, by omega⟩).law (fun a => (pushMass_decEq _ _ _ _).trans (law₁ a))
      (fun a b => (pushMass_decEq _ _ _ _).trans (law₂ a b))
      fun a b d => (pushMass_decEq _ _ _ _).trans (law₃ a b d)).trans_eq
      (rowMean_four differ hardGrade_ofFn hs hq).symm

/-- The least number of bad edges is zero exactly if some colouring is proper. -/
theorem least_badEdges_eq_zero {n b : ℕ} {E : Type} [Fintype E] {first second : E → Fin n}
    (least : IsLeast (Set.range (badEdges (q := 3) first second)) b) :
    b = 0 ↔ ∃ χ : Fin n → Fin 3, ∀ e, χ (first e) ≠ χ (second e) := by
  have proper (χ : Fin n → Fin 3) :
      badEdges first second χ = 0 ↔ ∀ e, χ (first e) ≠ χ (second e) := by
    simp [badEdges, Finset.filter_eq_empty_iff]
  constructor
  · rintro rfl
    obtain ⟨χ, zero⟩ := least.1
    exact ⟨χ, (proper χ).mp zero⟩
  · rintro ⟨χ, hχ⟩
    exact Nat.le_zero.mp ((least.2 ⟨χ, rfl⟩).trans ((proper χ).mpr hχ).le)

/-- Some value is at most `1 / 2 - 1 / (36 k)` exactly if `b` is zero. -/
theorem exists_le_threshold_iff {A : Set ℝ} {k b : ℕ} (pos : 0 < k)
    (least : IsLeast A (1 / 2 - 1 / (36 * k) + b / (36 * k ^ 2))) :
    (∃ p ∈ A, p ≤ 1 / 2 - 1 / (36 * k)) ↔ b = 0 := by
  have cast : (0 : ℝ) < k := by exact_mod_cast pos
  constructor
  · rintro ⟨p, hp, le⟩
    have small : (b : ℝ) / (36 * k ^ 2) ≤ 0 := by linarith [least.2 hp]
    by_contra ne
    have : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero ne
    exact absurd small (not_le.mpr (by positivity))
  · rintro rfl
    exact ⟨_, least.1, by simp⟩

/-- **One number separates the graphs with a proper colouring.** -/
theorem frequency_colouring : FrequencyColouring := by
  intro n G _ nonempty first second ends rank j k chances
  have _ : Nonempty G.edgeSet := nonempty.to_subtype
  have size : k = Fintype.card G.edgeSet := G.edgeFinset_card
  obtain ⟨-, -, -, -, -, -, b, hb, value⟩ := frequency_hard first second rank j
  have least : IsLeast chances (1 / 2 - 1 / (36 * k) + b / (36 * k ^ 2)) := by
    rw [size]
    exact value
  have pos : 0 < k := size ▸ Fintype.card_pos
  have proper : b = 0 ↔ G.Colorable 3 :=
    (least_badEdges_eq_zero hb).trans (colorable_iff_ends ends).symm
  refine ⟨(exists_le_threshold_iff pos least).trans proper, fun not p hp => ?_⟩
  have one : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt proper.mp not)
  refine le_trans ?_ (least.2 hp)
  gcongr

/-- The smallest probability that a step is blamed, over all samplers and all refinements, is the
smallest probability that it passes. -/
theorem isLeast_stepChances_iff {V : Type} [Inhabited V] [Nontrivial V] {T : ℕ}
    (K : TokenKernel V) (s : Fin T → V) (g : List V → Bool) (i : Fin T) (v : Version)
    (member : Bool) (lo : ℝ) :
    IsLeast (stepChances K s g i v member) lo ↔ IsLeast (attainable K s (Pass g {i})) lo := by
  have sub : attainable K s (Pass g {i}) ⊆ stepChances K s g i v member := by
    rintro p ⟨Ω, _, μ, f, prob, hf, mass⟩
    obtain ⟨ν, W, N, ref, eq⟩ :=
      (step_rates g s i μ hf v member p).mpr ⟨_, fun _ pass => pass, mass⟩
    exact ⟨Ω, _, μ, f, ν, W, N, prob, hf, ref, eq⟩
  have below {c : ℝ} (hc : c ∈ stepChances K s g i v member) :
      ∃ p ∈ attainable K s (Pass g {i}), p ≤ c := by
    obtain ⟨Ω, _, μ, f, ν, W, N, _, hf, ref, eq⟩ := hc
    obtain ⟨R, incl, rfl⟩ := (step_rates g s i μ hf v member c).mp ⟨ν, W, N, ref, eq⟩
    exact ⟨_, ⟨Ω, _, μ, f, ‹_›, hf, rfl⟩, ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono fun w pass => incl _ pass)⟩
  constructor
  · intro least
    obtain ⟨p, hp, le⟩ := below least.1
    obtain rfl : p = lo := le_antisymm le (least.2 (sub hp))
    exact ⟨hp, fun _ h => least.2 (sub h)⟩
  · intro least
    refine ⟨sub least.1, fun c hc => ?_⟩
    obtain ⟨p, hp, le⟩ := below hc
    exact (least.2 hp).trans le

/-- **The smallest probability of blame encodes a graph.** -/
theorem blame_hard : BlameHard := by
  refine ⟨fun K s g i v member lo => isLeast_stepChances_iff K s g i v member lo, ?_⟩
  intro n E _ _ _ first second rank j v member k chances
  have _ : Nontrivial (HardToken n E) := ⟨zero, success, by simp⟩
  obtain ⟨-, -, -, -, -, -, b, hb, least⟩ := frequency_hard first second rank j
  have blame := (isLeast_stepChances_iff _ _ _ _ v member _).mpr least
  exact ⟨⟨b, hb, blame⟩,
    (exists_le_threshold_iff Fintype.card_pos blame).trans (least_badEdges_eq_zero hb)⟩

end WhichStep.Joint
