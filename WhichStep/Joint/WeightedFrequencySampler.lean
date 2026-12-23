module

public import WhichStep.Joint.FourSteps
public import WhichStep.Joint.HardAgent
public import WhichStep.Joint.WeightedFrequencyLevels
public import WhichStep.Replay.LastTwoSteps

/-! # An optimal sampler for the geometric graph agent -/

@[expose] public section

namespace WhichStep.Joint

open Basic.Probability
open Replay HardToken
open scoped Finset

variable {n N : ℕ} {E : Type} [Fintype E] [DecidableEq E] {first second : E → Fin n}
  {rank : EndColour E ≃ Fin N}

/-- A triple, a permutation of the three colours, and a uniform ticket. -/
abbrev WeightedNoise (E : Type) (N : ℕ) := EndColour E × Equiv.Perm (Fin 3) × Fin (2 ^ N)

/-- The noise law of the sampler, with independent components. -/
noncomputable def weightedLaw (rank : EndColour E ≃ Fin N) : WeightedNoise E N → ℝ :=
  fun w => weightedVec rank w.1 * uniformVec (Equiv.Perm (Fin 3) × Fin (2 ^ N)) w.2

private theorem weighted_part {A B C : Type} [Fintype A] [Fintype B] [DecidableEq B]
    [DecidableEq C] {π : A → B} {F : B → C} {p : C → ℝ} {r : A → ℝ} {q : B → ℝ}
    (part : pushMass π r = q) (law : pushMass F q = p) :
    pushMass (fun a => F (π a)) r = p := by
  rw [← law, ← part, pushMass_comp]
  rfl

section

variable [Nonempty E] (rank : EndColour E ≃ Fin N)

omit [DecidableEq E] in
theorem isProbVec_weightedLaw : IsProbVec (weightedLaw rank) :=
  (isCoupling_mul (isProbVec_weightedVec rank)
    (isProbVec_uniformVec (α := Equiv.Perm (Fin 3) × Fin (2 ^ N)))).isProbVec_uncurry
    (isProbVec_weightedVec rank).sum_eq_one

theorem weighted_fst : pushMass Prod.fst (weightedLaw rank) = weightedVec rank :=
  (isCoupling_mul (isProbVec_weightedVec rank)
    (isProbVec_uniformVec (α := Equiv.Perm (Fin 3) × Fin (2 ^ N)))).pushMass_fst

omit [DecidableEq E] in
theorem weighted_snd :
    pushMass Prod.snd (weightedLaw rank) = uniformVec (Equiv.Perm (Fin 3) × Fin (2 ^ N)) :=
  (isCoupling_mul (isProbVec_weightedVec rank)
    (isProbVec_uniformVec (α := Equiv.Perm (Fin 3) × Fin (2 ^ N)))).pushMass_snd

omit [DecidableEq E] in
theorem weighted_perm :
    pushMass (fun w : WeightedNoise E N => w.2.1) (weightedLaw rank) =
      uniformVec (Equiv.Perm (Fin 3)) :=
  weighted_part (weighted_snd rank) pushMass_fst_uniformVec

omit [DecidableEq E] in
theorem weighted_tick :
    pushMass (fun w : WeightedNoise E N => w.2.2) (weightedLaw rank) =
      uniformVec (Fin (2 ^ N)) :=
  weighted_part (weighted_snd rank) pushMass_snd_uniformVec

theorem weighted_below (S : Finset (EndColour E)) (t : EndColour E) :
    pushMass (fun w : WeightedNoise E N => decide ((w.2.2 : ℕ) < weightedLevel rank S t))
      (weightedLaw rank) = bernoulliVec ((weightedLevel rank S t : ℝ) / 2 ^ N) := by
  have eq := weighted_part (weighted_tick rank)
    (pushMass_rank_lt (Equiv.refl (Fin (2 ^ N))) (by positivity) (weightedLevel_le rank S t))
  rw [Nat.cast_pow, Nat.cast_ofNat] at eq
  exact eq

end

/-- One shared permutation gives all the answers at step two. All eligible histories use the same
triple at step three, then the same ticket at step four. -/
def weightedTable (first second : E → Fin n) (rank : EndColour E ≃ Fin N) (χ : Fin n → Fin 3)
    (y : E → Fin 2 ↪ Fin 3) : List (HardToken n E) → WeightedNoise E N → HardToken n E
  | [vertex v], ω => colour (ω.2.1 (χ v))
  | [edge e], ω => colours (ω.2.1 • y e)
  | [vertex _, colour _], ω => triple ω.1
  | [edge _, colours _], ω => triple ω.1
  | [a, b, triple t], ω =>
    if (ω.2.2 : ℕ) < weightedLevel rank (claimed first second a b) t then success
    else zero
  | _, _ => zero

variable (χ : Fin n → Fin 3) (y : E → Fin 2 ↪ Fin 3)

/-- The sampler realizes the kernel for every colouring and every choice of pairs. -/
theorem pushMass_weightedTable [Nonempty E] (h : List (HardToken n E)) :
    pushMass (weightedTable first second rank χ y h) (weightedLaw rank) =
      weightedKernel first second rank h := by
  have _ := isPretransitive_embeddings (Fin 2) (Fin 3)
  have constant : pushMass (fun _ : WeightedNoise E N => (zero : HardToken n E))
      (weightedLaw rank) = Pi.single zero 1 := by
    funext a
    have total := (isProbVec_weightedLaw rank).sum_eq_one
    by_cases ha : zero = a
    · subst ha
      simpa only [pushMass, ite_true, Pi.single_eq_same] using total
    · simp only [pushMass, ha, ite_false, Finset.sum_const_zero, Pi.single_eq_of_ne (Ne.symm ha)]
  unfold weightedKernel
  split
  · exact weighted_part (π := fun ω : WeightedNoise E N => ω.2.1 (χ _))
      (weighted_part (weighted_perm rank) (pushMass_perm _)) rfl
  · exact weighted_part (π := fun ω : WeightedNoise E N => ω.2.1 • y _)
      (weighted_part (weighted_perm rank) (pushMass_smul_uniformVec _)) rfl
  · exact weighted_part (π := fun ω : WeightedNoise E N => ω.1) (weighted_fst rank) rfl
  · exact weighted_part (π := fun ω : WeightedNoise E N => ω.1) (weighted_fst rank) rfl
  · next a b t =>
    have below := weighted_below rank (claimed first second a b) t
    rw [← below, pushMass_comp]
    refine congrArg (pushMass · _) (funext fun ω => ?_)
    simp [weightedTable]
  · refine Eq.trans (congrArg (pushMass · _) (funext fun ω => ?_)) constant
    unfold weightedTable
    split <;> simp_all

/-- The sampler repeats the recorded tokens. -/
theorem weightedTable_replicate (m : ℕ) (ω : WeightedNoise E N) :
    weightedTable first second rank χ y (List.replicate m zero) ω = zero := by
  match m with
  | 0 | 1 | 2 | 3 => rfl
  | m + 4 =>
    unfold weightedTable
    split <;> simp_all [List.replicate_succ]

variable {χ y}

/-- Step 3 gives a triple only after a vertex and a colour, or an edge and a pair. -/
theorem of_weightedTable_two {a b : HardToken n E} {ω : WeightedNoise E N} {t : EndColour E}
    (h : weightedTable first second rank χ y [a, b] ω = triple t) :
    t = ω.1 ∧ ((∃ v x, a = vertex v ∧ b = colour x) ∨ ∃ e p, a = edge e ∧ b = colours p) := by
  rcases a with _ | v | e | _ | _ | _ | _ <;> rcases b with _ | _ | _ | x | p | _ | _ <;> first
    | exact absurd (show (zero : HardToken n E) = triple t from h) (by simp)
    | exact ⟨(triple.inj (show triple ω.1 = triple t from h)).symm, .inl ⟨v, x, rfl, rfl⟩⟩
    | exact ⟨(triple.inj (show triple ω.1 = triple t from h)).symm, .inr ⟨e, p, rfl, rfl⟩⟩

/-- Step 4 succeeds only after a triple, and if the ticket falls below its threshold. -/
theorem of_weightedTable_three {a b d : HardToken n E} {ω : WeightedNoise E N}
    (h : weightedTable first second rank χ y [a, b, d] ω = success) :
    ∃ t, d = triple t ∧
      (ω.2.2 : ℕ) < weightedLevel rank (claimed first second a b) t := by
  cases d with
  | triple t =>
    refine ⟨t, rfl, ?_⟩
    rw [weightedTable] at h
    by_contra no
    rw [ite_eq_right no] at h
    cases h
  | _ => simp [weightedTable] at h

/-- Every success lies below the threshold for the union of claims. -/
theorem ticket_lt_of_reaches {ω₁ ω₂ ω₃ : WeightedNoise E N}
    (h : Reaches zero success (fun a => weightedTable first second rank χ y [a] ω₁)
      (fun a b => weightedTable first second rank χ y [a, b] ω₂)
      fun a b d => weightedTable first second rank χ y [a, b, d] ω₃) :
    (ω₃.2.2 : ℕ) < weightedLevel rank (Finset.univ.biUnion
      (claims first second (fun v => ω₁.2.1 (χ v)) fun e => ω₁.2.1 • y e)) ω₂.1 := by
  obtain ⟨a, b, d, hb, hd, win⟩ := h
  obtain ⟨t, rfl, lt⟩ := of_weightedTable_three win
  obtain ⟨rfl, kind⟩ := of_weightedTable_two (hd.resolve_left (by simp)).symm
  have claim : claimed first second a b ⊆ Finset.univ.biUnion
      (claims first second (fun v => ω₁.2.1 (χ v)) fun e => ω₁.2.1 • y e) := by
    rcases kind with ⟨v, x, rfl, rfl⟩ | ⟨e, p, rfl, rfl⟩
    · obtain rfl : x = ω₁.2.1 (χ v) := colour.inj (hb.resolve_left (by simp))
      exact Finset.subset_biUnion_of_mem (claims first second (fun v => ω₁.2.1 (χ v))
        fun e => ω₁.2.1 • y e) (Finset.mem_univ (.inl v))
    · obtain rfl : p = ω₁.2.1 • y e := colours.inj (hb.resolve_left (by simp))
      exact Finset.subset_biUnion_of_mem (claims first second (fun v => ω₁.2.1 (χ v))
        fun e => ω₁.2.1 • y e) (Finset.mem_univ (.inr e))
  unfold weightedLevel at lt ⊢
  refine lt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left ?_ _))
  by_cases mem : ω₂.1 ∈ claimed first second a b
  · rw [ite_eq_left mem, ite_eq_left (claim mem)]
  · rw [ite_eq_right mem]
    exact Nat.zero_le _

open Classical in
/-- **The upper bound.** The pass probability is bounded by the number of distinct claims. -/
theorem weighted_upper [Nonempty E] {m : ℕ}
    (size : #(Finset.univ.biUnion (claims first second χ y)) = m) :
    (∑ ω₁, weightedLaw rank ω₁ * ∑ ω₂, weightedLaw rank ω₂ *
      ∑ ω₃, weightedLaw rank ω₃ *
        if Reaches zero success (fun a => weightedTable first second rank χ y [a] ω₁)
          (fun a b => weightedTable first second rank χ y [a, b] ω₂)
          (fun a b d => weightedTable first second rank χ y [a, b, d] ω₃) then 1 else 0) ≤
      ((N : ℝ) + m) / (2 * (2 ^ N - 1)) := by
  have law : IsProbVec (weightedLaw rank) := isProbVec_weightedLaw rank
  -- fix the noise of step 2
  have each (ω₁ : WeightedNoise E N) : (∑ ω₂, weightedLaw rank ω₂ *
      ∑ ω₃, weightedLaw rank ω₃ *
        if Reaches zero success (fun a => weightedTable first second rank χ y [a] ω₁)
          (fun a b => weightedTable first second rank χ y [a, b] ω₂)
          (fun a b d => weightedTable first second rank χ y [a, b, d] ω₃) then 1 else 0) ≤
      ((N : ℝ) + m) / (2 * (2 ^ N - 1)) := by
    let S := Finset.univ.biUnion (claims first second (fun v => ω₁.2.1 (χ v)) fun e => ω₁.2.1 • y e)
    have chance (ω₂ : WeightedNoise E N) : (∑ ω₃, weightedLaw rank ω₃ *
        if Reaches zero success (fun a => weightedTable first second rank χ y [a] ω₁)
          (fun a b => weightedTable first second rank χ y [a, b] ω₂)
          (fun a b d => weightedTable first second rank χ y [a, b, d] ω₃) then 1 else 0) ≤
        (weightedLevel rank S ω₂.1 : ℝ) / 2 ^ N := by
      have below := congrFun (weighted_below rank S ω₂.1) true
      rw [bernoulliVec_apply_true] at below
      rw [← below, pushMass]
      refine Finset.sum_le_sum fun ω₃ _ => ?_
      by_cases h : Reaches zero success (fun a => weightedTable first second rank χ y [a] ω₁)
          (fun a b => weightedTable first second rank χ y [a, b] ω₂)
          fun a b d => weightedTable first second rank χ y [a, b, d] ω₃
      · rw [ite_eq_left h, ite_eq_left (decide_eq_true (ticket_lt_of_reaches h)), mul_one]
      · rw [ite_eq_right h, mul_zero]
        exact ite_nonneg (law.nonneg _) le_rfl
    calc _ ≤ ∑ ω₂, weightedLaw rank ω₂ *
          ((weightedLevel rank S ω₂.1 : ℝ) / 2 ^ N) :=
        Finset.sum_le_sum fun ω₂ _ => mul_le_mul_of_nonneg_left (chance ω₂) (law.nonneg _)
      _ = ∑ t, weightedVec rank t *
          ((weightedLevel rank S t : ℝ) / 2 ^ N) := by
        rw [← weighted_fst rank, pushMass_integral]
      _ = _ := by rw [weighted_mean, card_claims_perm, size]
  calc _ ≤ ∑ ω₁, weightedLaw rank ω₁ * (((N : ℝ) + m) / (2 * (2 ^ N - 1))) :=
        Finset.sum_le_sum fun ω₁ _ => mul_le_mul_of_nonneg_left (each ω₁) (law.nonneg _)
    _ = _ := by rw [← Finset.sum_mul, law.sum_eq_one, one_mul]

end WhichStep.Joint
