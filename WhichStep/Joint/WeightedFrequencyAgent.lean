module

public import WhichStep.Joint.FrequencyHard
public import WhichStep.Joint.WeightedFrequencyLevels

/-! # Bounds on every sampler of the geometric graph agent -/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability
open Replay HardToken
open scoped Finset

variable {n N : ℕ} {E : Type} [Fintype E] [DecidableEq E] {first second : E → Fin n}
  {rank : EndColour E ≃ Fin N}

theorem isRowStochastic_weightedKernel [Nonempty E] :
    IsRowStochastic (weightedKernel first second rank) := by
  have _ : Nonempty (Fin 2 ↪ Fin 3) :=
    Fintype.card_pos_iff.mp (card_ordered_pairs ▸ by norm_num)
  intro h
  unfold weightedKernel
  split
  · exact isProbVec_pushMass _ isProbVec_uniformVec
  · exact isProbVec_pushMass _ isProbVec_uniformVec
  · exact isProbVec_pushMass _ (isProbVec_weightedVec _)
  · exact isProbVec_pushMass _ (isProbVec_weightedVec _)
  · next a b t =>
    refine isProbVec_pushMass _ (isProbVec_bernoulliVec (by positivity) ?_)
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast weightedLevel_le rank (claimed first second a b) t
  · exact Basic.Decision.isProbVec_single _

theorem weightedKernel_success (a b : HardToken n E) (t : EndColour E) :
    weightedKernel first second rank [a, b, triple t] success =
      (weightedLevel rank (claimed first second a b) t : ℝ) / 2 ^ N := by
  simp [weightedKernel, pushMass, bernoulliVec]

theorem weightedKernel_recorded {T : ℕ} (i : Fin T) :
    weightedKernel first second rank (before [] (fun _ : Fin T => zero) i) zero = 1 := by
  rw [before_const]
  generalize (i : ℕ) = m
  match m with
  | 0 | 1 | 2 | 3 => simp [List.replicate_succ, weightedKernel]
  | m + 4 =>
    simp [List.replicate_succ, weightedKernel]

open Classical in
/-- **The lower bound.** Let the steps 2, 3 and 4 answer with independent draws `z₁`, `z₂` and `z₃`,
and let every single answer have the law that the kernel gives. If every colouring has at least `b`
bad edges, then step 1 passes with at least the stated probability. -/
theorem weighted_lower [Nonempty E] {b : ℕ}
    (least : ∀ χ : Fin n → Fin 3, b ≤ badEdges first second χ)
    {Z₁ Z₂ Z₃ : Type} {_ : Fintype Z₁} {_ : Fintype Z₂} {_ : Fintype Z₃}
    {q₁ : Z₁ → ℝ} {q₂ : Z₂ → ℝ} {q₃ : Z₃ → ℝ}
    (h₁ : IsProbVec q₁) (h₂ : IsProbVec q₂) (h₃ : IsProbVec q₃)
    {f₁ : Z₁ → HardToken n E → HardToken n E}
    {f₂ : Z₂ → HardToken n E → HardToken n E → HardToken n E}
    {f₃ : Z₃ → HardToken n E → HardToken n E → HardToken n E → HardToken n E}
    (law₁ : ∀ a, pushMass (fun z => f₁ z a) q₁ = weightedKernel first second rank [a])
    (law₂ : ∀ a b, pushMass (fun z => f₂ z a b) q₂ = weightedKernel first second rank [a, b])
    (law₃ : ∀ a b d, pushMass (fun z => f₃ z a b d) q₃ =
      weightedKernel first second rank [a, b, d]) :
    ((N : ℝ) + (2 * Fintype.card E + b : ℕ)) / (2 * (2 ^ N - 1)) ≤
      ∑ z₁, q₁ z₁ * ∑ z₂, q₂ z₂ * ∑ z₃, q₃ z₃ *
        if Reaches zero success (f₁ z₁) (f₂ z₂) (f₃ z₃) then 1 else 0 := by
  refine le_trans ?_ (Finset.sum_le_sum (f := fun z₁ => q₁ z₁ *
    (((N : ℝ) + (2 * Fintype.card E + b : ℕ)) / (2 * (2 ^ N - 1)))) fun z₁ _ => ?_)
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
  have third (i : Fin n ⊕ E) : weightedKernel first second rank [startToken i, answerToken χ y i] =
      pushMass triple (weightedVec rank) := by
    cases i <;> rfl
  -- after each vertex and each edge the third token is a triple of geometric weight
  let draw (i : Fin n ⊕ E) (z₂ : Z₂) : EndColour E :=
    tripleOf (f₂ z₂ (startToken i) (answerToken χ y i))
  have geometric (i : Fin n ⊕ E) : pushMass (draw i) q₂ = weightedVec rank := by
    have comp := pushMass_comp (fun z => f₂ z (startToken i) (answerToken χ y i)) tripleOf q₂
    rw [law₂, third, pushMass_comp] at comp
    exact comp.symm.trans (pushMass_id _)
  have _ : Nonempty (Fin n ⊕ E) := ⟨.inr (Classical.arbitrary E)⟩
  refine le_trans ?_ (weighted_le_mean rank h₂.nonneg geometric (claims first second χ y)
    (v := fun z₂ => ∑ z₃, q₃ z₃ * if Reaches zero success (f₁ z₁) (f₂ z₂) (f₃ z₃) then 1 else 0)
    fun i z₂ hz₂ => ?_)
  · have := (Nat.add_le_add_left (least χ) (2 * Fintype.card E)).trans (le_card_claims χ y)
    have den := weighted_den_pos (rank (Classical.arbitrary _)).pos
    gcongr
  obtain ⟨t, -, ht⟩ := (pushMass_apply_pos_iff (isProbVec_weightedVec rank).nonneg _ _).mp
    (answer_pos h₂ ((law₂ _ _).trans (third i)) hz₂)
  have name : draw i z₂ = t := by simp only [draw, ← ht, tripleOf]
  rw [name]
  calc (weightedLevel rank (claims first second χ y i) t : ℝ) / 2 ^ N
      = pushMass (fun z => f₃ z (startToken i) (answerToken χ y i) (triple t)) q₃ success := by
        rw [law₃, weightedKernel_success]
        rfl
    _ ≤ ∑ z₃, q₃ z₃ * if Reaches zero success (f₁ z₁) (f₂ z₂) (f₃ z₃) then 1 else 0 := by
        refine Finset.sum_le_sum fun z₃ _ => ?_
        by_cases win : f₃ z₃ (startToken i) (answerToken χ y i) (triple t) = success
        · rw [ite_eq_left win, ite_eq_left ⟨_, _, _, .inr (answers i), .inr ht, win⟩, mul_one]
        · rw [ite_eq_right win]
          exact mul_nonneg (h₃.nonneg z₃) (by split_ifs <;> norm_num)

end WhichStep.Joint
