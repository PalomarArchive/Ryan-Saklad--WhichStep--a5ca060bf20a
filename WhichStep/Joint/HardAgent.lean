module

public import WhichStep.Joint.FrequencyHardStatement

/-! # The agent built from a graph

Facts about the kernel `hardKernel`: the number of its tokens, its probabilities as fractions with
the denominator `6 k`, and the recorded run. Then the triples that all histories claim together,
for given answers of step 2 (`card_claims`). Every edge gives its two ends different colours. So two
ends of one colour cost at least one more triple (`le_card_claims`). If each edge takes the colours
of its ends when it can, they cost no more than this (`card_claims_eq`).
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Probability
open Replay
open scoped Finset
open HardToken

variable {n N : ℕ} {E : Type}

/-! ### Size and probabilities -/

/-- The seven kinds of tokens. -/
def HardToken.parts (n : ℕ) (E : Type) :
    HardToken n E ≃ (Bool ⊕ Fin n ⊕ E) ⊕ Fin 3 ⊕ (Fin 2 ↪ Fin 3) ⊕ EndColour E where
  toFun
    | zero => .inl (.inl false)
    | success => .inl (.inl true)
    | vertex v => .inl (.inr (.inl v))
    | edge e => .inl (.inr (.inr e))
    | colour x => .inr (.inl x)
    | colours y => .inr (.inr (.inl y))
    | triple t => .inr (.inr (.inr t))
  invFun
    | .inl (.inl false) => zero
    | .inl (.inl true) => success
    | .inl (.inr (.inl v)) => vertex v
    | .inl (.inr (.inr e)) => edge e
    | .inr (.inl x) => colour x
    | .inr (.inr (.inl y)) => colours y
    | .inr (.inr (.inr t)) => triple t
  left_inv a := by cases a <;> rfl
  right_inv a := by rcases a with ((_ | _) | _ | _) | _ | _ | _ <;> rfl

variable [Fintype E]

theorem card_endColour : Fintype.card (EndColour E) = 6 * Fintype.card E := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring

theorem card_ordered_pairs : Fintype.card (Fin 2 ↪ Fin 3) = 6 := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  rfl

theorem card_hardToken : Fintype.card (HardToken n E) = n + 7 * Fintype.card E + 11 := by
  rw [Fintype.card_congr (HardToken.parts n E)]
  simp only [Fintype.card_sum, Fintype.card_bool, card_endColour, card_ordered_pairs,
    Fintype.card_fin]
  ring

variable [DecidableEq E] {first second : E → Fin n} {rank : EndColour E ≃ Fin N}

omit [Fintype E] in
/-- The number of a triple with its mark is at most the number of all triples. -/
theorem rank_add_mark_le (rank : EndColour E ≃ Fin N) (S : Finset (EndColour E))
    (t : EndColour E) : (rank t : ℕ) + (if t ∈ S then 1 else 0) ≤ N := by
  have := (rank t).isLt
  split_ifs <;> omega

omit [Fintype E] in
theorem mark_cast (r : ℕ) (S : Finset (EndColour E)) (t : EndColour E) :
    ((r + if t ∈ S then 1 else 0 : ℕ) : ℝ) = r + if t ∈ S then 1 else 0 := by
  split_ifs <;> simp

/-- The kernel gives a probability vector after every history. -/
theorem isRowStochastic_hardKernel [Nonempty E] :
    IsRowStochastic (hardKernel first second rank) := by
  have _ : Nonempty (Fin 2 ↪ Fin 3) :=
    Fintype.card_pos_iff.mp (card_ordered_pairs ▸ by norm_num)
  intro h
  unfold hardKernel
  split
  · exact isProbVec_pushMass _ isProbVec_uniformVec
  · exact isProbVec_pushMass _ isProbVec_uniformVec
  · exact isProbVec_pushMass _ isProbVec_uniformVec
  · exact isProbVec_pushMass _ isProbVec_uniformVec
  · next a b t =>
    refine isProbVec_pushMass _ (isProbVec_bernoulliVec ?_ ?_)
    · split_ifs <;> positivity
    · refine div_le_one_of_le₀ ?_ (by positivity)
      rw [← mark_cast]
      exact_mod_cast rank_add_mark_le rank _ t
  · exact Basic.Decision.isProbVec_single _

/-- The last step succeeds with probability `(r + φ) / N`. -/
theorem hardKernel_success (a b : HardToken n E) (t : EndColour E) :
    hardKernel first second rank [a, b, triple t] success =
      ((rank t : ℕ) + if t ∈ claimed first second a b then 1 else 0) / N := by
  simp [hardKernel, pushMass, bernoulliVec]

omit [Fintype E] in
/-- The probabilities of a uniform draw from `A` are multiples of `1 / M` if the size of `A`
divides `M`. -/
theorem uniform_fraction {A : Type} [Fintype A] {c M : ℕ} (size : M = c * Fintype.card A)
    (pos : 0 < M) (f : A → HardToken n E) (a : HardToken n E) :
    ∃ m : ℕ, pushMass f (uniformVec A) a = m / M := by
  have hc : (c : ℝ) ≠ 0 := by
    rintro zero
    rw [Nat.cast_eq_zero.mp zero, zero_mul] at size
    omega
  refine ⟨c * #{x | f x = a}, ?_⟩
  rw [pushMass_uniformVec_apply, size, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hc]

/-- All probabilities are multiples of `1 / N`, for the number `N = 6 k` of triples. -/
theorem hardKernel_fraction [Nonempty E] (rank : EndColour E ≃ Fin (6 * Fintype.card E))
    (h : List (HardToken n E)) (a : HardToken n E) :
    ∃ m : ℕ, hardKernel first second rank h a = m / (6 * Fintype.card E) := by
  have pos : 0 < 6 * Fintype.card E := by have := Fintype.card_pos (α := E); omega
  have ne : ((6 * Fintype.card E : ℕ) : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  have name : (6 * Fintype.card E : ℝ) = (6 * Fintype.card E : ℕ) := by push_cast; rfl
  rw [name]
  unfold hardKernel
  split
  · exact uniform_fraction (c := 2 * Fintype.card E) (by rw [Fintype.card_fin]; ring) pos _ a
  · exact uniform_fraction (c := Fintype.card E) (by rw [card_ordered_pairs]; ring) pos _ a
  · exact uniform_fraction (c := 1) (by rw [card_endColour, one_mul]) pos _ a
  · exact uniform_fraction (c := 1) (by rw [card_endColour, one_mul]) pos _ a
  · next b c t =>
    have le := rank_add_mark_le rank (claimed first second b c) t
    rw [← mark_cast]
    generalize (rank t : ℕ) + (if t ∈ claimed first second b c then 1 else 0) = m at le ⊢
    rw [pushMass, Fintype.sum_bool]
    cases a with
    | success => exact ⟨m, by simp [bernoulliVec]⟩
    | zero =>
      refine ⟨6 * Fintype.card E - m, ?_⟩
      rw [Nat.cast_sub le, sub_div, div_self ne]
      simp [bernoulliVec]
    | _ => exact ⟨0, by simp⟩
  · by_cases ha : a = zero
    · exact ⟨6 * Fintype.card E, by rw [ha, Pi.single_eq_same, div_self ne]⟩
    · exact ⟨0, by simp [ha]⟩

/-- The first token and every token after the fourth are certain. -/
theorem hardKernel_zero {h : List (HardToken n E)} (len : h.length = 0 ∨ 4 ≤ h.length) :
    hardKernel first second rank h zero = 1 := by
  unfold hardKernel
  split <;> simp at len ⊢

/-- After a history of zeros the token is `zero` for certain. -/
theorem hardKernel_replicate (m : ℕ) :
    hardKernel first second rank (List.replicate m zero) = Pi.single zero 1 := by
  match m with
  | 0 | 1 | 2 | 3 => rfl
  | m + 4 =>
    unfold hardKernel
    split <;> simp_all [List.replicate_succ]

/-! ### The claims of all histories together -/

/-- The history after which step 2 writes: a vertex or an edge. -/
def startToken : Fin n ⊕ E → HardToken n E := Sum.elim vertex edge

/-- The answer of step 2: a colour for a vertex and a pair of colours for an edge. -/
def answerToken (χ : Fin n → Fin 3) (y : E → Fin 2 ↪ Fin 3) : Fin n ⊕ E → HardToken n E :=
  Sum.elim (fun v => colour (χ v)) fun e => colours (y e)

/-- The claims after the history `i`, if step 2 gives the answers `χ` and `y`. -/
def claims (first second : E → Fin n) (χ : Fin n → Fin 3) (y : E → Fin 2 ↪ Fin 3)
    (i : Fin n ⊕ E) : Finset (EndColour E) :=
  claimed first second (startToken i) (answerToken χ y i)

/-- For every edge and each of its ends there are two claims: the colour of this vertex and the
colour that the edge gives to it. -/
theorem mem_claims {χ : Fin n → Fin 3} {y : E → Fin 2 ↪ Fin 3} {t : EndColour E} :
    t ∈ Finset.univ.biUnion (claims first second χ y) ↔
      t.2.2 = χ (![first t.1, second t.1] t.2.1) ∨ t.2.2 = y t.1 t.2.1 := by
  simp [claims, startToken, answerToken, claimed]

/-- The number of all claims. For one end they are one or two triples. -/
theorem card_claims (χ : Fin n → Fin 3) (y : E → Fin 2 ↪ Fin 3) :
    #(Finset.univ.biUnion (claims first second χ y)) =
      ∑ e, ((if χ (first e) = y e 0 then 1 else 2) + if χ (second e) = y e 1 then 1 else 2) := by
  have two (a b : Fin 3) : ∑ c, (if c = a ∨ c = b then 1 else 0) = if a = b then 1 else 2 := by
    revert a b
    decide
  have set : Finset.univ.biUnion (claims first second χ y) =
      ({t | t.2.2 = χ (![first t.1, second t.1] t.2.1) ∨ t.2.2 = y t.1 t.2.1} : Finset _) := by
    ext t
    rw [mem_claims, Finset.mem_filter]
    simp
  rw [set, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  exact congrArg₂ (· + ·) (two _ _) (two _ _)

omit [DecidableEq E] in
private theorem two_mul_card_add (χ : Fin n → Fin 3) :
    2 * Fintype.card E + badEdges first second χ =
      ∑ e, (2 + if χ (first e) = χ (second e) then 1 else 0) := by
  rw [badEdges, Finset.card_filter, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_comm]

/-- **The cost of a bad edge.** Every edge has at least two claims, and at least three if its two
ends have the same colour. -/
theorem le_card_claims (χ : Fin n → Fin 3) (y : E → Fin 2 ↪ Fin 3) :
    2 * Fintype.card E + badEdges first second χ ≤
      #(Finset.univ.biUnion (claims first second χ y)) := by
  rw [card_claims, two_mul_card_add]
  refine Finset.sum_le_sum fun e _ => ?_
  have ne : y e 0 ≠ y e 1 := (y e).injective.ne (by decide)
  split_ifs with bad h h' h' h h' h' <;> simp_all

/-- The bound is attained if every edge gives its first end the right colour, and its second end
too unless the two ends have the same colour. -/
theorem card_claims_eq {χ : Fin n → Fin 3} {y : E → Fin 2 ↪ Fin 3}
    (right : ∀ e, y e 0 = χ (first e))
    (right' : ∀ e, y e 1 = χ (second e) ↔ χ (first e) ≠ χ (second e)) :
    #(Finset.univ.biUnion (claims first second χ y)) =
      2 * Fintype.card E + badEdges first second χ := by
  rw [card_claims, two_mul_card_add]
  refine Finset.sum_congr rfl fun e _ => ?_
  have other := right' e
  rw [ite_eq_left (right e).symm]
  by_cases bad : χ (first e) = χ (second e)
  · rw [ite_eq_left bad, ite_eq_right fun h => other.mp h.symm bad]
  · rw [ite_eq_right bad, ite_eq_left (other.mpr bad).symm]

/-- A permutation of the colours does not change the number of claims. -/
theorem card_claims_perm (τ : Equiv.Perm (Fin 3)) (χ : Fin n → Fin 3) (y : E → Fin 2 ↪ Fin 3) :
    #(Finset.univ.biUnion (claims first second (fun v => τ (χ v)) fun e => τ • y e)) =
      #(Finset.univ.biUnion (claims first second χ y)) := by
  rw [card_claims, card_claims]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [smul_apply, Equiv.Perm.smul_def, τ.injective.eq_iff]

end WhichStep.Joint
