module

public import WhichStep.Replay.AllowedChances
public import WhichStep.Replay.ShortListsStatement

/-! # Longer lists leave less room

Four tokens have the laws `4/9, 3/9, 1/9, 1/9` before a change and `1/9, 1/9, 3/9, 4/9` after it.
What is the chance that a noise gives the first token before the change and the third token after
it? For the samplers that are exact and stable on a list of laws, the possible values form an
interval that depends on the list (`fourToken_two_laws`, `fourToken_stay_laws`,
`fourToken_mixed_laws`).

| list | least | greatest |
|---|---|---|
| the two laws | `0` | `1/3` |
| the two laws, and `stayLaw` for the second and for the third token | `1/84` | `19/84` |
| also the laws that give each token its weight from one of the two laws | `3/28` | `13/84` |

Gumbel-max has the value `79/588` (`fourToken_gumbel`).

The ends of the intervals are attained by lists of weighted tables of answers. The bounds need at
most six laws each. For example, suppose that the answer after the change is the third token, and
the answer to `stayLaw` for the second token is not. Then the answer before the change is the first
token. The two laws give the third token the probabilities `1/3` and `9/28`, and
`1/3 - 9/28 = 1/84`.
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open MeasureTheory Set
open Basic.Probability (IsProbVec)
open Basic.Sampling (raceTable)
open Basic.Gumbel (raceTable_eq_integral_slope)
open Basic.Gumbel.OffDiagonal (density envelope integrable_density)

/-! ### Laws with whole weights and coded tables -/

/-- The law on four tokens with probabilities proportional to the weights `w`. -/
noncomputable def ofWeights (w : Fin 4 → ℕ) (a : Fin 4) : ℝ := w a / ((∑ b, w b : ℕ) : ℝ)

/-- The answer to the law number `k` in the table with the code `c`. The answers are the digits of
the code in base four. -/
def codedAnswer (c k : ℕ) : Fin 4 := Fin.ofNat 4 (c / 4 ^ k)

/-- Stability of the answers `t` to laws with whole weights, checked with whole numbers. -/
def StableOnWeights {m : ℕ} (w : Fin m → Fin 4 → ℕ) (t : Fin m → Fin 4) : Prop :=
  ∀ k l, t k = t l ∨ w l (t k) * w k (t l) < w l (t l) * w k (t k)

instance {m : ℕ} (w : Fin m → Fin 4 → ℕ) (t : Fin m → Fin 4) : Decidable (StableOnWeights w t) := by
  unfold StableOnWeights
  infer_instance

/-- The list `L` contains weights and codes of tables of answers to the laws `w`. The weights add up
to `W`, the tables are stable, and the answers have the right laws. The answers to the laws number
`i` and `j` are the first and the third token with the weight `N`. -/
def IsCodedPlan {m : ℕ} (w : Fin m → Fin 4 → ℕ) (i j : Fin m) (L : List (ℕ × ℕ)) (N W : ℕ) :
    Prop :=
  0 < W ∧ (L.map fun e => e.1).sum = W ∧
    (∀ (k : Fin m) (a : Fin 4),
      (L.map fun e => if codedAnswer e.2 k = a then e.1 else 0).sum * ∑ b, w k b = w k a * W) ∧
    (∀ e ∈ L, StableOnWeights w fun k => codedAnswer e.2 k) ∧
    (L.map fun e => if codedAnswer e.2 i = 0 ∧ codedAnswer e.2 j = 2 then e.1 else 0).sum = N

instance {m : ℕ} (w : Fin m → Fin 4 → ℕ) (i j : Fin m) (L : List (ℕ × ℕ)) (N W : ℕ) :
    Decidable (IsCodedPlan w i j L N W) := by
  unfold IsCodedPlan
  infer_instance

section Codes

variable {m : ℕ} {w : Fin m → Fin 4 → ℕ} {i j : Fin m}

private theorem stableOnList_iff (tot : ∀ k, 0 < ∑ b, w k b) {t : Fin m → Fin 4} :
    StableOnList (fun k => ofWeights (w k)) t ↔ StableOnWeights w t := by
  refine forall_congr' fun k => forall_congr' fun l => ?_
  have pos : (0 : ℝ) < ((∑ b, w l b : ℕ) : ℝ) * ((∑ b, w k b : ℕ) : ℝ) :=
    mul_pos (by exact_mod_cast tot l) (by exact_mod_cast tot k)
  rw [← or_iff_not_imp_left]
  refine or_congr Iff.rfl ?_
  simp only [ofWeights, div_mul_div_comm]
  rw [div_lt_div_iff_of_pos_right pos]
  exact_mod_cast Iff.rfl

/-- A coded plan is a sampler. -/
private theorem mem_of_plan (tot : ∀ k, 0 < ∑ b, w k b) {L : List (ℕ × ℕ)} {N W : ℕ}
    (plan : IsCodedPlan w i j L N W) :
    (N : ℝ) / W ∈ allowedChances (range fun k => ofWeights (w k)) (ofWeights (w i))
      (ofWeights (w j)) 0 2 := by
  obtain ⟨posW, total, marginal, stable, value⟩ := plan
  have W0 : (0 : ℝ) < W := by exact_mod_cast posW
  have sums (P : ℕ → Prop) [DecidablePred P] :
      ∑ x : Fin L.length, (if P L[x.1].2 then (L[x.1].1 : ℝ) / W else 0) =
        ((L.map fun e => if P e.2 then e.1 else 0).sum : ℕ) / W := by
    rw [← Fin.sum_univ_fun_getElem L fun e => if P e.2 then e.1 else 0, Nat.cast_sum,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  have prob : IsProbVec fun x : Fin L.length => (L[x.1].1 : ℝ) / W := by
    refine ⟨fun x => by positivity, ?_⟩
    have all := sums fun _ => True
    simp only [ite_true] at all
    rw [all, total, div_self W0.ne']
  have key := mem_allowedChances_of_plan (law := fun k => ofWeights (w k))
    (T := fun (x : Fin L.length) k => codedAnswer L[x.1].2 k) (v := fun x => (L[x.1].1 : ℝ) / W)
    ⟨prob, fun x _ => (stableOnList_iff tot).mpr (stable _ (List.getElem_mem _)), fun k a => by
      rw [sums fun c => codedAnswer c k = a, ofWeights, div_eq_div_iff W0.ne'
        (by exact_mod_cast (tot k).ne')]
      exact_mod_cast marginal k a⟩ i j 0 2
  rwa [sums fun c => codedAnswer c i = 0 ∧ codedAnswer c j = 2, value] at key

/-- Whole numbers that bound the chance. -/
private theorem le_of_weights (tot : ∀ k, 0 < ∑ b, w k b) {x : ℝ}
    (hx : x ∈ allowedChances (range fun k => ofWeights (w k)) (ofWeights (w i))
      (ofWeights (w j)) 0 2) (c : Fin m → Fin 4 → ℤ) (e : ℤ)
    (h : ∀ t, StableOnWeights w t → ∑ k, c k (t k) ≤ if t i = 0 ∧ t j = 2 then e else 0) :
    ∑ k, ∑ d, (c k d : ℝ) * ofWeights (w k) d ≤ e * x := by
  refine le_of_certificate hx (fun k d => (c k d : ℝ)) e fun t ht => ?_
  have := h t ((stableOnList_iff tot).mp ht)
  split_ifs at this ⊢ <;> exact_mod_cast this

end Codes

/-! ### The laws -/

/-- The law before the change. -/
noncomputable def oldLaw : Fin 4 → ℝ := ![4 / 9, 3 / 9, 1 / 9, 1 / 9]

/-- The law after the change. -/
noncomputable def newLaw : Fin 4 → ℝ := ![1 / 9, 1 / 9, 3 / 9, 4 / 9]

/-- The laws that give each token its weight from `p` or from `q`, up to a common factor. -/
def mixedLaws (p q : Fin 4 → ℝ) : Set (Fin 4 → ℝ) :=
  {r | ∃ w : Fin 4 → ℝ, (∀ a, w a = p a ∨ w a = q a) ∧ r = fun a => w a / ∑ b, w b}

private theorem oldLaw_eq : ofWeights ![4, 3, 1, 1] = oldLaw := by
  funext a
  fin_cases a <;> norm_num [ofWeights, oldLaw, Fin.sum_univ_four]

private theorem newLaw_eq : ofWeights ![1, 1, 3, 4] = newLaw := by
  funext a
  fin_cases a <;> norm_num [ofWeights, newLaw, Fin.sum_univ_four]

private theorem stayLaw_four (a b : Fin 4) : stayLaw oldLaw newLaw a b =
    max (oldLaw b / oldLaw a) (newLaw b / newLaw a) /
      (max (oldLaw 0 / oldLaw a) (newLaw 0 / newLaw a) +
        max (oldLaw 1 / oldLaw a) (newLaw 1 / newLaw a) +
        max (oldLaw 2 / oldLaw a) (newLaw 2 / newLaw a) +
        max (oldLaw 3 / oldLaw a) (newLaw 3 / newLaw a)) :=
  congrArg (max (oldLaw b / oldLaw a) (newLaw b / newLaw a) / ·)
    (Fin.sum_univ_four fun c : Fin 4 => max (oldLaw c / oldLaw a) (newLaw c / newLaw a))

private theorem stayLaw_one : ofWeights ![4, 3, 9, 12] = stayLaw oldLaw newLaw 1 := by
  funext a
  rw [stayLaw_four]
  fin_cases a <;> norm_num [ofWeights, oldLaw, newLaw, Fin.sum_univ_four, max_def]

private theorem stayLaw_two : ofWeights ![12, 9, 3, 4] = stayLaw oldLaw newLaw 2 := by
  funext a
  rw [stayLaw_four]
  fin_cases a <;> norm_num [ofWeights, oldLaw, newLaw, Fin.sum_univ_four, max_def]

/-- The weights of the law that takes the weight of `newLaw` for the tokens in `c`. -/
def mixedWeights (c : Fin 4 → Bool) (a : Fin 4) : ℕ :=
  if c a then ![1, 1, 3, 4] a else ![4, 3, 1, 1] a

/-- The weights of the sixteen mixed laws, and of `stayLaw` for the second and the third token. -/
def allWeights (k : Fin 18) : Fin 4 → ℕ :=
  if k.val = 16 then ![4, 3, 9, 12] else if k.val = 17 then ![12, 9, 3, 4] else
    mixedWeights fun a => k.val.testBit a

private theorem ofWeights_mixed (c : Fin 4 → Bool) : ofWeights (mixedWeights c) =
    fun a => (if c a then newLaw a else oldLaw a) / ∑ b, if c b then newLaw b else oldLaw b := by
  have ninth (a : Fin 4) : (if c a then newLaw a else oldLaw a) = (mixedWeights c a : ℝ) / 9 := by
    unfold mixedWeights
    split_ifs <;> fin_cases a <;> norm_num [oldLaw, newLaw]
  funext a
  simp only [ninth, ofWeights, ← Finset.sum_div, Nat.cast_sum]
  rw [div_div_div_cancel_right₀ (by norm_num)]

private theorem range_allWeights : range (fun k => ofWeights (allWeights k)) =
    {stayLaw oldLaw newLaw 1, stayLaw oldLaw newLaw 2} ∪ mixedLaws oldLaw newLaw := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨k, rfl⟩
    dsimp only
    unfold allWeights
    split_ifs
    · exact .inl (.inl stayLaw_one)
    · exact .inl (.inr stayLaw_two)
    · refine .inr ⟨fun a => if k.val.testBit a then newLaw a else oldLaw a, fun a => ?_,
        ofWeights_mixed _⟩
      dsimp only
      split_ifs
      · exact .inr rfl
      · exact .inl rfl
  · rintro r ((rfl | rfl) | ⟨w, hw, rfl⟩)
    · exact ⟨16, stayLaw_one⟩
    · exact ⟨17, stayLaw_two⟩
    · classical
      have code : ∀ c : Fin 4 → Bool, ∃ k : Fin 18, allWeights k = mixedWeights c := by
        decide +kernel
      obtain ⟨k, hk⟩ := code fun a => decide (w a = newLaw a)
      refine ⟨k, ?_⟩
      have same (a : Fin 4) : (if decide (w a = newLaw a) then newLaw a else oldLaw a) = w a := by
        by_cases h : w a = newLaw a
        · rw [decide_eq_true h]
          exact h.symm
        · rw [decide_eq_false h]
          exact ((hw a).resolve_right h).symm
      dsimp only
      rw [hk, ofWeights_mixed]
      simp only [same]

/-! ### The intervals -/

/-- The weights of the two laws. -/
private def twoWeights : Fin 2 → Fin 4 → ℕ := ![![4, 3, 1, 1], ![1, 1, 3, 4]]

/-- The weights of the two laws, and of `stayLaw` for the second and for the third token. -/
private def fourWeights : Fin 4 → Fin 4 → ℕ :=
  ![![4, 3, 1, 1], ![1, 1, 3, 4], ![4, 3, 9, 12], ![12, 9, 3, 4]]

/-- The five laws behind the lower bound for the longest list. -/
private def lowWeights : Fin 5 → Fin 4 → ℕ :=
  ![![4, 3, 1, 1], ![1, 1, 3, 4], ![4, 3, 9, 12], ![4, 3, 1, 4], ![4, 1, 3, 4]]

/-- The six laws behind the upper bound for the longest list. -/
private def highWeights : Fin 6 → Fin 4 → ℕ :=
  ![![4, 3, 1, 1], ![1, 1, 3, 4], ![12, 9, 3, 4], ![4, 3, 1, 4], ![4, 3, 3, 4], ![4, 1, 3, 4]]

private theorem range_two : range (fun k => ofWeights (twoWeights k)) = {oldLaw, newLaw} := by
  have h0 : ofWeights (twoWeights 0) = oldLaw := oldLaw_eq
  have h1 : ofWeights (twoWeights 1) = newLaw := newLaw_eq
  ext r
  simp only [mem_range, Fin.exists_fin_two, h0, h1, mem_insert_iff, mem_singleton_iff, eq_comm]

private theorem range_four : range (fun k => ofWeights (fourWeights k)) =
    {oldLaw, newLaw, stayLaw oldLaw newLaw 1, stayLaw oldLaw newLaw 2} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact .inl oldLaw_eq
    · exact .inr (.inl newLaw_eq)
    · exact .inr (.inr (.inl stayLaw_one))
    · exact .inr (.inr (.inr stayLaw_two))
  · rintro _ (rfl | rfl | rfl | rfl)
    · exact ⟨0, oldLaw_eq⟩
    · exact ⟨1, newLaw_eq⟩
    · exact ⟨2, stayLaw_one⟩
    · exact ⟨3, stayLaw_two⟩

/-- The two laws alone. -/
theorem fourToken_two_laws :
    allowedChances {oldLaw, newLaw} oldLaw newLaw 0 2 = Icc 0 (1 / 3) := by
  have tot : ∀ k, 0 < ∑ b, twoWeights k b := by decide
  have low := mem_of_plan (i := 0) (j := 1) tot (N := 0) (W := 9)
    (L := [(1, 0), (1, 4), (2, 12), (2, 9), (1, 13), (1, 10), (1, 15)]) (by decide +kernel)
  have high := mem_of_plan (i := 0) (j := 1) tot (N := 3) (W := 9)
    (L := [(1, 0), (3, 8), (1, 5), (2, 13), (1, 14), (1, 15)]) (by decide +kernel)
  have order := ordConnected_allowedChances (law := fun k => ofWeights (twoWeights k)) (i := 0)
    (j := 1) (a := 0) (b := 2)
  have old : ofWeights (twoWeights 0) = oldLaw := oldLaw_eq
  have new : ofWeights (twoWeights 1) = newLaw := newLaw_eq
  rw [← range_two, ← old, ← new]
  refine Subset.antisymm (fun x hx => ⟨?_, ?_⟩) ?_
  · obtain ⟨_, _, _, _, -, -, -, -, rfl⟩ := hx
    exact measureReal_nonneg
  · have le := le_of_weights tot hx ![![0, 0, 0, 0], ![0, 0, -1, 0]] (-1) (by
      simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]
      decide +kernel)
    norm_num [Fin.sum_univ_succ, ofWeights, twoWeights] at le
    linarith
  · have ends : ((0 : ℕ) : ℝ) / (9 : ℕ) = 0 ∧ ((3 : ℕ) : ℝ) / (9 : ℕ) = 1 / 3 := by norm_num
    rw [ends.1] at low
    rw [ends.2] at high
    exact order.out low high

/-- Tables with the least chance for the two laws and two laws of `stayLaw`. -/
private def leastFour : List (ℕ × ℕ) :=
  [(28, 0), (1, 4), (3, 8), (4, 12), (72, 60), (4, 252), (27, 85), (54, 105), (3, 253), (27, 170),
   (1, 254), (28, 255)]

/-- Tables with the greatest chance for these four laws. -/
private def mostFour : List (ℕ × ℕ) :=
  [(28, 0), (1, 4), (3, 8), (54, 40), (4, 12), (18, 60), (4, 252), (27, 85), (54, 125), (3, 253),
   (27, 170), (1, 254), (28, 255)]

/-- Tables with the least chance for all eighteen laws. -/
private def leastAll : List (ℕ × ℕ) :=
  [(2520, 0), (945, 16320823296), (560, 10871670784), (150, 10885040128), (440, 3435956224),
   (5, 16320858112), (560, 67372036), (595, 16186082308), (10, 10804823044), (65, 16186115076),
   (310, 2281998340), (770, 16320858116), (110, 1145324612), (260, 16186098756), (20, 2227471428),
   (380, 11450755716), (280, 68719454852), (620, 17179837636), (595, 17179854020),
   (45, 17179847364), (600, 10880583816), (170, 11451017864), (770, 11455474312),
   (945, 17179856076), (435, 17179847372), (160, 68719454924), (660, 22637004101),
   (310, 34191263045), (200, 34359690565), (660, 28014118213), (240, 34191279429),
   (418, 28542608709), (92, 34359715141), (38, 28630690437), (72, 28634884741),
   (660, 28638685829), (170, 68719445445), (2310, 22906492245), (770, 34191267157),
   (462, 28543657301), (110, 28554143061), (308, 34359715157), (462, 28632787621),
   (418, 28638030501), (160, 34359715317), (130, 68719453685), (560, 34359735797),
   (30, 68719454965), (2310, 45812984490), (660, 45818555050), (110, 68719454890),
   (560, 68719454975), (2520, 68719476735)]

/-- Tables with the greatest chance for all eighteen laws. -/
private def mostAll : List (ℕ × ℕ) :=
  [(2520, 0), (945, 16320823296), (560, 10871670784), (440, 3435956224), (155, 16320858112),
   (560, 67372036), (150, 16186082308), (445, 16320824324), (30, 10804823044), (620, 10817405956),
   (40, 16186115076), (290, 2281998340), (175, 16320858116), (110, 1145324612), (70, 16186098756),
   (40, 2227471428), (400, 11450755716), (150, 11455474308), (660, 11458816644),
   (110, 68719454852), (175, 17179837636), (265, 17179854020), (330, 68719461572),
   (770, 10880583816), (770, 11455474312), (445, 17179838668), (945, 17179856076),
   (150, 17179847372), (660, 22637004101), (70, 33382810949), (550, 34191263045),
   (80, 34359690565), (590, 33382827333), (418, 28542608709), (110, 28554143045),
   (272, 34359715141), (18, 28630690437), (92, 28634884741), (290, 34359707077),
   (360, 34359716549), (10, 68719454917), (2310, 22906492245), (770, 34191267157),
   (462, 28543657301), (418, 34359715157), (462, 28632787621), (418, 28638030501),
   (560, 34359735797), (320, 68719454965), (2310, 45812984490), (660, 45818555050),
   (110, 68719454890), (560, 68719454975), (2520, 68719476735)]

/-- The two laws, and the laws of `stayLaw` for the second and for the third token. -/
theorem fourToken_stay_laws :
    allowedChances {oldLaw, newLaw, stayLaw oldLaw newLaw 1, stayLaw oldLaw newLaw 2}
      oldLaw newLaw 0 2 = Icc (1 / 84) (19 / 84) := by
  have tot : ∀ k, 0 < ∑ b, fourWeights k b := by decide
  have low := mem_of_plan (i := 0) (j := 1) tot (N := 3) (W := 252) (L := leastFour)
    (by decide +kernel)
  have high := mem_of_plan (i := 0) (j := 1) tot (N := 57) (W := 252) (L := mostFour)
    (by decide +kernel)
  have order := ordConnected_allowedChances (law := fun k => ofWeights (fourWeights k)) (i := 0)
    (j := 1) (a := 0) (b := 2)
  have old : ofWeights (fourWeights 0) = oldLaw := oldLaw_eq
  have new : ofWeights (fourWeights 1) = newLaw := newLaw_eq
  rw [← range_four, ← old, ← new]
  refine Subset.antisymm (fun x hx => ⟨?_, ?_⟩) ?_
  · have le := le_of_weights tot hx
      ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, -1, 0], ![0, 0, 0, 0]] 1 (by
        simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]
        decide +kernel)
    norm_num [Fin.sum_univ_succ, ofWeights, fourWeights] at le
    linarith
  · have le := le_of_weights tot hx
      ![![0, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 0], ![0, 0, 1, 0]] (-1) (by
        simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]
        decide +kernel)
    norm_num [Fin.sum_univ_succ, ofWeights, fourWeights] at le
    linarith
  · have ends : ((3 : ℕ) : ℝ) / (252 : ℕ) = 1 / 84 ∧ ((57 : ℕ) : ℝ) / (252 : ℕ) = 19 / 84 := by
      norm_num
    rw [ends.1] at low
    rw [ends.2] at high
    exact order.out low high

private theorem few_of_all {m : ℕ} {w : Fin m → Fin 4 → ℕ} (h : ∀ k, ∃ l, allWeights l = w k) :
    range (fun k => ofWeights (w k)) ⊆
      {stayLaw oldLaw newLaw 1, stayLaw oldLaw newLaw 2} ∪ mixedLaws oldLaw newLaw := by
  rw [← range_allWeights]
  rintro _ ⟨k, rfl⟩
  obtain ⟨l, hl⟩ := h k
  exact ⟨l, congrArg ofWeights hl⟩

/-- Also the laws that give each token its weight from one of the two laws. -/
theorem fourToken_mixed_laws :
    allowedChances ({stayLaw oldLaw newLaw 1, stayLaw oldLaw newLaw 2} ∪ mixedLaws oldLaw newLaw)
      oldLaw newLaw 0 2 = Icc (3 / 28) (13 / 84) := by
  have tot : ∀ k, 0 < ∑ b, allWeights k b := by decide +kernel
  have low := mem_of_plan (i := 0) (j := 15) tot (N := 2970) (W := 27720) (L := leastAll)
    (by decide +kernel)
  have high := mem_of_plan (i := 0) (j := 15) tot (N := 4290) (W := 27720) (L := mostAll)
    (by decide +kernel)
  have order := ordConnected_allowedChances (law := fun k => ofWeights (allWeights k)) (i := 0)
    (j := 15) (a := 0) (b := 2)
  have old : ofWeights (allWeights 0) = oldLaw := by
    rw [← oldLaw_eq]
    exact congrArg ofWeights (by decide +kernel)
  have new : ofWeights (allWeights 15) = newLaw := by
    rw [← newLaw_eq]
    exact congrArg ofWeights (by decide +kernel)
  rw [range_allWeights, old, new] at low high order
  refine Subset.antisymm (fun x hx => ⟨?_, ?_⟩) ?_
  · have old' : ofWeights (lowWeights 0) = oldLaw := oldLaw_eq
    have new' : ofWeights (lowWeights 1) = newLaw := newLaw_eq
    have few := allowedChances_anti (few_of_all (w := lowWeights) (by decide +kernel)) _ _ hx
    rw [← old', ← new'] at few
    have le := le_of_weights (by decide) few
      ![![0, 0, 0, 0], ![0, 0, 1, 0], ![-1, 0, -1, -1], ![1, 0, 0, 0], ![0, 0, 0, 1]] 1 (by
        simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]
        decide +kernel)
    norm_num [Fin.sum_univ_succ, ofWeights, lowWeights] at le
    linarith
  · have old' : ofWeights (highWeights 0) = oldLaw := oldLaw_eq
    have new' : ofWeights (highWeights 1) = newLaw := newLaw_eq
    have few := allowedChances_anti (few_of_all (w := highWeights) (by decide +kernel)) _ _ hx
    rw [← old', ← new'] at few
    have le := le_of_weights (by decide) few ![![0, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 1, 0],
      ![0, 1, 0, 0], ![0, -1, -1, 0], ![0, 0, 1, 0]] (-1) (by
        simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]
        decide +kernel)
    norm_num [Fin.sum_univ_succ, ofWeights, highWeights] at le
    linarith
  · have ends : ((2970 : ℕ) : ℝ) / (27720 : ℕ) = 3 / 28 ∧
        ((4290 : ℕ) : ℝ) / (27720 : ℕ) = 13 / 84 := by norm_num
    rw [ends.1] at low
    rw [ends.2] at high
    exact order.out low high

/-! ### Gumbel-max -/

private theorem isProbVec_oldLaw : IsProbVec oldLaw :=
  ⟨fun a => by fin_cases a <;> norm_num [oldLaw], by norm_num [oldLaw, Fin.sum_univ_four]⟩

private theorem isProbVec_newLaw : IsProbVec newLaw :=
  ⟨fun a => by fin_cases a <;> norm_num [newLaw], by norm_num [newLaw, Fin.sum_univ_four]⟩

private theorem envelope_eq (t : ℝ) : envelope oldLaw newLaw t =
    (max 4 t + max 3 t + max 1 (3 * t) + max 1 (4 * t)) / 9 := by
  have ninth (x y : ℝ) : max (x / 9) (y / 9 * t) = max x (y * t) / 9 := by
    rw [div_mul_eq_mul_div, max_div_div_right (by norm_num)]
  have cells : envelope oldLaw newLaw t = max (4 / 9) (1 / 9 * t) + max (3 / 9) (1 / 9 * t) +
      max (1 / 9) (3 / 9 * t) + max (1 / 9) (4 / 9 * t) := by
    rw [envelope, Fin.sum_univ_four]
    rfl
  rw [cells, ninth, ninth, ninth, ninth, one_mul]
  ring

/-- Under Gumbel-max a noise gives the first token before the change and the third token after it
with probability `79 / 588`. -/
theorem fourToken_gumbel : raceTable oldLaw newLaw 0 2 = 79 / 588 := by
  rw [raceTable_eq_integral_slope isProbVec_oldLaw isProbVec_newLaw (by decide)]
  have slopes : {t : ℝ | 0 < t ∧ oldLaw 2 ≤ newLaw 2 * t ∧ newLaw 0 * t < oldLaw 0} =
      Ico (1 / 3) 4 := by
    ext t
    have o0 : oldLaw 0 = 4 / 9 := rfl
    have o2 : oldLaw 2 = 1 / 9 := rfl
    have n0 : newLaw 0 = 1 / 9 := rfl
    have n2 : newLaw 2 = 3 / 9 := rfl
    simp only [mem_ofPred_eq, mem_Ico, o0, o2, n0, n2]
    constructor
    · rintro ⟨-, h, h'⟩
      constructor <;> linarith
    · rintro ⟨h, h'⟩
      refine ⟨?_, ?_, ?_⟩ <;> linarith
  have int {s t : ℝ} (hs : 0 ≤ s) (le : s ≤ t) :
      IntervalIntegrable (density oldLaw newLaw) volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le le).mpr
      ((integrable_density _ _ isProbVec_oldLaw.2 isProbVec_newLaw.2).mono_set fun x hx =>
        hs.trans_lt hx.1)
  have low : ∫ t in (1 / 3 : ℝ)..3, density oldLaw newLaw t = 81 / 98 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -(81 / 49) / (1 + t))
      (fun t ht => ?_) (int (by norm_num) (by norm_num))]
    · norm_num
    · rw [uIcc_of_le (by norm_num)] at ht
      obtain ⟨h1, h3⟩ := ht
      have pos : 1 + t ≠ 0 := by linarith
      have d : HasDerivAt (fun t : ℝ => -(81 / 49) / (1 + t))
          ((0 * (1 + t) - -(81 / 49) * 1) / (1 + t) ^ 2) t :=
        (hasDerivAt_const t (-(81 / 49 : ℝ))).div ((hasDerivAt_id t).const_add 1) pos
      convert d using 1
      have e : envelope oldLaw newLaw t = 7 * (1 + t) / 9 := by
        have e1 : max 4 t = 4 := max_eq_left (by linarith)
        have e2 : max 3 t = 3 := max_eq_left (by linarith)
        have e3 : max 1 (3 * t) = 3 * t := max_eq_right (by linarith)
        have e4 : max 1 (4 * t) = 4 * t := max_eq_right (by linarith)
        rw [envelope_eq, e1, e2, e3, e4]
        ring
      rw [density, e]
      field_simp
      norm_num
  have high : ∫ t in (3 : ℝ)..4, density oldLaw newLaw t = 9 / 112 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -(81 / 32) / (1 + 2 * t))
      (fun t ht => ?_) (int (by norm_num) (by norm_num))]
    · norm_num
    · rw [uIcc_of_le (by norm_num)] at ht
      obtain ⟨h3, h4⟩ := ht
      have pos : 1 + 2 * t ≠ 0 := by linarith
      have d : HasDerivAt (fun t : ℝ => -(81 / 32) / (1 + 2 * t))
          ((0 * (1 + 2 * t) - -(81 / 32) * (2 * 1)) / (1 + 2 * t) ^ 2) t :=
        (hasDerivAt_const t (-(81 / 32 : ℝ))).div (((hasDerivAt_id t).const_mul 2).const_add 1) pos
      convert d using 1
      have e : envelope oldLaw newLaw t = 4 * (1 + 2 * t) / 9 := by
        have e1 : max 4 t = 4 := max_eq_left (by linarith)
        have e2 : max 3 t = t := max_eq_right (by linarith)
        have e3 : max 1 (3 * t) = 3 * t := max_eq_right (by linarith)
        have e4 : max 1 (4 * t) = 4 * t := max_eq_right (by linarith)
        rw [envelope_eq, e1, e2, e3, e4]
        ring
      rw [density, e]
      field_simp
      norm_num
  rw [slopes, integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 3) (int (by norm_num) (by norm_num))
      (int (by norm_num) (by norm_num)), low, high]
  norm_num [oldLaw, newLaw]

end WhichStep.Replay.Examples
