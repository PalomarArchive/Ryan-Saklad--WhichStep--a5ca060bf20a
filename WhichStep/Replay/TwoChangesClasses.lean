module

public import WhichStep.Replay.TokenClasses

/-! # Two changes in one run: the recursion needs only the classes

The tokens fall into classes, and the class of the next token depends only on the classes of the
earlier ones (`IsClassKernel`). Take two changes in one run and a question that asks only for the
classes of the tokens in the two replays. Suppose that each token of the run has the whole
probability of its class at its step. Then the recursion on tokens and the recursion on classes have
the same lower end (`pairLow_replayRows_classes`).

The reason is that a part of a law, seen through the classes, is a part of the law of the classes,
and that every part of the law of the classes arises in this way (`image_pushMass_rowEnvelope`).
-/

@[expose] public section

namespace WhichStep.Replay

open Set
open Basic.Bounds (rowEnvelope)
open Basic.Probability (IsRowStochastic pushMass pushMass_sum)
open Basic.Sequence (TokenKernel)

universe u v

variable {V : Type u} {C : Type v} [Fintype V] [Fintype C] [DecidableEq C]

/-- **Parts of a law and classes.** Take a part of a law and look at the classes only. This is a
part of the law of the classes, and every part of the law of the classes arises in this way. -/
theorem image_pushMass_rowEnvelope {q : V → ℝ} (nonneg : ∀ a, 0 ≤ q a) (cls : V → C) (α : ℝ) :
    pushMass cls '' rowEnvelope q α = rowEnvelope (pushMass cls q) α := by
  have le_class (a : V) : q a ≤ pushMass cls q (cls a) := by
    have := Finset.single_le_sum (f := fun x => if cls x = cls a then q x else 0)
      (fun x _ => by split <;> first | exact nonneg x | exact le_rfl)
      (Finset.mem_univ a)
    simpa [pushMass] using this
  ext r'
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨fun d => ⟨Finset.sum_nonneg fun a _ => ?_, ?_⟩, (pushMass_sum cls r).trans hr.2⟩
    · split
      · exact (hr.1 a).1
      · exact le_rfl
    · rw [pushMass, pushMass, Finset.sum_div]
      refine Finset.sum_le_sum fun a _ => ?_
      split
      · exact (hr.1 a).2
      · simp
  · intro hr
    -- share the mass of a class among its tokens in proportion to their probabilities
    have zero {d : C} (none : pushMass cls q d = 0) : r' d = 0 := by
      refine le_antisymm ?_ (hr.1 d).1
      simpa [none] using (hr.1 d).2
    have image : pushMass cls (fun a => r' (cls a) * (q a / pushMass cls q (cls a))) = r' := by
      funext d
      have share : pushMass cls (fun a => r' (cls a) * (q a / pushMass cls q (cls a))) d =
          r' d / pushMass cls q d * pushMass cls q d := by
        have sum : r' d / pushMass cls q d * pushMass cls q d =
            ∑ a, r' d / pushMass cls q d * if cls a = d then q a else 0 := by
          rw [← Finset.mul_sum]
          rfl
        rw [sum, pushMass]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases here : cls a = d
        · subst here
          simp only [ite_true]
          ring
        · simp [here]
      rw [share]
      by_cases none : pushMass cls q d = 0
      · rw [none, mul_zero, zero none]
      · exact div_mul_cancel₀ _ none
    refine ⟨_, ⟨fun a => ⟨?_, ?_⟩, ?_⟩, image⟩
    · exact mul_nonneg (hr.1 _).1 (div_nonneg (nonneg a) ((nonneg a).trans (le_class a)))
    · by_cases none : pushMass cls q (cls a) = 0
      · have : q a = 0 := le_antisymm (none ▸ le_class a) (nonneg a)
        simp [this]
      · refine (mul_le_mul_of_nonneg_right (hr.1 (cls a)).2
          (div_nonneg (nonneg a) ((nonneg a).trans (le_class a)))).trans (le_of_eq ?_)
        field_simp
    · rw [← pushMass_sum cls, image, hr.2]

omit [Fintype C] in
/-- A certain token has a certain class. -/
private theorem pushMass_certain [DecidableEq V] (cls : V → C) (a : V) :
    pushMass cls (Pi.single a 1) = Pi.single (cls a) 1 := by
  funext d
  rw [pushMass, Finset.sum_eq_single a (fun b _ ne => by simp [ne]) (by simp)]
  by_cases eq : cls a = d
  · rw [ite_eq_left eq, ← eq, Pi.single_eq_same, Pi.single_eq_same]
  · rw [ite_eq_right eq, Pi.single_eq_of_ne (Ne.symm eq)]

variable [DecidableEq V] {cls : V → C} {K : TokenKernel V} {k : TokenKernel C} {T : ℕ}
  {s : Fin T → V}

/-- **The laws of a replay and their classes.** If each token of the run has the whole probability
of its class at its step, then the laws that the class of the next token can have in a replay are
the images of the laws that the token can have. -/
theorem replayRows_classes (hK : IsRowStochastic K) (classes : IsClassKernel cls K k)
    (whole : ∀ r, taken k (fun i => cls (s i)) r = taken K s r) (t : Fin T) (a : V) (h : List V) :
    replayRows k (fun i => cls (s i)) t (cls a) (h.map cls) =
      pushMass cls '' replayRows K s t a h := by
  unfold replayRows
  simp only [List.length_map]
  split_ifs
  · rw [image_singleton, pushMass_certain]
  · rw [image_singleton, pushMass_certain]
  · rw [image_pushMass_rowEnvelope (hK h).nonneg, classes h, whole]

/-- **Two changes and classes: the lower end.** The class of the next token depends only on the
classes of the earlier ones, and each token of the run has the whole probability of its class at
its step. For a question about the two replays that asks only for the classes the lower end of the
recursion on tokens is that of the recursion on classes. -/
theorem pairLow_replayRows_classes (hK : IsRowStochastic K) (classes : IsClassKernel cls K k)
    (whole : ∀ r, taken k (fun i => cls (s i)) r = taken K s r) (t t' : Fin T) (a a' : V)
    (c : List C → List C → ℝ) (n : ℕ) (h h' : List V) :
    pairLow (replayRows K s t a) (replayRows K s t' a')
        (fun g g' => c (g.map cls) (g'.map cls)) n h h' =
      pairLow (replayRows k (fun i => cls (s i)) t (cls a))
        (replayRows k (fun i => cls (s i)) t' (cls a')) c n (h.map cls) (h'.map cls) :=
  pairLow_pushMass (fun _ _ hp => (isProbVec_of_mem_replayRows hp).nonneg)
    (fun _ _ hp => (isProbVec_of_mem_replayRows hp).nonneg)
    (replayRows_classes hK classes whole t a) (replayRows_classes hK classes whole t' a') c n h h'

end WhichStep.Replay
