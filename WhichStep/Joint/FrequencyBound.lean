module

public import WhichStep.Joint.BackwardPassVectors
public import WhichStep.Joint.NessGroupMaximum
public import WhichStep.Joint.Rates
public import WhichStep.Replay.ManyChanges

/-! # A lower bound for how often a group is blamed

The recursion `passBound` looks at one history at a time. At a step outside the group it takes the
better of the recorded token and the smallest mean over the possible conditional laws of the
natural answer.

* `Frequency.passBound_le_successVector`: under any possible laws of the rows, the probability that
  some path from a set of histories succeeds is at least the bound at each history of the set. The
  rows of later steps are independent of the row of the present step.
* `Frequency.passBound_eq_one_of_force`: if the backward test `Force` succeeds, the bound is one.
* `Frequency.exists_safe_rows`: let every history draw its answer independently from a law that
  attains the smallest mean. If the bound is zero, no path succeeds under these laws.
* `frequencyBound`: the three parts together.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Basic.Sampling Replay Basic.Bounds Structural

namespace Frequency

/-! ### The smallest mean under a cap -/

section Tail

variable {V : Type} [Fintype V] {q : V → ℝ} {α : ℝ}

/-- Some possible law attains the smallest mean. -/
theorem exists_eq_lowerTail (hq : IsProbVec q) (h0 : 0 < α) (h1 : α ≤ 1) (w : V → ℝ) :
    ∃ c ∈ rowEnvelope q α, ∑ a, c a * w a = lowerTail q α w := by
  have cont : Continuous fun c : V → ℝ => ∑ a, c a * w a := by fun_prop
  have ne : (rowEnvelope q α).Nonempty := ⟨q, nominal_mem_envelope q hq h0 h1⟩
  exact ((envelope_compact q α).image cont).sInf_mem (ne.image _)

/-- The mean under any possible law is at least the smallest mean. -/
theorem lowerTail_le {c : V → ℝ} (hc : c ∈ rowEnvelope q α) (w : V → ℝ) :
    lowerTail q α w ≤ ∑ a, c a * w a := by
  have cont : Continuous fun c : V → ℝ => ∑ a, c a * w a := by fun_prop
  exact csInf_le ((envelope_compact q α).image cont).bddBelow ⟨c, hc, rfl⟩

/-- A possible law gives no mass to an answer of probability zero. -/
theorem pos_of_mem_envelope (hq : IsProbVec q) {c : V → ℝ} (hc : c ∈ rowEnvelope q α) {a : V}
    (ne : c a ≠ 0) : 0 < q a := by
  refine lt_of_le_of_ne (hq.nonneg a) fun zero => ne (le_antisymm ?_ (hc.1 a).1)
  exact (hc.1 a).2.trans (by rw [← zero, zero_div])

theorem lowerTail_mem_Icc (hq : IsProbVec q) (h0 : 0 < α) (h1 : α ≤ 1) {w : V → ℝ}
    (hw : ∀ b, w b ∈ Set.Icc (0 : ℝ) 1) : lowerTail q α w ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨c, hc, eq⟩ := exists_eq_lowerTail hq h0 h1 w
  rw [← eq]
  refine ⟨Finset.sum_nonneg fun a _ => mul_nonneg (hc.1 a).1 (hw a).1, ?_⟩
  rw [← hc.2]
  exact Finset.sum_le_sum fun a _ => mul_le_of_le_one_right (hc.1 a).1 (hw a).2

/-- If every answer of positive probability has the value `v`, the smallest mean is `v`. -/
theorem lowerTail_eq_of_forall (hq : IsProbVec q) (h0 : 0 < α) (h1 : α ≤ 1) {w : V → ℝ} {v : ℝ}
    (hw : ∀ b, 0 < q b → w b = v) : lowerTail q α w = v := by
  obtain ⟨c, hc, eq⟩ := exists_eq_lowerTail hq h0 h1 w
  rw [← eq, ← one_mul v, ← hc.2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ne : c a = 0
  · rw [ne, zero_mul, zero_mul]
  · rw [hw a (pos_of_mem_envelope hq hc ne)]

/-- If one answer has at least the probability `α`, the smallest mean is at most its value. -/
theorem lowerTail_le_apply (hq : IsProbVec q) (h0 : 0 < α) {a : V} (heavy : α ≤ q a) (w : V → ℝ) :
    lowerTail q α w ≤ w a := by
  classical
  have hc : (fun b => if b = a then (1 : ℝ) else 0) ∈ rowEnvelope q α := by
    refine ⟨fun b => ?_, by simp⟩
    dsimp only
    split_ifs with h
    · exact ⟨zero_le_one, h ▸ (one_le_div₀ h0).mpr heavy⟩
    · exact ⟨le_rfl, div_nonneg (hq.nonneg b) h0.le⟩
  exact (lowerTail_le hc w).trans_eq (by simp)

end Tail

/-! ### The recursion -/

section Recursion

variable {V : Type} [Fintype V] {T : ℕ} {K : TokenKernel V} {s : Fin T → V} {g : List V → Bool}
  {D : Finset (Fin T)}

section Values

variable [Nonempty V]

theorem passBound_zero (h : List V) : passBound K s g D 0 h = if g h then 1 else 0 := by
  rw [passBound]

/-- At a step of the group the bound takes the best token. -/
theorem passBound_edit {n : ℕ} {h : List V} {r : Fin T} (len : h.length = r.val) (mem : r ∈ D) :
    passBound K s g D (n + 1) h =
      Finset.univ.sup' Finset.univ_nonempty fun a => passBound K s g D n (h ++ [a]) := by
  have lt : h.length < T := len.trans_lt r.isLt
  have same : (⟨h.length, lt⟩ : Fin T) = r := Fin.ext len
  simp only [passBound, lt, dite_true, same, mem, ite_true]

/-- At any other step it takes the better of the recorded token and the smallest mean. -/
theorem passBound_run {n : ℕ} {h : List V} {r : Fin T} (len : h.length = r.val) (out : r ∉ D) :
    passBound K s g D (n + 1) h = max (passBound K s g D n (h ++ [s r]))
      (lowerTail (K h) (K (before [] s r) (s r)) fun b => passBound K s g D n (h ++ [b])) := by
  have lt : h.length < T := len.trans_lt r.isLt
  have same : (⟨h.length, lt⟩ : Fin T) = r := Fin.ext len
  simp only [passBound, lt, dite_true, same, out, ite_false]

theorem passBound_mem_Icc (hK : IsRowStochastic K) (hs : Observed K s) (n : ℕ) (h : List V) :
    passBound K s g D n h ∈ Set.Icc (0 : ℝ) 1 := by
  induction n generalizing h with
  | zero =>
    rw [passBound_zero]
    split_ifs <;> simp
  | succ n ih =>
    by_cases lt : h.length < T
    · let r : Fin T := ⟨h.length, lt⟩
      by_cases mem : r ∈ D
      · rw [passBound_edit (r := r) rfl mem]
        obtain ⟨a⟩ := ‹Nonempty V›
        exact ⟨(ih (h ++ [a])).1.trans (Finset.le_sup' (fun a => passBound K s g D n (h ++ [a]))
          (Finset.mem_univ a)), Finset.sup'_le _ _ fun a _ => (ih (h ++ [a])).2⟩
      · rw [passBound_run (r := r) rfl mem]
        have tail := lowerTail_mem_Icc (hK h) (hs r) ((hK _).le_one (s r))
          fun b => ih (h ++ [b])
        exact ⟨(ih _).1.trans (le_max_left _ _), max_le (ih _).2 tail.2⟩
    · rw [passBound, dite_eq_right lt]
      simp

/-- Holding the recorded token never lowers the bound, at a step of the group or outside it. -/
theorem passBound_hold_le {n : ℕ} {h : List V} {r : Fin T} (len : h.length = r.val) :
    passBound K s g D n (h ++ [s r]) ≤ passBound K s g D (n + 1) h := by
  by_cases mem : r ∈ D
  · rw [passBound_edit len mem]
    exact Finset.le_sup' (fun a => passBound K s g D n (h ++ [a])) (Finset.mem_univ _)
  · rw [passBound_run len mem]
    exact le_max_left _ _

/-- **One is certain success.** If the backward test succeeds with some number of edits, then the
bound is one. -/
theorem passBound_eq_one_of_force (hK : IsRowStochastic K) (hs : Observed K s) {n : ℕ}
    {h : List V} {k : ℕ} (force : Force K s g D n h k) : passBound K s g D n h = 1 := by
  induction n generalizing h k with
  | zero =>
    rw [passBound_zero]
    exact ite_eq_left (show g h = true from force)
  | succ n ih =>
    refine le_antisymm (passBound_mem_Icc hK hs _ _).2 ?_
    obtain ⟨r, len, how⟩ := force
    -- one good child is enough at a step of the group
    have edit (mem : r ∈ D) {a : V} (good : passBound K s g D n (h ++ [a]) = 1) :
        1 ≤ passBound K s g D (n + 1) h := by
      rw [passBound_edit len mem, ← good]
      exact Finset.le_sup' (fun a => passBound K s g D n (h ++ [a])) (Finset.mem_univ a)
    have hold (good : passBound K s g D n (h ++ [s r]) = 1) :
        1 ≤ passBound K s g D (n + 1) h := good ▸ passBound_hold_le len
    rcases how with keep | ⟨mem, -, a, change⟩ | run
    · exact hold (ih keep)
    · exact edit mem (ih change)
    · by_cases fact : h = before [] s r
      · subst fact
        exact hold (ih (run _ (factual_allowed hs r)))
      by_cases mem : r ∈ D
      · obtain ⟨a, ok⟩ := exists_allowed hK hs h
        exact edit mem (ih (run a ok))
      · rw [passBound_run len mem]
        refine le_max_of_le_right (lowerTail_eq_of_forall (hK h) (hs r) ((hK _).le_one _)
          fun b pos => ih (run b ⟨pos, fun i eq => (fact ?_).elim⟩)).ge
        have same : r = i := Fin.ext (by rw [← len, eq, length_before_nil])
        rw [same, eq]

end Values

/-! ### The lower bound -/

omit [Fintype V] in
theorem ofFn_snoc {n : ℕ} (x : Fin n → V) (a : V) :
    List.ofFn (Fin.snoc (α := fun _ => V) x a) = List.ofFn x ++ [a] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  simp

/-- A possible law of a complete row is a probability vector, for every way to list the rows. -/
theorem row_law [DecidableEq V] {r : Fin T} {q : StepRow V r → ℝ} (hq : PosteriorRow K s r q) :
    IsProbVec q := by
  convert hq.law

/-- The law of one answer under a possible law of the complete row satisfies the caps. -/
theorem answer_mem_envelope [DecidableEq V] (hs : Observed K s) {r : Fin T}
    {q : StepRow V r → ℝ} (hq : PosteriorRow K s r q) (x : Fin r → V) :
    pushMass (fun z : StepRow V r => z x) q ∈
      rowEnvelope (K (List.ofFn x)) (K (before [] s r) (s r)) := by
  have law := row_law hq
  refine ⟨fun a => ⟨pushMass_nonneg _ law.nonneg a, ?_⟩, (pushMass_sum _ _).trans law.sum_eq_one⟩
  rw [le_div_iff₀ (hs r), mul_comm]
  refine le_of_eq_of_le ?_ (hq.cap x a)
  rw [pushMass, Finset.sum_filter]
  convert rfl

/-- Under a possible law of the complete row, a history `x` has the answer `a` with probability at
most `K x a` divided by the probability of the recorded token. -/
theorem eventMass_answer_le [DecidableEq V] (hs : Observed K s) {r : Fin T} {q : StepRow V r → ℝ}
    (hq : PosteriorRow K s r q) (x : Fin r → V) (a : V) :
    eventMass q {z | z x = a} ≤ K (List.ofFn x) a / K (before [] s r) (s r) := by
  refine le_of_eq_of_le ?_ ((answer_mem_envelope hs hq x).1 a).2
  rw [eventMass_def, pushMass]
  rfl

/-- **The lower bound.** The rows of the steps are independent with possible laws. Then the
probability that some path from `B` succeeds is at least the bound at every history in `B`. -/
theorem passBound_le_successVector [Nonempty V] (hs : Observed K s)
    {q : (r : Fin T) → StepRow V r → ℝ} (hq : ∀ r, PosteriorRow K s r (q r)) :
    ∀ {k n : ℕ}, n + k = T → ∀ {x : Fin n → V} {B : Finset (Fin n → V)}, x ∈ B →
      passBound K s g D k (List.ofFn x) ≤ successVector s g D q n B := by
  classical
  intro k
  induction k with
  | zero =>
    intro n hn x B hx
    obtain rfl : n = T := by omega
    rw [passBound_zero, successVector_last fun r => (hq r).law, gradeVector]
    by_cases win : g (List.ofFn x) = true
    · rw [ite_eq_left win, ite_eq_left ⟨x, hx, win⟩]
    · rw [ite_eq_right win]
      split_ifs <;> simp
  | succ k ih =>
    intro n hn x B hx
    let r : Fin T := ⟨n, by omega⟩
    have law := (hq r).law
    have child (z : StepRow V r) (a : V) (how : r ∈ D ∨ a = s r ∨ a = z x) :
        passBound K s g D k (List.ofFn x ++ [a]) ≤
          successVector s g D q (r + 1) (nextStarts s D r z B) := by
      rw [← ofFn_snoc]
      exact ih (show n + 1 + k = T by omega) (mem_nextStarts.mpr ⟨x, hx, a, how, rfl⟩)
    have fixed (a : V) (how : r ∈ D ∨ a = s r) : passBound K s g D k (List.ofFn x ++ [a]) ≤
        ∑ z, q r z * successVector s g D q (r + 1) (nextStarts s D r z B) := by
      rw [← one_mul (passBound K s g D k _), ← law.sum_eq_one, Finset.sum_mul]
      exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
        (child z a (how.imp_right .inl)) (law.nonneg z)
    have len : (List.ofFn x).length = r.val := List.length_ofFn
    change _ ≤ successVector s g D q r.val B
    rw [successVector_step r law, stepBack]
    by_cases mem : r ∈ D
    · rw [passBound_edit len mem]
      exact Finset.sup'_le _ _ fun a _ => fixed a (.inl mem)
    · rw [passBound_run len mem]
      refine max_le (fixed _ (.inr rfl)) ?_
      refine (lowerTail_le (answer_mem_envelope hs (hq r) x) _).trans ?_
      rw [pushMass_integral]
      exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
        (child z _ (.inr (.inr rfl))) (law.nonneg z)

/-! ### Safe laws -/

/-- Independent answers give a possible law of a row if each answer has a possible law and the
answer to the recorded history is the recorded token. -/
theorem posteriorRow_tensor {r : Fin T} {c : (Fin r → V) → V → ℝ} (hs : Observed K s)
    (mem : ∀ x, c x ∈ rowEnvelope (K (List.ofFn x)) (K (before [] s r) (s r)))
    (fact : ∀ a, c (past s r) a ≠ 0 → a = s r) : PosteriorRow K s r (tensor c) := by
  classical
  have law (x : Fin r → V) : IsProbVec (c x) := ⟨fun a => ((mem x).1 a).1, (mem x).2⟩
  refine ⟨isProbVec_tensor law, fun z ne => ?_, fun x a => ?_⟩
  · exact fact _ (Finset.prod_ne_zero_iff.mp ne _ (Finset.mem_univ _))
  · have eval := congrFun (pushMass_eval_tensor_of_normalized c x fun y _ =>
      (law y).sum_eq_one) a
    rw [pushMass] at eval
    rw [Finset.sum_filter, eval, mul_comm, ← le_div_iff₀ (hs r)]
    exact ((mem x).1 a).2

/-- **Zero can be attained.** If the bound at the root is zero, then for some possible laws of the
rows no path from the root succeeds. -/
theorem exists_safe_rows [Nonempty V] (hK : IsRowStochastic K) (hs : Observed K s)
    (safe : passBound K s g D T [] = 0) :
    ∃ q : (r : Fin T) → StepRow V r → ℝ, (∀ r, PosteriorRow K s r (q r)) ∧
      successVector s g D q 0 {Fin.elim0} = 0 := by
  classical
  have pick (r : Fin T) (x : Fin r → V) :
      ∃ c ∈ rowEnvelope (K (List.ofFn x)) (K (before [] s r) (s r)),
        (x = past s r → ∀ a, c a ≠ 0 → a = s r) ∧
        (r ∉ D → passBound K s g D (T - r) (List.ofFn x) = 0 →
          ∀ a, c a ≠ 0 → passBound K s g D (T - (r + 1)) (List.ofFn x ++ [a]) = 0) := by
    have len : (List.ofFn x).length = r.val := List.length_ofFn
    have left : T - r.val = T - (r.val + 1) + 1 := by omega
    have nonneg (h : List V) : 0 ≤ passBound K s g D (T - (r + 1)) h :=
      (passBound_mem_Icc hK hs _ _).1
    by_cases fact : x = past s r
    · refine ⟨fun a => if a = s r then 1 else 0, ⟨fun a => ?_, by simp⟩, fun _ a ne => ?_,
        fun out zero a ne => ?_⟩
      · subst fact
        rw [ofFn_past]
        by_cases ha : a = s r
        · subst ha
          simp [div_self (hs r).ne']
        · simp only [ha, ite_false, le_refl, true_and]
          exact div_nonneg ((hK _).nonneg _) (hs r).le
      · by_contra other
        exact ne (ite_eq_right other)
      · obtain rfl : a = s r := by
          by_contra other
          exact ne (ite_eq_right other)
        rw [left, passBound_run len out] at zero
        exact le_antisymm ((le_max_left _ _).trans zero.le) (nonneg _)
    · obtain ⟨c, hc, eq⟩ := exists_eq_lowerTail (hK (List.ofFn x)) (hs r) ((hK _).le_one (s r))
        fun b => passBound K s g D (T - (r + 1)) (List.ofFn x ++ [b])
      refine ⟨c, hc, fun h => (fact h).elim, fun out zero a ne => ?_⟩
      rw [left, passBound_run len out] at zero
      have sum : ∑ a, c a * passBound K s g D (T - (r + 1)) (List.ofFn x ++ [a]) = 0 := by
        refine le_antisymm (eq.le.trans ((le_max_right _ _).trans zero.le)) ?_
        exact Finset.sum_nonneg fun a _ => mul_nonneg (hc.1 a).1 (nonneg _)
      have terms := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        mul_nonneg (hc.1 a).1 (nonneg _)).mp sum a (Finset.mem_univ a)
      exact (mul_eq_zero.mp terms).resolve_left ne
  choose c mem recorded clear using pick
  refine ⟨fun r => tensor (c r), fun r => posteriorRow_tensor hs (mem r) (recorded r _ rfl), ?_⟩
  -- every history that can be reached is safe
  have never (z : (r : Fin T) → StepRow V r) (pos : ∀ r x, c r x (z r x) ≠ 0) :
      ∀ {k n : ℕ}, n + k = T → ∀ {B : Finset (Fin n → V)},
        (∀ x ∈ B, passBound K s g D (T - n) (List.ofFn x) = 0) → ¬ Succeeds s g D z n B := by
    intro k
    induction k with
    | zero =>
      intro n hn B zero win
      obtain rfl : n = T := by omega
      obtain ⟨x, hx, good⟩ := (succeeds_last B).mp win
      have := zero x hx
      rw [Nat.sub_self, passBound_zero, ite_eq_left good] at this
      exact one_ne_zero this
    | succ k ih =>
      intro n hn B zero win
      let r : Fin T := ⟨n, by omega⟩
      have next := (succeeds_step (s := s) (g := g) (D := D) (z := z) r B).mp win
      refine ih (show n + 1 + k = T by omega) (fun y hy => ?_) next
      obtain ⟨x, hx, a, how, rfl⟩ := mem_nextStarts.mp hy
      have root : passBound K s g D (T - r.val) (List.ofFn x) = 0 := zero x hx
      have len : (List.ofFn x).length = r.val := List.length_ofFn
      have left : T - r.val = T - (r.val + 1) + 1 := by omega
      have nonneg (h : List V) : 0 ≤ passBound K s g D (T - (r.val + 1)) h :=
        (passBound_mem_Icc hK hs _ _).1
      rw [ofFn_snoc]
      by_cases mem : r ∈ D
      · rw [left, passBound_edit len mem] at root
        exact le_antisymm ((Finset.le_sup' (fun a => passBound K s g D (T - (r.val + 1))
          (List.ofFn x ++ [a])) (Finset.mem_univ a)).trans root.le) (nonneg _)
      · rcases how with h | rfl | rfl
        · exact (mem h).elim
        · rw [left, passBound_run len mem] at root
          exact le_antisymm ((le_max_left _ _).trans root.le) (nonneg _)
        · exact clear r x mem root _ (pos r x)
  rw [successVector, eventMass_def]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases pos : ∀ r x, c r x (z r x) ≠ 0
  · refine ite_eq_right (never z pos (Nat.zero_add T) fun x hx => ?_)
    rw [Finset.mem_singleton.mp hx]
    simpa using safe
  · push Not at pos
    obtain ⟨r, x, zero⟩ := pos
    have row : tensor (c r) (z r) = 0 := Finset.prod_eq_zero (Finset.mem_univ x) zero
    have all : tensor (fun r => tensor (c r)) z = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) row
    rw [all, ite_self]

/-! ### Samplers -/

variable [Inhabited V]

/-- Under possible laws of the rows, the probability that the group passes is the probability that
some path from the empty history succeeds. -/
theorem rowMean_pass_eq [DecidableEq V] (hs : Observed K s) (fail : g (List.ofFn s) = false)
    {q : (r : Fin T) → StepRow V r → ℝ} (hq : ∀ r, PosteriorRow K s r (q r)) :
    rowMean q (Pass g D) = eventMass (tensor q) {z | Succeeds s g D z 0 {Fin.elim0}} := by
  rw [rowMean_pass hs hq fail, successVector]
  convert rfl

omit [Fintype V] in
/-- Every table property is a measurable event of the inputs of a sampler. -/
theorem measurableSet_table [Finite V] {Ω : Type} [MeasurableSpace Ω] {f : List V → Ω → V}
    (fibres : ∀ h, MeasurableFibres (f h)) (P : (List V → V) → Prop) :
    MeasurableSet {w : Fin T → Ω | P (response f w)} := by
  have joint : MeasurableFibres fun (w : Fin T → Ω) (r : Fin T) => rowOf f r (w r) := by
    intro z
    have box : {w : Fin T → Ω | (fun r : Fin T => rowOf f r (w r)) = z} =
        Set.univ.pi fun r : Fin T => {w | rowOf f r w = z r} := by
      ext w
      simp [funext_iff]
    rw [box]
    exact MeasurableSet.univ_pi fun r => measurableFibres_rowOf fibres r (z r)
  simpa only [response_eq_assembled, Set.mem_ofPred_eq] using
    measurableSet_mem_of_fibres joint {z | P (assembled z)}

/-- For every sampler with independent steps, the group passes with conditional probability at
least the bound. -/
theorem passBound_le_onRun (hK : IsRowStochastic K) (hs : Observed K s)
    (fail : g (List.ofFn s) = false) {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : List V → Ω → V} (hf : IsSampler K T μ f) :
    passBound K s g D T [] ≤ onRun μ f s (Pass g D) := by
  have rows := posteriorRow_rowLaw hK hs hf
  rw [onRun_eq_rowMean hf.fibres, rowMean_pass hs rows fail]
  simpa using passBound_le_successVector (g := g) (D := D) hs rows (Nat.zero_add T)
    (Finset.mem_singleton_self (Fin.elim0 : Fin 0 → V))

/-- If the bound is zero, one sampler with independent steps never lets the group pass on the
recorded run. -/
theorem exists_onRun_eq_zero (hK : IsRowStochastic K) (hs : Observed K s)
    (fail : g (List.ofFn s) = false) (safe : passBound K s g D T [] = 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (f : List V → Ω → V),
      IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧ onRun μ f s (Pass g D) = 0 := by
  obtain ⟨q, hq, zero⟩ := exists_safe_rows hK hs safe
  obtain ⟨Ω, _, μ, f, prob, sampler, eq⟩ := (rowLaws hK hs).2 q hq
  exact ⟨Ω, _, μ, f, prob, sampler, by rw [eq, rowMean_pass hs hq fail, zero]⟩

end Recursion

end Frequency

open Frequency in
/-- **The frequency bound.** In every refinement and for every sampler with independent steps, some
member of the group is blamed with at least the probability `passBound`. It is one exactly if the
group passes for certain, and zero exactly if one sampler and one refinement clear the group. -/
theorem frequencyBound : FrequencyBound := by
  intro V _ _ _ T K hK s hs g fail D
  have lower {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {f : List V → Ω → V} (hf : IsSampler K T μ f) {ν : Type} {W : ν → Type}
      {N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)}
      (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g)) (v : Version) :
      passBound K s g D T [] ≤ onRun μ f s fun u => ∃ i ∈ D, i ∈ members N v u :=
    (passBound_le_onRun hK hs fail hf).trans <| onRun_mono hf fun u _ pass =>
      (meets_iff (A := fun C => Pass g C u) pass_mono _).mpr
        (list_excludes ref (members_list N v u)) D pass
  refine ⟨fun hf _ _ _ ref v => lower hf ref v, ⟨fun one => ?_, passBound_eq_one_of_force hK hs⟩,
    fun zero => ?_, ?_⟩
  · refine (sure_pass hK hs fail D).mp fun {Ω} _ {μ} _ {f} hf => ?_
    have full : onRun μ f s (Pass g D) = 1 :=
      le_antisymm measureReal_le_one (one ▸ passBound_le_onRun hK hs fail hf)
    have _ := isProbabilityMeasure_cond_run hf hs
    refine (mem_ae_iff_prob_eq_one (measurableSet_table hf.fibres _)).mpr ?_
    rwa [onRun, measureReal_def, ENNReal.toReal_eq_one_iff] at full
  · obtain ⟨Ω, _, μ, f, prob, sampler, clear⟩ := exists_onRun_eq_zero hK hs fail zero
    obtain ⟨ν, W, N, ref, ev⟩ := group_event (Pass g D) fun _ pass => pass
    refine ⟨Ω, _, μ, f, ν, W, N, prob, sampler, ref, fun v => le_antisymm ?_ measureReal_nonneg⟩
    rw [← clear]
    refine onRun_mono sampler fun u _ => ?_
    rintro ⟨j, hj, mem⟩
    exact ((ev u v j true).mp ((members_list N v u j).mpr mem)).resolve_right (not_not.mpr hj)
  · rintro ⟨Ω, _, μ, f, ν, W, N, _, sampler, ref, clear⟩
    exact le_antisymm ((lower sampler ref .modified).trans (clear .modified).le)
      (passBound_mem_Icc hK hs _ _).1

end WhichStep.Joint
