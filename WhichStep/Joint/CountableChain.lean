module

public import Mathlib.Algebra.Order.Star.Real
public import WhichStep.Joint.CountableValue
public import WhichStep.Joint.Structure

/-! # One policy tested along single chains

Samplers with linked noises only fix the joint law of the answers along one chain of nested
histories. A policy for the auxiliary experiment follows a single path. So its chance of success
can be read off chain by chain, and it does not depend on the way in which different chains are
linked. On the recorded run a success of the policy is a passing subset within the budget.

* `chain_legal`: given the run the table of answers is almost surely legal.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence
open Replay

variable {V Ω : Type} {T : ℕ} {K : TokenKernel V} {s : Fin T → V} {g : List V → Bool}
  {D : Finset (Fin T)} {f : List V → Ω → V} {h : List V} {y : ℕ → V}

/-! ### Tables that contain the record -/

/-- A list of `T` tokens is the list of its entries. -/
theorem exists_ofFn (len : h.length = T) : ∃ x : Fin T → V, List.ofFn x = h := by
  refine ⟨fun i => h.get (Fin.cast len.symm i), List.ext_getElem (by simp [len]) ?_⟩
  intro i hi hj
  simp

/-- A factual prefix determines its step. -/
theorem before_step {i j : Fin T} (eq : before [] s i = before [] s j) : i = j :=
  Fin.ext (by simpa only [length_before_nil] using congrArg List.length eq)

open Classical in
/-- The table with the recorded answers filled in at the prefixes of the run. -/
noncomputable def pin (s : Fin T → V) (u : List V → V) (h : List V) : V :=
  if fact : ∃ i, h = before [] s i then s fact.choose else u h

/-- At a prefix of the run the filled table gives the recorded token. -/
theorem pin_fact (u : List V → V) (i : Fin T) : pin s u (before [] s i) = s i := by
  classical
  have fact : ∃ j, before [] s i = before [] s j := ⟨i, rfl⟩
  rw [pin, dite_eq_left fact, ← before_step fact.choose_spec]

/-- At any other history the filled table keeps its answer. -/
theorem pin_off (u : List V → V) {i : Fin T} (len : h.length = i.val) (off : h ≠ before [] s i) :
    pin s u h = u h := by
  classical
  refine dite_eq_right ?_
  rintro ⟨j, rfl⟩
  exact off (congrArg _ (Fin.ext ((length_before_nil s j).symm.trans len)))

variable [Inhabited V]

/-- On the recorded run the answers at its prefixes are recorded already. -/
theorem pin_of_run {w : Fin T → Ω} (run : rollout f [] T w = s) :
    pin s (response f w) = response f w := by
  classical
  funext h
  by_cases fact : ∃ i, h = before [] s i
  · obtain ⟨i, rfl⟩ := fact
    rw [pin_fact, response_at]
    exact ((rollout_eq_iff _ _ _ _ _).mp run i).symm
  · exact dite_eq_right fact

/-- On the recorded run the table is legal for the kernel that allows every token. -/
theorem legal_of_run {w : Fin T → Ω} (run : rollout f [] T w = s) :
    Legal (fun _ _ => 1) s (response f w) := by
  refine ⟨fun h _ => ⟨zero_lt_one, ?_⟩, fun h le => ?_⟩
  · rintro i rfl
    rw [response_at]
    exact (rollout_eq_iff _ _ _ _ _).mp run i
  · exact dite_eq_right (not_lt.mpr le)

/-- On the recorded run a successful play is a passing subset within the budget. -/
theorem play_of_run {w : Fin T → Ω} (run : rollout f [] T w = s)
    (fail : g (List.ofFn s) = false) (D : Finset (Fin T)) (k : ℕ) :
    Play (response f w) s g D T [] k ↔ Within g D k (response f w) :=
  play_iff_within (legal_of_run run) fail D k

/-! ### Answers along one history -/

/-- The noises for which the answers at the proper prefixes of `h` are given by `y`. -/
def Past (T : ℕ) (f : List V → Ω → V) (h : List V) (y : ℕ → V) : Set (Fin T → Ω) :=
  {w | ∀ m < h.length, response f w (h.take m) = y m}

/-- Nothing is asked before the first step. -/
theorem past_nil : Past T f [] y = Set.univ :=
  Set.eq_univ_of_forall fun _ _ hm => absurd hm (Nat.not_lt_zero _)

/-- One more answer extends the condition by one row. -/
theorem past_split (T : ℕ) (f : List V → Ω → V) (h : List V) (y : ℕ → V) (a b : V) :
    Past T f h y ∩ {w | response f w h = b} =
      Past T f (h ++ [a]) (Function.update y h.length b) := by
  ext w
  constructor
  · rintro ⟨old, new⟩ m hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp (by simpa using hm) with lt | rfl
    · rw [List.take_append_of_le_length lt.le, Function.update_of_ne lt.ne]
      exact old m lt
    · rw [List.take_append_of_le_length le_rfl, List.take_length, Function.update_self]
      exact new
  · intro all
    refine ⟨fun m hm => ?_, ?_⟩
    · have at_m := all m (by simp; omega)
      rwa [List.take_append_of_le_length hm.le, Function.update_of_ne hm.ne] at at_m
    · have at_end := all h.length (by simp)
      rwa [List.take_append_of_le_length le_rfl, List.take_length, Function.update_self] at at_end

variable [MeasurableSpace Ω]

/-- A single answer is an event. -/
theorem measurableSet_answer (fibres : ∀ h, Basic.Sampling.MeasurableFibres (f h))
    (h : List V) (b : V) : MeasurableSet {w : Fin T → Ω | response f w h = b} := by
  by_cases lt : h.length < T
  · have eq : {w : Fin T → Ω | response f w h = b} =
        (fun w => w ⟨h.length, lt⟩) ⁻¹' {z | f h z = b} := by
      ext w
      simp only [response, lt, dite_true, Set.mem_ofPred_eq, Set.mem_preimage]
    rw [eq]
    exact measurable_pi_apply _ (fibres h b)
  · simp only [response, lt, dite_false]
    exact MeasurableSet.const _

/-- The answers along a history form an event. -/
theorem measurableSet_past (fibres : ∀ h, Basic.Sampling.MeasurableFibres (f h))
    (h : List V) (y : ℕ → V) : MeasurableSet (Past T f h y) := by
  have eq : Past T f h y =
      ⋂ m, ⋂ (_ : m < h.length), {w | response f w (h.take m) = y m} := by
    ext w
    simp [Past]
  rw [eq]
  exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => measurableSet_answer fibres _ _

variable {P : Measure (Fin T → Ω)} [IsProbabilityMeasure P]

/-- Finite collections of disjoint answer events have total mass at most the mass of the
containing event, even for an uncountable set of possible answers. -/
private theorem answer_bound (fibres : ∀ h, Basic.Sampling.MeasurableFibres (f h))
    {A : Set (Fin T → Ω)} (ha : MeasurableSet A) (h : List V) (B : Finset V) :
    ∑ b ∈ B, P.real (A ∩ {w | response f w h = b}) ≤ P.real A := by
  rw [← measureReal_biUnion_finset]
  · exact measureReal_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_left)
  · intro i _ j _ ne
    exact Set.disjoint_left.mpr fun _ hi hj => ne (hi.2.symm.trans hj.2)
  · exact fun b _ => ha.inter (measurableSet_answer fibres h b)

/-- If the lower bounds for the disjoint parts add up to the whole, they are equalities. -/
private theorem exact_parts (fibres : ∀ h, Basic.Sampling.MeasurableFibres (f h))
    {A : Set (Fin T → Ω)} (ha : MeasurableSet A) {p : V → ℝ} (total : HasSum p (P.real A))
    (lower : ∀ b, p b ≤ P.real (A ∩ {w | response f w h = b})) (b : V) :
    P.real (A ∩ {w | response f w h = b}) = p b := by
  have finite := answer_bound (P := P) fibres ha h
  have sum := summable_of_sum_le (fun _ => measureReal_nonneg) finite
  refine le_antisymm (le_of_not_gt fun lt => ?_) (lower b)
  have bad := total.summable.tsum_lt_tsum lower lt sum
  rw [total.tsum_eq] at bad
  exact bad.not_ge (hasSum_le_of_sum_le sum.hasSum finite)

/-- Summing the lower bounds on the children gives the same lower bound at the parent. -/
private theorem past_lower (hK : CountableRows K) (hP : LooksRight K 0 P f) (h : List V)
    (le : h.length ≤ T) (y : ℕ → V) :
    (∏ m ∈ Finset.range h.length, K (h.take m) (y m)) ≤ P.real (Past T f h y) := by
  obtain ⟨d, hd⟩ : ∃ d, h.length + d = T := ⟨T - h.length, by omega⟩
  induction d generalizing h y with
  | zero =>
    obtain ⟨x, rfl⟩ := exists_ofFn (T := T) (h := h) (by omega)
    have rows (r : Fin T) : before [] x r = (List.ofFn x).take r.val := List.nil_append _
    have eq : Past T f (List.ofFn x) y = {w | ∀ r : Fin T, f (before [] x r) (w r) = y r.val} := by
      ext w
      simp only [Past, List.length_ofFn, Set.mem_ofPred_eq]
      constructor
      · intro all r
        rw [← response_at (f := f) w x r, rows]
        exact all r r.isLt
      · intro all m hm
        have at_m := all ⟨m, hm⟩
        rwa [← response_at (f := f) w x ⟨m, hm⟩, rows] at at_m
    rw [eq, hP.law [] rfl x fun r => y r.val, List.length_ofFn, Finset.prod_range]
    exact le_of_eq <| Finset.prod_congr rfl fun r _ => by rw [rows]
  | succ d ih =>
    have parts (b : V) :
        (∏ m ∈ Finset.range h.length, K (h.take m) (y m)) * K h b ≤
        P.real (Past T f h y ∩ {w | response f w h = b}) := by
      rw [past_split T f h y default b]
      refine le_trans (le_of_eq ?_) (ih _ (by simp; omega) _ (by simp; omega))
      rw [List.length_append, List.length_singleton, Finset.prod_range_succ,
        List.take_append_of_le_length le_rfl, List.take_length, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun m hm => ?_
      have lt := Finset.mem_range.mp hm
      rw [List.take_append_of_le_length lt.le, Function.update_of_ne lt.ne]
    have total := (hK.total h).mul_left (∏ m ∈ Finset.range h.length, K (h.take m) (y m))
    rw [mul_one] at total
    exact hasSum_le_of_sum_le total fun B =>
      (Finset.sum_le_sum fun b _ => parts b).trans
        (answer_bound hP.fibres (measurableSet_past hP.fibres h y) h B)

/-- The chain law holds at every shorter history. At the empty history the lower bound
is exact. At every other history equality follows from equality at its parent. -/
theorem atomic_past_mass (hK : CountableRows K) (hP : LooksRight K 0 P f) (h : List V)
    (le : h.length ≤ T) (y : ℕ → V) :
    P.real (Past T f h y) = ∏ m ∈ Finset.range h.length, K (h.take m) (y m) := by
  induction h using List.reverseRecOn with
  | nil => simp [past_nil]
  | append_singleton h a ih =>
    have total := (hK.total h).mul_left (∏ m ∈ Finset.range h.length, K (h.take m) (y m))
    rw [mul_one, ← ih (by simp at le; omega)] at total
    have parts (b : V) : P.real (Past T f h y) * K h b ≤
        P.real (Past T f h y ∩ {w | response f w h = b}) := by
      rw [past_split T f h y a b, ih (by simp at le; omega)]
      refine le_trans (le_of_eq ?_) (past_lower hK hP _ le _)
      rw [List.length_append, List.length_singleton, Finset.prod_range_succ,
        List.take_append_of_le_length le_rfl, List.take_length, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun m hm => ?_
      have lt := Finset.mem_range.mp hm
      rw [List.take_append_of_le_length lt.le, Function.update_of_ne lt.ne]
    have eq := exact_parts hP.fibres (measurableSet_past hP.fibres h y) total parts (y h.length)
    rw [past_split T f h y a, Function.update_eq_self, ih (by simp at le; omega)] at eq
    rw [eq, List.length_append, List.length_singleton, Finset.prod_range_succ,
      List.take_append_of_le_length le_rfl, List.take_length]
    congr 1
    exact Finset.prod_congr rfl fun m hm => by
      rw [List.take_append_of_le_length (Finset.mem_range.mp hm).le]

/-- The next answer is independent of the answers along its history. -/
theorem atomic_past_step (hK : CountableRows K) (hP : LooksRight K 0 P f) (lt : h.length < T)
    (y : ℕ → V) (b : V) :
    P.real (Past T f h y ∩ {w | response f w h = b}) = P.real (Past T f h y) * K h b := by
  rw [past_split T f h y default b, atomic_past_mass hK hP _ (by simp; omega),
    atomic_past_mass hK hP h lt.le,
    List.length_append, List.length_singleton, Finset.prod_range_succ,
    List.take_append_of_le_length le_rfl, List.take_length, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun m hm => ?_
  have lt := Finset.mem_range.mp hm
  rw [List.take_append_of_le_length lt.le, Function.update_of_ne lt.ne]

/-- A bound for all answers along a longer history gives the bound along the shorter one. -/
private theorem bound_shorter (hK : CountableRows K) (hP : LooksRight K 0 P f)
    (lt : h.length < T) {a : V} {c : ℝ} {S : Set (Fin T → Ω)} (hS : MeasurableSet S)
    (bound : ∀ y, c * P.real (Past T f (h ++ [a]) y) ≤ P.real (Past T f (h ++ [a]) y ∩ S))
    (y : ℕ → V) : c * P.real (Past T f h y) ≤ P.real (Past T f h y ∩ S) := by
  have past := measurableSet_past (T := T) hP.fibres h y
  have total := ((hK.total h).mul_left (P.real (Past T f h y))).mul_left c
  rw [mul_one] at total
  refine hasSum_le_of_sum_le total fun B =>
    le_trans (Finset.sum_le_sum fun b _ => ?_)
      (answer_bound hP.fibres (past.inter hS) h B)
  rw [← atomic_past_step hK hP lt, Set.inter_right_comm, past_split T f h y a b]
  exact bound _

private theorem bound_root (hK : CountableRows K) (hP : LooksRight K 0 P f)
    (le : h.length ≤ T) {c : ℝ} {S : Set (Fin T → Ω)} (hS : MeasurableSet S)
    (bound : ∀ y, c * P.real (Past T f h y) ≤ P.real (Past T f h y ∩ S)) :
    c ≤ P.real S := by
  induction h using List.reverseRecOn with
  | nil => simpa [past_nil] using bound fun _ => default
  | append_singleton h a ih =>
    have lt : h.length < T := by simp at le; omega
    exact ih lt.le (bound_shorter hK hP lt hS bound)

/-- The chain condition fixes every individual row, even on an arbitrary alphabet. -/
theorem atomic_answer_law (hK : CountableRows K) (hP : LooksRight K 0 P f) (lt : h.length < T)
    (b : V) : P.real {w | response f w h = b} = K h b := by
  have total : HasSum (K h) (P.real Set.univ) := by rw [probReal_univ]; exact hK.total h
  rw [← Set.univ_inter {w | response f w h = b}]
  refine exact_parts hP.fibres MeasurableSet.univ total (fun a => ?_) b
  rw [Set.univ_inter]
  refine bound_root hK hP lt.le (measurableSet_answer hP.fibres h a) fun y => ?_
  rw [atomic_past_step hK hP lt, mul_comm]

/-- Every single answer has the law of its row. -/
theorem answer_law [Countable V] (hK : CountableRows K) (hP : LooksRight K 0 P f)
    (lt : h.length < T) (b : V) :
    P.real {w | response f w h = b} = K h b :=
  atomic_answer_law hK hP lt b

/-! ### A policy -/

/-- **One policy.** For every positive loss there is an event on which play succeeds in the table
with the recorded answers filled in. Given any answers along the history, its chance is at least
the value minus the loss. The event is chosen before these answers are known. -/
theorem atomic_exists_policy (hK : CountableRows K) (hP : LooksRight K 0 P f) (n : ℕ) (h : List V)
    (k : ℕ) (len : h.length + n = T) {ε : ℝ} (pos : 0 < ε) :
    ∃ S : Set (Fin T → Ω), MeasurableSet S ∧
      (∀ w ∈ S, Play (pin s (response f w)) s g D n h k) ∧
      ∀ y, (bestChance K s g D n h k - ε) * P.real (Past T f h y) ≤
        P.real (Past T f h y ∩ S) := by
  classical
  induction n generalizing h k ε with
  | zero =>
    by_cases win : g h = true
    · refine ⟨Set.univ, MeasurableSet.univ, fun _ _ => win, fun y => ?_⟩
      rw [Set.inter_univ, bestChance, ite_eq_left win]
      nlinarith [measureReal_nonneg (μ := P) (s := Past T f h y)]
    · refine ⟨∅, MeasurableSet.empty, fun _ no => no.elim, fun y => ?_⟩
      rw [Set.inter_empty, measureReal_empty, bestChance, ite_eq_right win]
      nlinarith [measureReal_nonneg (μ := P) (s := Past T f h y)]
  | succ n ih =>
    obtain ⟨i, hi⟩ := next_step len
    have shorter (a : V) : (h ++ [a]).length + n = T := by simp; omega
    -- the value after the recorded token is reached by holding it
    have hold {v : ℝ} (eq : v = bestChance K s g D n (h ++ [s i]) k) :
        ∃ S : Set (Fin T → Ω), MeasurableSet S ∧
          (∀ w ∈ S, Play (pin s (response f w)) s g D (n + 1) h k) ∧
          ∀ y, (v - ε) * P.real (Past T f h y) ≤ P.real (Past T f h y ∩ S) := by
      obtain ⟨S, hS, wins, bound⟩ := ih (h ++ [s i]) k (shorter _) pos
      exact ⟨S, hS, fun w hw => ⟨i, hi, Or.inl (wins w hw)⟩,
        bound_shorter hK hP (hi.trans_lt i.isLt) hS (eq ▸ bound)⟩
    rcases branch_attains (K := K) (s := s) (g := g) (D := D) (n := n) (k := k) hi
      (half_pos pos) with eq | ⟨mem, paid, a, close⟩ | eq
    · exact hold eq
    · obtain ⟨S, hS, wins, bound⟩ := ih (h ++ [a]) (k - 1) (shorter _) (half_pos pos)
      refine ⟨S, hS, fun w hw => ⟨i, hi, Or.inr (Or.inl ⟨mem, paid, a, wins w hw⟩)⟩, fun y => ?_⟩
      refine le_trans ?_ (bound_shorter hK hP (hi.trans_lt i.isLt) hS bound y)
      exact mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg
    · by_cases fact : h = before [] s i
      · exact hold (eq.trans (tsum_pinnedRow_fact fact _))
      choose S hS wins bound using fun b => ih (h ++ [b]) k (shorter b) pos
      let next : Set (Fin T → Ω) :=
        ⋃ b ∈ Function.support (K h), {w | response f w h = b} ∩ S b
      have hnext : MeasurableSet next :=
        MeasurableSet.biUnion (hK.summable h).countable_support fun b _ =>
          (measurableSet_answer hP.fibres h b).inter (hS b)
      refine ⟨next, hnext, fun w hw => ?_, fun y => ?_⟩
      · obtain ⟨b, _, answer, inside⟩ := Set.mem_iUnion₂.mp hw
        refine ⟨i, hi, Or.inr (Or.inr ?_)⟩
        change Play (pin s (response f w)) s g D n (h ++ [pin s (response f w) h]) k
        rw [pin_off _ hi fact, show response f w h = b from answer]
        exact wins b w inside
      · have past := measurableSet_past (T := T) hP.fibres h y
        rw [eq, pinnedRow_of_ne fact]
        have left : HasSum (fun b => (bestChance K s g D n (h ++ [b]) k - ε) *
            P.real (Past T f h y ∩ {w | response f w h = b}))
            ((∑' b, K h b * bestChance K s g D n (h ++ [b]) k - ε) *
              P.real (Past T f h y)) := by
          have main := ((summable_children hK s g D n h k).hasSum.sub
            ((hK.total h).mul_left ε)).mul_right (P.real (Past T f h y))
          rw [mul_one] at main
          refine main.congr_fun fun b => ?_
          rw [atomic_past_step hK hP (hi.trans_lt i.isLt)]
          ring
        refine hasSum_le_of_sum_le left fun B =>
          le_trans (Finset.sum_le_sum fun b _ => ?_)
            (answer_bound hP.fibres (past.inter hnext) h B)
        by_cases used : b ∈ Function.support (K h)
        · have sub : Past T f h y ∩ {w | response f w h = b} ∩ S b ⊆
              Past T f h y ∩ next ∩ {w | response f w h = b} := by
            rintro w ⟨⟨old, answer⟩, inside⟩
            exact ⟨⟨old, Set.mem_iUnion₂.mpr ⟨b, used, answer, inside⟩⟩, answer⟩
          refine le_trans ?_ (measureReal_mono sub)
          rw [past_split T f h y b b]
          exact bound b _
        · rw [atomic_past_step hK hP (hi.trans_lt i.isLt),
            not_not.mp (mt Function.mem_support.mpr used), mul_zero, mul_zero]
          exact measureReal_nonneg

/-- **An upper bound for every sampler.** The recorded run together with the absence of a passing
subset within the budget has mass at most one minus the value. -/
theorem atomic_chain_failure_le (hK : CountableRows K) (hP : LooksRight K 0 P f)
    (fail : g (List.ofFn s) = false) (D : Finset (Fin T)) (k : ℕ) :
    P.real ({w | rollout f [] T w = s} ∩ {w | ¬ Within g D k (response f w)}) ≤
      1 - bestChance K s g D T [] k := by
  refine le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨S, hS, wins, bound⟩ :=
    atomic_exists_policy (s := s) (g := g) (D := D) hK hP T [] k
    (Nat.zero_add T) pos
  have mass := bound fun _ => default
  rw [past_nil, Set.univ_inter, probReal_univ, mul_one] at mass
  have sub : {w | rollout f [] T w = s} ∩ {w | ¬ Within g D k (response f w)} ⊆ Sᶜ := by
    rintro w ⟨run, none⟩ inside
    have play := wins w inside
    rw [pin_of_run run] at play
    exact none ((play_of_run run fail D k).mp play)
  have compl := measureReal_mono (μ := P) sub
  rw [probReal_compl_eq_one_sub hS] at compl
  linarith

/-! ### Legal tables -/

/-- Given the run, almost every table of answers is legal. It repeats the recorded answers and
never gives a token of probability zero. -/
theorem chain_legal [Countable V] (hK : CountableRows K) (hP : LooksRight K 0 P f) (s : Fin T → V) :
    ∀ᵐ w ∂ProbabilityTheory.cond P {w | rollout f [] T w = s}, Legal K s (response f w) := by
  classical
  have supported : ∀ᵐ w ∂P, ∀ h : List V, h.length < T → 0 < K h (response f w h) := by
    refine ae_all_iff.mpr fun h => ae_all_iff.mpr fun lt => ?_
    have answers : ∀ᵐ w ∂P, ∀ b, response f w h = b → 0 < K h b := by
      refine ae_all_iff.mpr fun b => ?_
      by_cases pos : 0 < K h b
      · exact Filter.Eventually.of_forall fun _ _ => pos
      have zero : P {w : Fin T → Ω | response f w h = b} = 0 := by
        refine (measureReal_eq_zero_iff (measure_ne_top _ _)).mp ?_
        rw [answer_law hK hP lt]
        exact le_antisymm (not_lt.mp pos) (hK.nonneg h b)
      rw [ae_iff]
      exact measure_mono_null (fun w no => by_contra fun ne => no fun eq => (ne eq).elim) zero
    exact answers.mono fun w all => all _ rfl
  have meas := measurableFibres_rollout f hP.fibres [] T s
  rw [ae_iff, ProbabilityTheory.cond_apply meas]
  suffices P ({w | rollout f [] T w = s} ∩ {w | ¬ Legal K s (response f w)}) = 0 by
    rw [this, mul_zero]
  refine measure_mono_null ?_ (ae_iff.mp supported)
  rintro w ⟨run, bad⟩ good
  have base := legal_of_run run
  exact bad ⟨fun h lt => ⟨good h lt, (base.1 h lt).2⟩, base.2⟩

end WhichStep.Joint
