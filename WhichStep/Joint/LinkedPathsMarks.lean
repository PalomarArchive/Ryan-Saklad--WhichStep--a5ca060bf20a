module

public import WhichStep.Joint.LinkedPathsStatement
public import WhichStep.Joint.LinkedPathsTables
public import WhichStep.Joint.Paths

/-! # The two marks are sharp in every subtree

Let the recorded answers below a history `h` all be given, and let no transcript through `h`
satisfy the question (`Fails`). This happens exactly if the answer at `h` agrees with the run and
the same is true below every token. So it is the event that something holds in all subtrees at once,
and its chance lies between `m_h - v(h, z)` and `m_h - ℓ(h, z)` (`fails_mass`). Both ends occur for
a law with the chain condition (`exists_lower`, `exists_upper`): the subtrees below different
tokens can be coupled freely.
-/

@[expose] public section

namespace WhichStep.Joint.Linked

open Basic.Sequence Basic.Probability
open Replay (length_before_nil)

variable {V : Type} {T : ℕ} {K : TokenKernel V} {s : Fin T → V} {h : List V}

/-! ### The masses of the recorded answers -/

/-- The history before a step of the run is a beginning of the run. -/
theorem recorded_prefix (s : Fin T → V) (i : Fin T) : before [] s i <+: List.ofFn s := by
  simpa [before] using List.take_prefix i.val (List.ofFn s)

/-- A history on the recorded path is the beginning of the run before some step. -/
theorem eq_before_of_prefix (short : h.length < T) (on : h <+: List.ofFn s) :
    h = before [] s ⟨h.length, short⟩ := by
  simpa [before] using List.prefix_iff_eq_take.mp on

/-- Only the recorded token continues the recorded path. -/
theorem recorded_child (s : Fin T → V) (i : Fin T) (a : V) :
    before [] s i ++ [a] <+: List.ofFn s ↔ a = s i := by
  rw [List.prefix_iff_eq_take, List.length_append, length_before_nil, List.length_singleton,
    take_succ, List.append_singleton_inj]
  exact ⟨fun e => e.2, fun e => ⟨rfl, e⟩⟩

/-- On the recorded path only the recorded token agrees with the run. -/
theorem agreeing_recorded (s : Fin T → V) (i : Fin T) : agreeing s (before [] s i) = {s i} := by
  ext b
  refine ⟨fun hb => hb i rfl, ?_⟩
  rintro rfl j e
  have len := congrArg List.length e
  rw [length_before_nil, length_before_nil] at len
  exact congrArg s (Fin.ext len)

/-- Off the recorded path no recorded answer is left. -/
theorem recordMass_off (off : ¬ h <+: List.ofFn s) : recordMass K s h = 1 := by
  simp [recordMass, off]

/-- At a complete transcript no recorded answer is left. -/
theorem recordMass_leaf (len : h.length = T) : recordMass K s h = 1 := by
  have none : (Finset.univ.filter fun j : Fin T => h.length ≤ j.val) = ∅ := by
    ext j
    have := j.isLt
    simp
    omega
  simp [recordMass, none]

/-- One recorded answer splits off. -/
theorem recordMass_step (K : TokenKernel V) (s : Fin T → V) (i : Fin T) :
    recordMass K s (before [] s i) =
      K (before [] s i) (s i) * recordMass K s (before [] s i ++ [s i]) := by
  have more : (Finset.univ.filter fun j : Fin T => i.val ≤ j.val) =
      insert i (Finset.univ.filter fun j : Fin T => i.val + 1 ≤ j.val) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have new : i ∉ Finset.univ.filter fun j : Fin T => i.val + 1 ≤ j.val := by simp
  simp only [recordMass, recorded_prefix, (recorded_child s i (s i)).mpr rfl, ite_true,
    length_before_nil, List.length_append, List.length_singleton]
  rw [more, Finset.prod_insert new]

/-- The mass at the root is the product of all recorded probabilities. -/
theorem recordMass_nil (K : TokenKernel V) (s : Fin T → V) :
    recordMass K s [] = ∏ i, K (before [] s i) (s i) := by
  simp [recordMass]

/-- All masses are positive if the run has positive probability. -/
theorem recordMass_pos (hs : Observed K s) (h : List V) : 0 < recordMass K s h := by
  unfold recordMass
  split
  · exact Finset.prod_pos fun j _ => hs j
  · exact one_pos

variable [Fintype V]

/-- All masses are at most one. -/
theorem recordMass_le_one (hK : IsRowStochastic K) (s : Fin T → V) (h : List V) :
    recordMass K s h ≤ 1 := by
  unfold recordMass
  split
  · exact Finset.prod_le_one₀ (fun j _ => hK.nonneg _ _) fun j _ => (hK _).le_one _
  · exact le_rfl

variable [Inhabited V]

/-- On the recorded path only the recorded child has a mass below one. -/
theorem leastChild_recorded (hK : IsRowStochastic K) (s : Fin T → V) (i : Fin T) :
    leastChild K s (before [] s i) = recordMass K s (before [] s i ++ [s i]) := by
  refine le_antisymm (ciInf_le (Set.finite_range _).bddBelow (s i)) (le_ciInf fun a => ?_)
  by_cases ha : a = s i
  · rw [ha]
  · rw [recordMass_off (mt (recorded_child s i a).mp ha)]
    exact recordMass_le_one hK _ _

omit [Fintype V] in
/-- Off the recorded path all children have mass one. -/
theorem leastChild_off (off : ¬ h <+: List.ofFn s) : leastChild K s h = 1 := by
  have one (a : V) : recordMass K s (h ++ [a]) = 1 :=
    recordMass_off fun on => off ((List.prefix_append h [a]).trans on)
  simp [leastChild, one]

/-- At most one child has a mass below one. -/
theorem leastChild_sub_one (hK : IsRowStochastic K) (s : Fin T → V) (short : h.length < T) :
    leastChild K s h - 1 = ∑ a, (recordMass K s (h ++ [a]) - 1) := by
  classical
  by_cases on : h <+: List.ofFn s
  · rw [eq_before_of_prefix short on, leastChild_recorded hK, Finset.sum_eq_single (s _)]
    · intro a _ ne
      rw [recordMass_off (mt (recorded_child s _ a).mp ne), sub_self]
    · simp
  · have one (a : V) : recordMass K s (h ++ [a]) = 1 :=
      recordMass_off fun on' => on ((List.prefix_append h [a]).trans on')
    simp [leastChild_off on, one]

open Classical in
/-- The recorded answers below `h` are given if the answer at `h` agrees with the run and all
recorded answers below its children are given. -/
theorem recordMass_eq_sum (hK : IsRowStochastic K) (s : Fin T → V) (short : h.length < T) :
    recordMass K s h = ∑ b with b ∈ agreeing s h, K h b * leastChild K s h := by
  by_cases on : h <+: List.ofFn s
  · rw [eq_before_of_prefix short on, leastChild_recorded hK, recordMass_step, agreeing_recorded]
    simp [Finset.sum_filter]
  · have all : agreeing s h = Set.univ :=
      Set.eq_univ_of_forall fun b i e => (on (e ▸ recorded_prefix s i)).elim
    rw [recordMass_off on, leastChild_off on, all]
    simp [hK.sum_eq_one]

/-! ### The failing event -/

/-- All recorded answers at `h` and below it are given, and no transcript through `h` satisfies the
question. The table lists the answers in the subtree of `h`, and `z` the answers before `h`. -/
def Fails (s : Fin T → V) (Q : (Fin T → V) → (Fin T → V) → Prop) :
    (n : ℕ) → List V → List V → Set (Table V n)
  | 0, h, z => {_t | ¬ Q (string h) (string z)}
  | n + 1, h, z => {t | t.1 ∈ agreeing s h ∧ ∀ a, t.2 a ∈ Fails s Q n (h ++ [a]) (z ++ [t.1])}

variable [DecidableEq V] {Q : (Fin T → V) → (Fin T → V) → Prop} {n : ℕ} {κ : ℝ}

open Classical in
/-- The failing event asks for one thing in every subtree. -/
theorem fails_succ (M : Table V (n + 1) → ℝ) (h z : List V) :
    eventMass M (Fails s Q (n + 1) h z) = ∑ b with b ∈ agreeing s h,
      eventMass (fun c => M (node b c)) {c | ∀ a, c a ∈ Fails s Q n (h ++ [a]) (z ++ [b])} := by
  rw [eventMass_node, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : b ∈ agreeing s h
  · simp only [hb, ite_true]
    congr 1
    ext c
    exact and_iff_right hb
  · simp only [hb, ite_false]
    rw [← eventMass_empty (fun c => M (node b c))]
    congr 1
    ext c
    exact iff_of_false (fun yes => hb yes.1) id

/-- At a complete transcript the mass of the failing event is known. -/
theorem fails_zero (hK : IsRowStochastic K) {M : Table V 0 → ℝ} (len : h.length = T)
    (hM : Chained K h κ M) (z : List V) :
    eventMass M (Fails s Q 0 h z) = κ * (recordMass K s h - lower K s Q 0 h z) := by
  classical
  have total := hM.total hK
  rw [Fintype.sum_unique] at total
  rw [recordMass_leaf len, lower, eventMass_def, Fintype.sum_unique, total]
  by_cases yes : Q (string h) (string z) <;> simp [Fails, yes]

/-- **Both marks are bounds.** Take any law of the answers in the subtree of `h` that has total mass
`κ` and obeys the chain condition. The failing event has at least the mass `κ (m_h - v(h, z))` and
at most the mass `κ (m_h - ℓ(h, z))`. -/
theorem fails_mass (hK : IsRowStochastic K) (n : ℕ) {h : List V} (z : List V) {κ : ℝ}
    {M : Table V n → ℝ} (len : h.length + n = T) (κ0 : 0 ≤ κ) (hM : Chained K h κ M) :
    κ * (recordMass K s h - upper K s Q n h z) ≤ eventMass M (Fails s Q n h z) ∧
      eventMass M (Fails s Q n h z) ≤ κ * (recordMass K s h - lower K s Q n h z) := by
  classical
  induction n generalizing h z κ with
  | zero =>
    have eq := fails_zero (Q := Q) (s := s) hK len hM z
    exact ⟨eq.ge, eq.le⟩
  | succ n ih =>
    have short : h.length < T := by omega
    -- the mass that is left after the answer `b` at the root
    let k (b : V) : ℝ := κ * K h b
    have k0 (b : V) : 0 ≤ k b := mul_nonneg κ0 (hK.nonneg h b)
    let box (b a : V) : Set (V → Table V n) := {c | c a ∈ Fails s Q n (h ++ [a]) (z ++ [b])}
    let all (b : V) : Set (V → Table V n) := {c | ∀ a, c a ∈ Fails s Q n (h ++ [a]) (z ++ [b])}
    have child (b a : V) :
        k b * (recordMass K s (h ++ [a]) - upper K s Q n (h ++ [a]) (z ++ [b])) ≤
            eventMass (fun c => M (node b c)) (box b a) ∧
          eventMass (fun c => M (node b c)) (box b a) ≤
            k b * (recordMass K s (h ++ [a]) - lower K s Q n (h ++ [a]) (z ++ [b])) := by
      have key := ih (h := h ++ [a]) (z ++ [b]) (by simp; omega) (k0 b) (hM.child a b)
      rwa [eventMass_pushMass] at key
    have total (b : V) : ∑ c, M (node b c) = k b := by
      have := (hM.child default b).total hK
      rwa [pushMass_sum] at this
    have pos (b : V) (c : V → Table V n) : 0 ≤ M (node b c) := hM.nonneg _
    have least (b : V) : k b * (leastChild K s h -
        min (leastChild K s h) (∑ a, upper K s Q n (h ++ [a]) (z ++ [b]))) ≤
          eventMass (fun c => M (node b c)) (all b) := by
      have cover : (all b)ᶜ = ⋃ a, (box b a)ᶜ := by
        ext c
        simp [all, box]
      have union := eventMass_iUnion_le (pos b) fun a => (box b a)ᶜ
      have split := eventMass_add_compl (fun c => M (node b c)) (all b)
      rw [← cover] at union
      rw [total] at split
      have each (a : V) : eventMass (fun c => M (node b c)) (box b a)ᶜ ≤
          k b * (1 - recordMass K s (h ++ [a]) + upper K s Q n (h ++ [a]) (z ++ [b])) := by
        have parts := eventMass_add_compl (fun c => M (node b c)) (box b a)
        rw [total] at parts
        have := (child b a).1
        linarith
      have sum := union.trans (Finset.sum_le_sum fun a _ => each a)
      rw [← Finset.mul_sum, Finset.sum_add_distrib] at sum
      have turn : ∑ a, (1 - recordMass K s (h ++ [a])) = 1 - leastChild K s h := by
        have := leastChild_sub_one hK s short
        rw [← neg_sub, this, ← Finset.sum_neg_distrib]
        simp
      rw [turn] at sum
      rcases le_total (leastChild K s h) (∑ a, upper K s Q n (h ++ [a]) (z ++ [b])) with le | le
      · rw [min_eq_left le, sub_self, mul_zero]
        exact eventMass_nonneg (pos b) _
      · rw [min_eq_right le]
        linarith
    have most (b : V) : eventMass (fun c => M (node b c)) (all b) ≤ k b *
        ⨅ a, (recordMass K s (h ++ [a]) - lower K s Q n (h ++ [a]) (z ++ [b])) := by
      obtain ⟨a, ha⟩ := exists_eq_ciInf_of_finite
        (f := fun a => recordMass K s (h ++ [a]) - lower K s Q n (h ++ [a]) (z ++ [b]))
      rw [← ha]
      have sub : all b ⊆ box b a := fun c hc => (show ∀ a, c a ∈ Fails s Q n _ _ from hc) a
      exact (eventMass_mono (pos b) sub).trans (child b a).2
    rw [fails_succ, recordMass_eq_sum hK s short, upper, lower, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine ⟨Finset.sum_le_sum fun b _ => ?_, Finset.sum_le_sum fun b _ => ?_⟩
    · refine le_of_eq_of_le ?_ (least b)
      simp only [k]
      ring
    · refine (most b).trans_eq ?_
      simp only [k]
      ring

/-! ### Both marks occur -/

theorem Chained.isProbVec (hK : IsRowStochastic K) {M : Table V n → ℝ} (hM : Chained K h 1 M) :
    IsProbVec M := ⟨hM.nonneg, hM.total hK⟩

open Classical in
/-- Join joint laws of the subtrees. If the chance that all subtrees fail is `β b` after the answer
`b`, then the failing event has the average of these chances over the answers in `A_h`. -/
theorem exists_join (hK : IsRowStochastic K) {z : List V} {M : V → V → Table V n → ℝ}
    (hM : ∀ b a, Chained K (h ++ [a]) 1 (M b a)) {β : V → ℝ}
    (hJ : ∀ b, ∃ J ∈ Basic.Compatibility.tablePolytope (M b),
      eventMass J {c | ∀ a, c a ∈ Fails s Q n (h ++ [a]) (z ++ [b])} = β b) :
    ∃ N : Table V (n + 1) → ℝ, Chained K h 1 N ∧
      eventMass N (Fails s Q (n + 1) h z) = ∑ b with b ∈ agreeing s h, K h b * β b := by
  choose J hJ mass using hJ
  refine ⟨fun t => K h t.1 * J t.1 t.2, Chained.join hK (fun b => (hJ b).1) fun b a => ?_, ?_⟩
  · rw [show pushMass (fun c : V → Table V n => c a) (J b) = M b a from funext ((hJ b).2.2 a)]
    exact hM b a
  · rw [fails_succ]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mass b, ← eventMass_mul]
    rfl

/-- The lower mark occurs: some law with the chain condition gives the failing event the mass
`m_h - ℓ(h, z)`. -/
theorem exists_lower (hK : IsRowStochastic K) (n : ℕ) {h : List V} (z : List V)
    (len : h.length + n = T) :
    ∃ M : Table V n → ℝ, Chained K h 1 M ∧
      eventMass M (Fails s Q n h z) = recordMass K s h - lower K s Q n h z := by
  classical
  induction n generalizing h z with
  | zero =>
    have hM : Chained K h 1 (fun _ : Table V 0 => (1 : ℝ)) := by
      refine ⟨fun _ => zero_le_one, fun x y => ?_⟩
      have all (t : Table V 0) : along t x = y := Subsingleton.elim _ _
      simp [eventMass_def, all]
    exact ⟨_, hM, by simpa using fails_zero hK len hM z⟩
  | succ n ih =>
    have short : h.length < T := by omega
    choose M hM mass using fun b a => ih (h := h ++ [a]) (z ++ [b]) (by simp; omega)
    obtain ⟨N, hN, eq⟩ := exists_join (s := s) (Q := Q) (h := h) (z := z) hK hM fun b =>
      exists_coupling_min (fun a => (hM b a).isProbVec hK) fun a =>
        Fails s Q n (h ++ [a]) (z ++ [b])
    refine ⟨N, hN, eq.trans ?_⟩
    rw [recordMass_eq_sum hK s short, lower, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [mass]
    ring

/-- The upper mark occurs: some law with the chain condition gives the failing event the mass
`m_h - v(h, z)`. -/
theorem exists_upper (hK : IsRowStochastic K) (n : ℕ) {h : List V} (z : List V)
    (len : h.length + n = T) :
    ∃ M : Table V n → ℝ, Chained K h 1 M ∧
      eventMass M (Fails s Q n h z) = recordMass K s h - upper K s Q n h z := by
  classical
  induction n generalizing h z with
  | zero => exact exists_lower hK 0 z len
  | succ n ih =>
    have short : h.length < T := by omega
    choose M hM mass using fun b a => ih (h := h ++ [a]) (z ++ [b]) (by simp; omega)
    obtain ⟨N, hN, eq⟩ := exists_join (s := s) (Q := Q) (h := h) (z := z) hK hM fun b =>
      exists_coupling_max (fun a => (hM b a).isProbVec hK) fun a =>
        Fails s Q n (h ++ [a]) (z ++ [b])
    refine ⟨N, hN, eq.trans ?_⟩
    rw [recordMass_eq_sum hK s short, upper, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have turn : 1 - ∑ a, (1 - (recordMass K s (h ++ [a]) - upper K s Q n (h ++ [a]) (z ++ [b]))) =
        leastChild K s h - ∑ a, upper K s Q n (h ++ [a]) (z ++ [b]) := by
      have key := leastChild_sub_one hK s short
      have split : ∑ a, (1 - (recordMass K s (h ++ [a]) - upper K s Q n (h ++ [a]) (z ++ [b]))) =
          -∑ a, (recordMass K s (h ++ [a]) - 1) + ∑ a, upper K s Q n (h ++ [a]) (z ++ [b]) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [split, ← key]
      ring
    simp only [mass, turn]
    rcases le_total (leastChild K s h) (∑ a, upper K s Q n (h ++ [a]) (z ++ [b])) with le | le
    · rw [min_eq_left le, max_eq_left (by linarith)]
      ring
    · rw [min_eq_right le, max_eq_right (by linarith)]
      ring

end WhichStep.Joint.Linked
