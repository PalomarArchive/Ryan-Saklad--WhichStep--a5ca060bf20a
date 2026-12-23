module

public import WhichStep.Parents.ParentBisection

/-! # Random probes from one endpoint

A unit has shown that some setting `z` has the label `a`. A probe flips a random set of unknown
inputs of `z` on the same unit. If the label changes, bisection finds a new parent among the flipped
inputs. If exactly one unknown parent is flipped and it is sensitive at `z`, then the label changes
and bisection finds this parent (`probeAll_finds`). A random set that contains every input with
probability `1/r` isolates a given one of at most `r` parents with probability at least `1/(e r)`
(`isolate_mass`). So `L` probes miss it with probability at most `(1 - 1/(e r)) ^ L`
(`isolate_fail_le`).
-/

@[expose] public section

namespace WhichStep.Parents

open Finset Basic.Probability Basic.Sequence

/-! ### What a search does on one unit -/

section Grows

variable {I Y : Type*} {f : (I → Bool) → Y} {r b n : ℕ} {R : Finset I}

/-- The behaviour of a search tree on a unit with the table `f` when `R` is known. It keeps the
known parents, returns at most `r` inputs and adds only inputs that are pivotal on this unit. It
makes at most `n` reads and at most `b` more for each new input. -/
structure Grows (f : (I → Bool) → Y) (r b n : ℕ) (R : Finset I)
    (t : QueryTree (I → Bool) Y (Finset I)) : Prop where
  subset : R ⊆ t.run f
  card_le : #(t.run f) ≤ r
  pivotal : ∀ i ∈ t.run f, i ∉ R → Pivotal f i
  depth_le : t.depth f ≤ n + b * (#(t.run f) - #R)

theorem grows_done (size : #R ≤ r) : Grows f r b 0 R (.done R) :=
  ⟨Subset.rfl, size, fun _ h h' => absurd h h', by simp [QueryTree.depth]⟩

theorem Grows.mono {t : QueryTree (I → Bool) Y (Finset I)} {b' n' : ℕ} (h : Grows f r b n R t)
    (hb : b ≤ b') (hn : n ≤ n') : Grows f r b' n' R t :=
  ⟨h.subset, h.card_le, h.pivotal,
    h.depth_le.trans (Nat.add_le_add hn (Nat.mul_le_mul_right _ hb))⟩

theorem Grows.ask {q : I → Bool} {next : Y → QueryTree (I → Bool) Y (Finset I)}
    (h : Grows f r b n R (next (f q))) : Grows f r b (n + 1) R (.ask q next) := by
  refine ⟨h.subset, h.card_le, h.pivotal, ?_⟩
  have := h.depth_le
  simp only [QueryTree.depth, QueryTree.queries_ask, List.length_cons, QueryTree.run_ask] at this ⊢
  omega

theorem Grows.bind {m : ℕ} {t : QueryTree (I → Bool) Y (Finset I)}
    {g : Finset I → QueryTree (I → Bool) Y (Finset I)} (h : Grows f r b n R t)
    (h' : Grows f r b m (t.run f) (g (t.run f))) : Grows f r b (n + m) R (t.bind g) := by
  have le := card_le_card h.subset
  have le' := card_le_card h'.subset
  constructor
  · rw [QueryTree.run_bind]
    exact h.subset.trans h'.subset
  · rw [QueryTree.run_bind]
    exact h'.card_le
  · intro i hi new
    rw [QueryTree.run_bind] at hi
    by_cases old : i ∈ t.run f
    · exact h.pivotal i old new
    · exact h'.pivotal i hi old
  · rw [QueryTree.run_bind, QueryTree.depth_bind]
    refine (Nat.add_le_add h.depth_le h'.depth_le).trans (le_of_eq ?_)
    zify [le, le', le.trans le']
    ring

/-- A search that finds a new parent can charge its first reads to this parent. -/
theorem Grows.charge {t : QueryTree (I → Bool) Y (Finset I)} (h : Grows f r b n R t)
    (new : #R < #(t.run f)) : Grows f r (n + b) 0 R t := by
  refine ⟨h.subset, h.card_le, h.pivotal, h.depth_le.trans ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, #(t.run f) - #R = k + 1 := ⟨#(t.run f) - #R - 1, by omega⟩
  rw [hk]
  nlinarith [Nat.zero_le (n * k)]

/-- A search returns only true parents if the known ones are true parents. -/
theorem Grows.sound [Fintype I] [DecidableEq I] {t : QueryTree (I → Bool) Y (Finset I)}
    {S : Finset I} (h : Grows f r b n R t) (dep : DependsOn f (S : Set I)) (known : R ⊆ S) :
    t.run f ⊆ S := fun i hi => by
  by_cases old : i ∈ R
  · exact known old
  · exact (dependsOn_iff_pivotal f S).mp dep i (h.pivotal i hi old)

variable [DecidableEq I] [DecidableEq Y]

/-- Bisection finds one new parent and pays for it. -/
theorem grows_locate {a : Y} {M : Finset I} {x y : I → Bool} (small : #M ≤ 2 ^ b)
    (diff : ∀ i, i ∉ M → x i = y i) (left : f x = a) (right : f y ≠ a) (new : Disjoint M R)
    (room : #R < r) :
    Grows f r b 0 R (locate R a b M x y) ∧
      ∃ i ∈ M, Pivotal f i ∧ (locate R a b M x y).run f = insert i R := by
  obtain ⟨i, hi, piv, out⟩ := locate_correct R small diff left right
  have fresh : i ∉ R := disjoint_left.mp new hi
  refine ⟨⟨?_, ?_, ?_, ?_⟩, i, hi, piv, out⟩
  · rw [out]
    exact subset_insert _ _
  · rw [out, card_insert_of_notMem fresh]
    exact room
  · intro j hj old
    rw [out] at hj
    rcases mem_insert.mp hj with rfl | hj
    · exact piv
    · exact absurd hj old
  · rw [out, card_insert_of_notMem fresh]
    have := locate_depth R a b M x y f
    simpa using this

end Grows

/-! ### Probes -/

section Probes

variable {I Y : Type*} [DecidableEq I]

/-- Flip the bits in `D`. -/
def flipOn (D : Finset I) (z : I → Bool) : I → Bool := D.piecewise (fun i => !z i) z

variable [DecidableEq Y]

/-- One probe from the setting `z` with the label `a`. Flip the unknown inputs in `D` and read the
result. If the label changes, bisect. A probe without unknown inputs is skipped. -/
noncomputable def probe (b : ℕ) (a : Y) (z : I → Bool) (D R : Finset I) :
    QueryTree (I → Bool) Y (Finset I) :=
  if D \ R = ∅ then .done R else
    .ask (flipOn (D \ R) z) fun c =>
      if c = a then .done R else locate R a b (D \ R) z (flipOn (D \ R) z)

/-- Several probes from the same setting, one after the other. They stop when `r` parents are
known. -/
noncomputable def probeAll (r b : ℕ) (a : Y) (z : I → Bool) :
    List (Finset I) → Finset I → QueryTree (I → Bool) Y (Finset I)
  | [], R => .done R
  | D :: Ds, R => if r ≤ #R then .done R else (probe b a z D R).bind (probeAll r b a z Ds)

variable [Fintype I] {f : (I → Bool) → Y} {r b : ℕ} {a : Y} {z : I → Bool} {R : Finset I}

theorem grows_probe (bits : Fintype.card I ≤ 2 ^ b) (label : f z = a) (D : Finset I)
    (room : #R < r) : Grows f r b 1 R (probe b a z D R) := by
  unfold probe
  split_ifs with none
  · exact (grows_done room.le).mono le_rfl zero_le_one
  · refine Grows.ask (n := 0) ?_
    split_ifs with same
    · exact grows_done room.le
    · exact (grows_locate ((card_le_univ _).trans bits)
        (fun i hi => (piecewise_eq_of_notMem _ _ _ hi).symm) label same sdiff_disjoint room).1

theorem grows_probeAll (bits : Fintype.card I ≤ 2 ^ b) (label : f z = a) (Ds : List (Finset I))
    (size : #R ≤ r) : Grows f r b Ds.length R (probeAll r b a z Ds R) := by
  induction Ds generalizing R with
  | nil => exact grows_done size
  | cons D Ds ih =>
    rw [probeAll]
    split_ifs with full
    · exact (grows_done size).mono le_rfl (Nat.zero_le _)
    · have h := grows_probe bits label D (not_le.mp full)
      rw [List.length_cons, add_comm]
      exact h.bind (ih h.card_le)

/-- **An isolated parent is found.** Let the table depend only on `S` with `|S| ≤ r`, and let the
parent `i` be sensitive at `z`. If one of the probes contains `i` and no other parent outside `R₀`,
then `i` is known at the end. Here `R₀` is a set of parents that are known before the probes. -/
theorem probeAll_finds {S R₀ : Finset I} (bits : Fintype.card I ≤ 2 ^ b) (label : f z = a)
    (dep : DependsOn f (S : Set I)) (size : #S ≤ r) {i : I} (parent : i ∈ S)
    (sens : f (Function.update z i (!z i)) ≠ a) {Ds : List (Finset I)}
    (alone : ∃ D ∈ Ds, D ∩ (S \ R₀) = {i}) (old : R₀ ⊆ R) (known : R ⊆ S) :
    i ∈ (probeAll r b a z Ds R).run f := by
  induction Ds generalizing R with
  | nil => simp at alone
  | cons D Ds ih =>
    by_cases hi : i ∈ R
    · exact (grows_probeAll bits label (D :: Ds) ((card_le_card known).trans size)).subset hi
    have room : #R < r :=
      (card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨known, fun e => hi (e ▸ parent)⟩)).trans_le size
    have h := grows_probe (f := f) bits label D room
    have sub := h.sound dep known
    rw [probeAll, ite_eq_right (not_le.mpr room), QueryTree.run_bind]
    obtain ⟨E, hE, iso⟩ := alone
    rcases List.mem_cons.mp hE with rfl | hE
    · refine (grows_probeAll bits label Ds h.card_le).subset ?_
      have only (j : I) (hj : j ∈ S) (new : j ∈ E \ R) : j = i := by
        obtain ⟨inE, notR⟩ := mem_sdiff.mp new
        have : j ∈ E ∩ (S \ R₀) :=
          mem_inter.mpr ⟨inE, mem_sdiff.mpr ⟨hj, fun h => notR (old h)⟩⟩
        rw [iso] at this
        exact mem_singleton.mp this
      have mem : i ∈ E \ R := by
        have : i ∈ E ∩ (S \ R₀) := by rw [iso]; exact mem_singleton_self i
        exact mem_sdiff.mpr ⟨(mem_inter.mp this).1, hi⟩
      have change : f (flipOn (E \ R) z) ≠ a := by
        have : f (flipOn (E \ R) z) = f (Function.update z i (!z i)) := by
          refine dep fun j hj => ?_
          by_cases e : j = i
          · subst e
            simp [flipOn, mem]
          · rw [Function.update_of_ne e, flipOn,
              piecewise_eq_of_notMem _ _ _ fun new => e (only j hj new)]
        rwa [this]
      have ne : E \ R ≠ ∅ := ne_empty_of_mem mem
      obtain ⟨-, j, hj, piv, out⟩ := grows_locate (R := R) (y := flipOn (E \ R) z)
        ((card_le_univ (E \ R)).trans bits)
        (fun j hj => (piecewise_eq_of_notMem _ _ _ hj).symm) label change sdiff_disjoint room
      rw [probe, ite_eq_right ne, QueryTree.run_ask, ite_eq_right change, out,
        only j ((dependsOn_iff_pivotal f S).mp dep j piv) hj]
      exact mem_insert_self _ _
    · exact ih ⟨E, hE, iso⟩ (old.trans h.subset) sub

end Probes

/-! ### The chance to isolate a parent -/

section Isolation

variable {I : Type*} [Fintype I]

/-- The inputs that a string of marks selects. -/
def chosen (D : I → Bool) : Finset I := univ.filter fun i => D i = true

/-- The law of a random set that contains every input independently with probability `1 / r`. -/
noncomputable def probeLaw (I : Type*) [Fintype I] (r : ℕ) : (I → Bool) → ℝ :=
  tensor fun _ => bernoulliVec (1 / (r : ℝ))

variable [DecidableEq I]

theorem isProbVec_probeLaw (r : ℕ) : IsProbVec (probeLaw I r) :=
  isProbVec_tensor fun _ => isProbVec_bernoulliVec (by positivity) (by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · simp
    · exact (div_le_one (by positivity)).mpr (Nat.one_le_cast.mpr h))

/-- The probability that the random set meets `T` exactly in `i`. -/
theorem isolate_mass (r : ℕ) {T : Finset I} {i : I} (hi : i ∈ T) :
    eventMass (probeLaw I r) {D | chosen D ∩ T = {i}} =
      1 / r * (1 - 1 / (r : ℝ)) ^ (#T - 1) := by
  classical
  let V (j : I) : Set Bool := if j ∈ T then (if j = i then {true} else {false}) else Set.univ
  have eq : {D : I → Bool | chosen D ∩ T = {i}} = {D | ∀ j, D j ∈ V j} := by
    ext D
    simp only [Set.mem_ofPred_eq, Finset.ext_iff, mem_inter, chosen, mem_filter, mem_univ,
      true_and, mem_singleton]
    refine forall_congr' fun j => ?_
    by_cases hj : j ∈ T
    · by_cases e : j = i <;> simp [V, hj, e, hi]
    · have : j ≠ i := fun e => hj (e ▸ hi)
      simp [V, hj, this]
  rw [eq, probeLaw, eventMass_tensor_pi]
  have factor (j : I) : eventMass (bernoulliVec (1 / (r : ℝ))) (V j) =
      if j ∈ T then (if j = i then 1 / (r : ℝ) else 1 - 1 / (r : ℝ)) else 1 := by
    by_cases hj : j ∈ T
    · by_cases e : j = i <;> simp [V, hj, e, hi, eventMass_def, bernoulliVec]
    · have := (isProbVec_bernoulliVec (p := 1 / (r : ℝ)) (by positivity) (by
        rcases Nat.eq_zero_or_pos r with rfl | h
        · simp
        · exact (div_le_one (by positivity)).mpr (Nat.one_le_cast.mpr h))).sum_eq_one
      simp only [V, hj, ite_false]
      rw [eventMass_univ, this]
  simp_rw [factor]
  rw [prod_ite_mem, univ_inter, ← mul_prod_erase T _ hi, ite_eq_left rfl]
  congr 1
  rw [prod_congr rfl fun j hj => ite_eq_right (ne_of_mem_erase hj), prod_const,
    card_erase_of_mem hi]

/-- `(1/r) (1 - 1/r)^(r-1) ≥ 1/(e r)`. -/
theorem isolate_ge {r : ℕ} (hr : 1 ≤ r) :
    1 / (Real.exp 1 * r) ≤ 1 / r * (1 - 1 / (r : ℝ)) ^ (r - 1) := by
  have pos : (0 : ℝ) < r := by exact_mod_cast hr
  have key : (Real.exp 1)⁻¹ ≤ (1 - 1 / (r : ℝ)) ^ (r - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using inv_le_one_of_one_le₀ (Real.one_le_exp zero_le_one)
    have m0 : (0 : ℝ) < m := by exact_mod_cast hm
    have eq : 1 - 1 / ((m + 1 : ℕ) : ℝ) = (1 + 1 / (m : ℝ))⁻¹ := by
      push_cast
      field_simp
      ring
    rw [Nat.add_sub_cancel, eq, inv_pow]
    refine inv_anti₀ (by positivity) ?_
    calc (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp (1 / m) ^ m := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          rw [add_comm]
          exact Real.add_one_le_exp _
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_one_div_cancel m0.ne']
  calc 1 / (Real.exp 1 * r) = 1 / r * (Real.exp 1)⁻¹ := by
        rw [one_div, mul_inv, one_div, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left key (by positivity)

/-- **Few misses.** Let `T` have at most `r` elements and contain `i`. Among `L` independent random
sets none meets `T` exactly in `i` with probability at most `(1 - 1/(e r)) ^ L`. -/
theorem isolate_fail_le {r : ℕ} {T : Finset I} {i : I} (hi : i ∈ T) (size : #T ≤ r) (L : ℕ) :
    eventMass (tensor fun _ : Fin L => probeLaw I r) {D | ∀ l, chosen (D l) ∩ T ≠ {i}} ≤
      (1 - 1 / (Real.exp 1 * r)) ^ L := by
  have hr : 1 ≤ r := (card_pos.mpr ⟨i, hi⟩).trans_le size
  have pos : (0 : ℝ) < r := by exact_mod_cast hr
  have eq := eventMass_tensor_iid_all L (probeLaw I r) {D | chosen D ∩ T = {i}}ᶜ
  have comp := eventMass_compl_eq (isProbVec_probeLaw (I := I) r) {D | chosen D ∩ T = {i}}
  rw [comp] at eq
  refine (le_of_eq eq).trans (pow_le_pow_left₀ ?_ ?_ L)
  · rw [← comp]
    exact eventMass_nonneg (isProbVec_probeLaw r).nonneg _
  · rw [isolate_mass r hi]
    refine sub_le_sub_left ((isolate_ge hr).trans (mul_le_mul_of_nonneg_left ?_
      (by positivity))) _
    have le : 1 / (r : ℝ) ≤ 1 := (div_le_one pos).mpr (by exact_mod_cast hr)
    exact pow_le_pow_of_le_one (by linarith) (by linarith [show 0 ≤ 1 / (r : ℝ) by positivity])
      (Nat.sub_le_sub_right size 1)

/-- The number of probes in the search with exploration: `L ≥ e r log(r/η)` probes miss a given
parent with probability at most `η / r`. -/
theorem isolate_fail_small {r L : ℕ} {η : ℝ} (hr : 1 ≤ r) (hη : 0 < η)
    (enough : Real.exp 1 * r * Real.log (r / η) ≤ L) :
    (1 - 1 / (Real.exp 1 * r)) ^ L ≤ η / r := by
  have pos : (0 : ℝ) < r := by exact_mod_cast hr
  have e : 0 < Real.exp 1 * r := by positivity
  have le : 1 ≤ Real.exp 1 * r := by
    have := Real.add_one_le_exp (1 : ℝ)
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  have base : 0 ≤ 1 - 1 / (Real.exp 1 * r) := by
    rw [sub_nonneg, div_le_one e]
    exact le
  calc (1 - 1 / (Real.exp 1 * r)) ^ L ≤ Real.exp (-(1 / (Real.exp 1 * r))) ^ L := by
        refine pow_le_pow_left₀ base ?_ L
        linarith [Real.add_one_le_exp (-(1 / (Real.exp 1 * r)))]
    _ = Real.exp (-(L / (Real.exp 1 * r))) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
    _ ≤ Real.exp (-Real.log (r / η)) := by
        refine Real.exp_le_exp.mpr (neg_le_neg ?_)
        rw [le_div_iff₀ e]
        linarith
    _ = η / r := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]

end Isolation

end WhichStep.Parents
