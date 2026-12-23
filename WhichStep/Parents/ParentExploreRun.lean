module

public import WhichStep.Parents.ParentExploration
public import WhichStep.Parents.ParentProbes
public import WhichStep.Parents.ParentSignals
public import WhichStep.Parents.ParentStages

/-! # The search with exploration

An attempt draws a fresh unit and two random settings that agree on the known parents. If the labels
differ, bisection finds a new parent. Then `L` random probes from the first setting look for more
parents on the same unit (`exploreTree`).

The potential `1 - 2^(-k)` measures how much is missing, where `k` is the number of missing parents.
One attempt lowers its mean by at least `γ (2 - η) / 2^(r+2)` as long as a parent is missing
(`mean_potential_le`). Here `η` bounds the expected number of sensitive inputs that the probes miss.
So the potential shrinks by a constant factor in every attempt. After
`⌈2^(r+2) log(2/δ) / ((2 - η) γ)⌉` attempts all parents are known with probability at least `1 - δ`
(`explorationCost`).
-/

@[expose] public section

namespace WhichStep.Parents

open Finset Basic.Probability Basic.Sequence

universe u v w

variable {I : Type u} [Fintype I] [DecidableEq I] {Y : Type v} [DecidableEq Y]
  {f : (I → Bool) → Y} {r b : ℕ} {x y : I → Bool} {Ds : List (Finset I)} {R S : Finset I}

/-! ### One attempt -/

/-- One attempt on one unit. Read the unknown inputs from `x` and the known ones from `y`. Then
read `y`. If the labels are equal, stop. If they differ, bisect between the two settings and then
probe from the first setting with the sets `Ds`. Nothing is read if `r` parents are known. -/
noncomputable def exploreTree (r b : ℕ) (x y : I → Bool) (Ds : List (Finset I)) (R : Finset I) :
    QueryTree (I → Bool) Y (Finset I) :=
  if r ≤ #R then .done R else
    .ask (R.piecewise y x) fun a => .ask y fun c =>
      if c = a then .done R else
        (locate R a b Rᶜ (R.piecewise y x) y).bind (probeAll r b a (R.piecewise y x) Ds)

/-- At a disagreement bisection finds a new parent `j`. The probes start with it. -/
theorem exploreTree_diff (bits : Fintype.card I ≤ 2 ^ b) (room : #R < r)
    (diff : f y ≠ f (R.piecewise y x)) :
    ∃ j ∉ R, Pivotal f j ∧ (exploreTree r b x y Ds R).run f =
      (probeAll r b (f (R.piecewise y x)) (R.piecewise y x) Ds (insert j R)).run f := by
  obtain ⟨-, j, hj, piv, out⟩ := grows_locate (f := f) (R := R) (M := Rᶜ)
    (x := R.piecewise y x) (y := y) ((card_le_univ _).trans bits)
    (fun j hj => by simp [show j ∈ R by simpa using hj]) rfl diff disjoint_compl_left room
  refine ⟨j, mem_compl.mp hj, piv, ?_⟩
  rw [exploreTree, ite_eq_right (not_le.mpr room), QueryTree.run_ask, QueryTree.run_ask,
    ite_eq_right diff, QueryTree.run_bind, out]

/-- An attempt makes two reads. Every new parent pays for one bisection and for all probes. -/
theorem grows_exploreTree (bits : Fintype.card I ≤ 2 ^ b) (size : #R ≤ r) :
    Grows f r (Ds.length + b) 2 R (exploreTree r b x y Ds R) := by
  unfold exploreTree
  split_ifs with full
  · exact (grows_done size).mono le_rfl (Nat.zero_le _)
  · refine Grows.ask (n := 1) (Grows.ask (n := 0) ?_)
    split_ifs with same
    · exact grows_done size
    · obtain ⟨h, j, hj, -, out⟩ := grows_locate (f := f) (R := R) (M := Rᶜ)
        (x := R.piecewise y x) (y := y) ((card_le_univ _).trans bits)
        (fun j hj => by simp [show j ∈ R by simpa using hj]) rfl same disjoint_compl_left
        (not_le.mp full)
      have all := h.bind (grows_probeAll (z := R.piecewise y x) bits rfl Ds h.card_le)
      rw [Nat.zero_add] at all
      refine all.charge ?_
      have : #R < #((locate R (f (R.piecewise y x)) b Rᶜ (R.piecewise y x) y).run f) := by
        rw [out, card_insert_of_notMem (mem_compl.mp hj)]
        exact Nat.lt_succ_self _
      rw [QueryTree.run_bind]
      exact this.trans_le (card_le_card (grows_probeAll bits rfl Ds h.card_le).subset)

/-! ### The gain of one attempt on one unit -/

/-- An input is sensitive for the first setting only if it is unknown and pivotal, and its flip
changes the label. -/
theorem sensitive_piecewise {i : I}
    (hi : i ∈ sensitive (fun x => f (R.piecewise y x)) x) :
    i ∉ R ∧ Pivotal f i ∧
      f (Function.update (R.piecewise y x) i (!R.piecewise y x i)) ≠ f (R.piecewise y x) := by
  have ne := (mem_filter.mp hi).2
  have out : i ∉ R := fun h => by
    refine ne (congrArg f (funext fun j => ?_))
    by_cases hj : j ∈ R
    · simp [hj]
    · have : j ≠ i := fun e => hj (e ▸ h)
      simp [hj, this]
  have eq : R.piecewise y (Function.update x i (!x i)) =
      Function.update (R.piecewise y x) i (!R.piecewise y x i) := by
    funext j
    by_cases e : j = i
    · subst e
      simp [out]
    · by_cases hj : j ∈ R <;> simp [hj, e]
  change f (R.piecewise y (Function.update x i (!x i))) ≠ f (R.piecewise y x) at ne
  rw [eq] at ne
  exact ⟨out, pivotal_iff_essential f i |>.mpr ⟨_, _, ne⟩, ne⟩

/-- `L` random probes suffice if `r = 1` or `L ≥ e r log(r/η)`. -/
def EnoughProbes (r L : ℕ) (η : ℝ) : Prop :=
  r = 1 ∨ Real.exp 1 * r * Real.log (r / η) ≤ L

/-- **Few sensitive inputs are missed.** After a disagreement the search misses at most `η`
sensitive inputs on average over the random probes. -/
theorem mean_missed_le {L : ℕ} {η : ℝ} (bits : Fintype.card I ≤ 2 ^ b)
    (dep : DependsOn f (S : Set I)) (size : #S ≤ r) (known : R ⊆ S) (hη : 0 < η)
    (enough : EnoughProbes r L η) (diff : f y ≠ f (R.piecewise y x)) :
    ∑ D : Fin L → I → Bool, tensor (fun _ => probeLaw I r) D *
      (#(sensitive (fun x => f (R.piecewise y x)) x \
        ((exploreTree r b x y (List.ofFn fun l => chosen (D l)) R).run f \ R)) : ℝ) ≤ η := by
  classical
  have law : IsProbVec (tensor fun _ : Fin L => probeLaw I r) :=
    isProbVec_tensor fun _ => isProbVec_probeLaw r
  have parent (i : I) (piv : Pivotal f i) : i ∈ S := (dependsOn_iff_pivotal f S).mp dep i piv
  -- some parent is missing
  have proper : R ≠ S := fun e => diff (dep fun j hj => by
    have : j ∈ R := e ▸ hj
    simp [this])
  have room : #R < r :=
    (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨known, proper⟩)).trans_le size
  let sens := sensitive (fun x => f (R.piecewise y x)) x
  let out (D : Fin L → I → Bool) :=
    (exploreTree r b x y (List.ofFn fun l => chosen (D l)) R).run f
  have inside : sens ⊆ S \ R := fun i hi => by
    obtain ⟨new, piv, -⟩ := sensitive_piecewise hi
    exact mem_sdiff.mpr ⟨parent i piv, new⟩
  rcases enough with one | many
  · -- the first bisection finds the only parent
    refine (le_of_eq (sum_eq_zero fun D _ => ?_)).trans hη.le
    have : sens \ (out D \ R) = ∅ := by
      refine sdiff_eq_empty_iff_subset.mpr fun i hi => ?_
      obtain ⟨j, new, piv, run⟩ := exploreTree_diff
        (Ds := List.ofFn fun l => chosen (D l)) bits room diff
      obtain ⟨iS, iR⟩ := mem_sdiff.mp (inside hi)
      have same : i = j := card_le_one.mp (size.trans one.le) i iS j (parent j piv)
      refine mem_sdiff.mpr ⟨?_, iR⟩
      change i ∈ (exploreTree r b x y _ R).run f
      rw [run, same]
      have sub := insert_subset (parent j piv) known
      exact (grows_probeAll bits rfl _ ((card_le_card sub).trans size)).subset
        (mem_insert_self _ _)
    change _ * (#(sens \ (out D \ R)) : ℝ) = 0
    rw [this]
    simp
  · have hr : 1 ≤ r := by omega
    have each (i : I) (hi : i ∈ sens) :
        ∑ D : Fin L → I → Bool, tensor (fun _ => probeLaw I r) D *
          (if i ∈ out D then (0 : ℝ) else 1) ≤ η / r := by
      obtain ⟨new, piv, change'⟩ := sensitive_piecewise hi
      have mem : i ∈ S \ R := inside hi
      refine le_trans ?_ ((isolate_fail_le mem ((card_le_card sdiff_subset).trans size) L).trans
        (isolate_fail_small hr hη many))
      rw [eventMass_def]
      refine sum_le_sum fun D _ => ?_
      by_cases found : i ∈ out D
      · rw [ite_eq_left found, mul_zero]
        split_ifs
        · exact law.nonneg D
        · exact le_rfl
      · have miss : D ∈ {D : Fin L → I → Bool | ∀ l, chosen (D l) ∩ (S \ R) ≠ {i}} := by
          intro l alone
          apply found
          obtain ⟨j, -, piv', run⟩ := exploreTree_diff
            (Ds := List.ofFn fun l => chosen (D l)) bits room diff
          change i ∈ (exploreTree r b x y _ R).run f
          rw [run]
          exact probeAll_finds bits rfl dep size (parent i piv) change'
            ⟨chosen (D l), List.mem_ofFn.mpr ⟨l, rfl⟩, alone⟩ (subset_insert _ _)
            (insert_subset (parent j piv') known)
        rw [ite_eq_right found, mul_one, ite_eq_left miss]
    have count (D : Fin L → I → Bool) :
        (#(sens \ (out D \ R)) : ℝ) = ∑ i ∈ sens, if i ∈ out D then (0 : ℝ) else 1 := by
      have : sens \ (out D \ R) = sens.filter fun i => i ∉ out D := by
        ext i
        simp only [mem_sdiff, mem_filter, not_and, not_not]
        refine and_congr_right fun hi => ?_
        have := (mem_sdiff.mp (inside hi)).2
        tauto
      rw [this, card_filter]
      push_cast
      exact sum_congr rfl fun i _ => by split_ifs <;> simp_all
    change ∑ D : Fin L → I → Bool, tensor (fun _ => probeLaw I r) D *
      (#(sens \ (out D \ R)) : ℝ) ≤ η
    simp_rw [count, mul_sum]
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ _ each).trans ?_
    rw [nsmul_eq_mul]
    have few : (#sens : ℝ) ≤ r := by
      exact_mod_cast (card_le_card (inside.trans sdiff_subset)).trans size
    have pos : (0 : ℝ) < r := by exact_mod_cast hr
    calc (#sens : ℝ) * (η / r) ≤ r * (η / r) :=
          mul_le_mul_of_nonneg_right few (by positivity)
      _ = η := mul_div_cancel₀ _ pos.ne'

/-- **The gain of one attempt.** Fix a unit and the second setting `y`. If the label still varies
once the known inputs are fixed to their values in `y`, then `2^ℓ - 1` is at least `(2 - η)/4` on
average, where `ℓ` is the number of new parents. -/
theorem attempt_gain {L : ℕ} {η : ℝ} (bits : Fintype.card I ≤ 2 ^ b)
    (dep : DependsOn f (S : Set I)) (size : #S ≤ r) (known : R ⊆ S) (h0 : 0 < η) (h1 : η ≤ 1)
    (enough : EnoughProbes r L η)
    (varies : ∃ x x', f (R.piecewise y x) ≠ f (R.piecewise y x')) :
    (2 - η) / 4 ≤ ∑ x, uniformVec (I → Bool) x * ∑ D : Fin L → I → Bool,
      tensor (fun _ => probeLaw I r) D *
        ((2 : ℝ) ^ #((exploreTree r b x y (List.ofFn fun l => chosen (D l)) R).run f \ R) - 1) := by
  classical
  have law : IsProbVec (tensor fun _ : Fin L => probeLaw I r) :=
    isProbVec_tensor fun _ => isProbVec_probeLaw r
  have fy : f (R.piecewise y y) = f y := by rw [piecewise_same]
  have proper : R ≠ S := fun e => by
    obtain ⟨x, x', ne⟩ := varies
    refine ne (dep fun j hj => ?_)
    have : j ∈ R := e ▸ hj
    simp [this]
  have room : #R < r :=
    (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨known, proper⟩)).trans_le size
  have gain := sameUnitGain.{u, v, u} (fun x => f (R.piecewise y x)) y
    (fun x (D : Fin L → I → Bool) =>
      (exploreTree r b x y (List.ofFn fun l => chosen (D l)) R).run f \ R) law h1
    (fun x hit D => by
      change f (R.piecewise y x) ≠ f (R.piecewise y y) at hit
      rw [fy] at hit
      obtain ⟨j, new, piv, run⟩ := exploreTree_diff
        (Ds := List.ofFn fun l => chosen (D l)) bits room hit.symm
      have sub := insert_subset ((dependsOn_iff_pivotal f S).mp dep j piv) known
      refine ⟨j, mem_sdiff.mpr ⟨?_, new⟩⟩
      rw [run]
      exact (grows_probeAll bits rfl _ ((card_le_card sub).trans size)).subset
        (mem_insert_self _ _))
    (fun x hit => by
      change f (R.piecewise y x) ≠ f (R.piecewise y y) at hit
      rw [fy] at hit
      exact mean_missed_le bits dep size known h0 enough hit.symm)
  have values : 1 ≤ #(univ.image fun x => f (R.piecewise y x)) - 1 := by
    obtain ⟨x, x', ne⟩ := varies
    have : 1 < #(univ.image fun x => f (R.piecewise y x)) :=
      one_lt_card.mpr ⟨_, mem_image_of_mem _ (mem_univ x), _, mem_image_of_mem _ (mem_univ x'), ne⟩
    omega
  have values' : (1 : ℝ) ≤ ((#(univ.image fun x => f (R.piecewise y x)) - 1 : ℕ) : ℝ) := by
    exact_mod_cast values
  let g (x : I → Bool) : ℝ := ∑ D : Fin L → I → Bool, tensor (fun _ => probeLaw I r) D *
    ((2 : ℝ) ^ #((exploreTree r b x y (List.ofFn fun l => chosen (D l)) R).run f \ R) - 1)
  have g0 (x : I → Bool) : 0 ≤ g x := sum_nonneg fun D _ =>
    mul_nonneg (law.nonneg D) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
  have all : (2 - η) * 2 ^ Fintype.card I ≤ 4 * ∑ x, g x := by
    calc (2 - η) * 2 ^ Fintype.card I
        ≤ (2 - η) * ((#(univ.image fun x => f (R.piecewise y x)) - 1 : ℕ) : ℝ) *
            2 ^ Fintype.card I := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith
      _ ≤ _ := gain
      _ ≤ 4 * ∑ x, g x := mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => g0 x) (by norm_num)
  have card : (Fintype.card (I → Bool) : ℝ) = 2 ^ Fintype.card I := by
    rw [Fintype.card_fun, Fintype.card_bool]
    push_cast
    rfl
  change (2 - η) / 4 ≤ ∑ x, uniformVec (I → Bool) x * g x
  simp_rw [uniformVec_apply]
  rw [← mul_sum, card, one_div, le_inv_mul_iff₀ (by positivity)]
  linarith

/-! ### The potential -/

/-- The potential `1 - 2^(-k)`, where `k` parents of `S` are missing in `R`. -/
noncomputable def potential (S R : Finset I) : ℝ := 1 - (1 / 2) ^ #(S \ R)

omit [Fintype I] in
theorem potential_le_one (S R : Finset I) : potential S R ≤ 1 := by
  have : (0 : ℝ) < (1 / 2) ^ #(S \ R) := by positivity
  unfold potential
  linarith

omit [Fintype I] in
theorem potential_self (S : Finset I) : potential S S = 0 := by simp [potential]

omit [Fintype I] in
/-- A missing parent leaves a potential of at least one half. -/
theorem wrong_le_potential (known : R ⊆ S) :
    (if R = S then (0 : ℝ) else 1) ≤ 2 * potential S R := by
  split_ifs with e
  · rw [e, potential_self, mul_zero]
  · have pos : 0 < #(S \ R) := card_pos.mpr (sdiff_nonempty.mpr fun h => e (known.antisymm h))
    have : (1 / 2 : ℝ) ^ #(S \ R) ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ #(S \ R) ≤ (1 / 2) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) pos
        _ = 1 / 2 := pow_one _
    unfold potential
    linarith

omit [Fintype I] in
/-- New parents lower the potential by `2^(-k) (2^ℓ - 1)`. -/
theorem potential_drop {R' : Finset I} (more : R ⊆ R') (sub : R' ⊆ S) :
    potential S R' = potential S R - (1 / 2) ^ #(S \ R) * ((2 : ℝ) ^ #(R' \ R) - 1) := by
  have count : #(S \ R) = #(S \ R') + #(R' \ R) := by
    have h1 := card_sdiff_add_card_eq_card sub
    have h2 := card_sdiff_add_card_eq_card more
    have h3 := card_sdiff_add_card_eq_card (more.trans sub)
    omega
  have : (1 / 2 : ℝ) ^ #(S \ R) * 2 ^ #(R' \ R) = (1 / 2) ^ #(S \ R') := by
    rw [count, pow_add, mul_assoc, ← mul_pow]
    norm_num
  unfold potential
  rw [mul_sub, this]
  ring

/-! ### The stage -/

/-- The law of the settings and probes of one attempt. All are independent. -/
noncomputable def exploreLaw (I : Type u) [Fintype I] [DecidableEq I] (r L : ℕ)
    (k : (I → Bool) × (I → Bool) × (Fin L → I → Bool)) : ℝ :=
  uniformVec (I → Bool) k.1 * (uniformVec (I → Bool) k.2.1 * tensor (fun _ => probeLaw I r) k.2.2)

theorem isProbVec_exploreLaw (r L : ℕ) : IsProbVec (exploreLaw I r L) :=
  isProbVec_mul_prod (q := fun k : (I → Bool) × (Fin L → I → Bool) =>
    uniformVec (I → Bool) k.1 * tensor (fun _ => probeLaw I r) k.2) isProbVec_uniformVec
    (isProbVec_mul_prod isProbVec_uniformVec (isProbVec_tensor fun _ => isProbVec_probeLaw r))

/-- One attempt with `L` random probes as a stage of a search. -/
noncomputable def exploreStage (I : Type u) [Fintype I] [DecidableEq I] (Y : Type v)
    [DecidableEq Y] (r b L : ℕ) : Stage I Y :=
  Stage.single (exploreLaw I r L) (isProbVec_exploreLaw r L) fun k R =>
    exploreTree r b k.1 k.2.1 (List.ofFn fun l => chosen (k.2.2 l)) R

theorem costs_exploreStage (bits : Fintype.card I ≤ 2 ^ b) (L : ℕ) :
    (exploreStage I Y r b L).Costs r (L + b) 2 :=
  Stage.costs_single fun k R f size => by
    have h := grows_exploreTree (f := f) (x := k.1) (y := k.2.1)
      (Ds := List.ofFn fun l => chosen (k.2.2 l)) bits size
    rw [List.length_ofFn] at h
    exact ⟨h.subset, h.card_le, h.depth_le⟩

variable {U : Type w} [Fintype U] {F : U → (I → Bool) → Y} {w : U → ℝ} {γ : ℝ}

/-- The search returns only true parents. -/
theorem keeps_exploreStage (bits : Fintype.card I ≤ 2 ^ b) (signal : ParentSignal F w S γ)
    (size : #S ≤ r) (L : ℕ) : (exploreStage I Y r b L).Keeps F w (· ⊆ S) :=
  Stage.keeps_single fun _ _ u known pos =>
    (grows_exploreTree bits ((card_le_card known).trans size)).sound (signal.1 u pos) known

/-- **One attempt lowers the potential.** The mean falls by at least the factor
`1 - γ (2 - η) / 2^(r+2)`. -/
theorem mean_potential_le {L : ℕ} {η : ℝ} (bits : Fintype.card I ≤ 2 ^ b) (law : IsProbVec w)
    (signal : ParentSignal F w S γ) (hγ : 0 ≤ γ) (size : #S ≤ r) (h0 : 0 < η) (h1 : η ≤ 1)
    (enough : EnoughProbes r L η) (known : R ⊆ S) :
    (exploreStage I Y r b L).mean F w (potential S) R ≤
      (1 - γ * (2 - η) / 2 ^ (r + 2)) * potential S R := by
  classical
  let Law := exploreLaw I r L
  have hL : IsProbVec Law := isProbVec_exploreLaw r L
  let out (k : (I → Bool) × (I → Bool) × (Fin L → I → Bool)) (u : U) : Finset I :=
    (exploreTree r b k.1 k.2.1 (List.ofFn fun l => chosen (k.2.2 l)) R).run (F u)
  have grow (k : (I → Bool) × (I → Bool) × (Fin L → I → Bool)) (u : U) : Grows (F u) r (L + b) 2 R
      (exploreTree r b k.1 k.2.1 (List.ofFn fun l => chosen (k.2.2 l)) R) := by
    have h := grows_exploreTree (f := F u) (x := k.1) (y := k.2.1)
      (Ds := List.ofFn fun l => chosen (k.2.2 l)) bits ((card_le_card known).trans size)
    rwa [List.length_ofFn] at h
  have mean : (exploreStage I Y r b L).mean F w (potential S) R =
      ∑ u, w u * ∑ k, Law k * potential S (out k u) := by
    rw [exploreStage, Stage.mean_single]
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun k _ => by ring
  rw [mean]
  by_cases full : R = S
  · -- nothing is missing
    refine le_of_eq_of_le (sum_eq_zero fun u _ => ?_) (by rw [full, potential_self, mul_zero])
    rcases (law.nonneg u).eq_or_lt with z | pos
    · rw [← z, zero_mul]
    · refine mul_eq_zero_of_right _ (sum_eq_zero fun k _ => ?_)
      have : out k u = S := ((grow k u).sound (signal.1 u pos) known).antisymm
        (full ▸ (grow k u).subset)
      rw [this, potential_self, mul_zero]
  obtain ⟨i, iS, iR⟩ : ∃ i ∈ S, i ∉ R := by
    by_contra! all
    exact full (known.antisymm all)
  let a : ℝ := (2 - η) / 2 ^ (r + 2)
  have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
  have unit (u : U) : w u * ∑ k, Law k * potential S (out k u) ≤
      w u * potential S R - a * (if Pivotal (F u) i then w u else 0) := by
    rcases (law.nonneg u).eq_or_lt with z | pos
    · simp [← z]
    have dep := signal.1 u pos
    have drop (k) : potential S (out k u) = potential S R -
        (1 / 2) ^ #(S \ R) * ((2 : ℝ) ^ #(out k u \ R) - 1) :=
      potential_drop (grow k u).subset ((grow k u).sound dep known)
    have total : ∑ k, Law k * potential S (out k u) = potential S R -
        (1 / 2) ^ #(S \ R) * ∑ k, Law k * ((2 : ℝ) ^ #(out k u \ R) - 1) := by
      calc _ = ∑ k, (Law k * potential S R -
            (1 / 2) ^ #(S \ R) * (Law k * ((2 : ℝ) ^ #(out k u \ R) - 1))) :=
            sum_congr rfl fun k _ => by rw [drop]; ring
        _ = _ := by rw [sum_sub_distrib, ← sum_mul, hL.sum_eq_one, one_mul, ← mul_sum]
    have gain0 : 0 ≤ ∑ k, Law k * ((2 : ℝ) ^ #(out k u \ R) - 1) := sum_nonneg fun k _ =>
      mul_nonneg (hL.nonneg k) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
    rw [total]
    split_ifs with piv
    · suffices a ≤ (1 / 2) ^ #(S \ R) * ∑ k, Law k * ((2 : ℝ) ^ #(out k u \ R) - 1) by
        nlinarith
      -- the second setting shows a varying label with probability at least `2^(-|R|)`
      obtain ⟨y₀, hit⟩ := exists_disagreement piv iR fun _ => false
      let g (y : I → Bool) : ℝ := ∑ x, uniformVec (I → Bool) x * ∑ D : Fin L → I → Bool,
        tensor (fun _ => probeLaw I r) D * ((2 : ℝ) ^ #(out (x, y, D) u \ R) - 1)
      have lawD : IsProbVec (tensor fun _ : Fin L => probeLaw I r) :=
        isProbVec_tensor fun _ => isProbVec_probeLaw r
      have order : ∑ k, Law k * ((2 : ℝ) ^ #(out k u \ R) - 1) =
          ∑ y, uniformVec (I → Bool) y * g y := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        simp only [g, mul_sum]
        refine sum_congr rfl fun x _ => sum_congr rfl fun D _ => ?_
        simp only [Law, exploreLaw]
        ring
      have g0 (y) : 0 ≤ g y := sum_nonneg fun x _ => mul_nonneg (uniformVec_pos _).le
        (sum_nonneg fun D _ =>
          mul_nonneg (lawD.nonneg D) (sub_nonneg.mpr (one_le_pow₀ (by norm_num))))
      have often : 1 / 2 ^ #R * ((2 - η) / 4) ≤ ∑ y, uniformVec (I → Bool) y * g y := by
        rw [← uniform_pattern_mass R y₀, lawOn, sum_mul]
        refine le_trans (sum_le_sum fun y hy => mul_le_mul_of_nonneg_left ?_ (uniformVec_pos _).le)
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ =>
            mul_nonneg (uniformVec_pos _).le (g0 y))
        have agree := (mem_filter.mp hy).2
        have fix (x) : R.piecewise y x = R.piecewise y₀ x := by
          funext j
          by_cases hj : j ∈ R
          · simp [hj, agree j hj]
          · simp [hj]
        refine attempt_gain bits dep size known h0 h1 enough ⟨y₀, fun _ => false, ?_⟩
        rw [fix, fix, piecewise_same]
        exact hit
      rw [order]
      have count := card_sdiff_add_card_eq_card known
      have small : (1 / 2 : ℝ) ^ r ≤ (1 / 2) ^ #(S \ R) * (1 / 2 ^ #R) := by
        rw [← one_div_pow, ← pow_add, count]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) size
      calc a = (1 / 2) ^ r * ((2 - η) / 4) := by
            simp only [a, pow_add, one_div, inv_pow]
            field_simp
            ring
        _ ≤ (1 / 2) ^ #(S \ R) * (1 / 2 ^ #R) * ((2 - η) / 4) :=
            mul_le_mul_of_nonneg_right small (by linarith)
        _ = (1 / 2) ^ #(S \ R) * (1 / 2 ^ #R * ((2 - η) / 4)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left often (by positivity)
    · rw [mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg (by positivity) gain0)) pos.le
  calc ∑ u, w u * ∑ k, Law k * potential S (out k u)
      ≤ ∑ u, (w u * potential S R - a * if Pivotal (F u) i then w u else 0) :=
        sum_le_sum fun u _ => unit u
    _ = potential S R - a * ∑ u, if Pivotal (F u) i then w u else 0 := by
        rw [sum_sub_distrib, ← sum_mul, law.sum_eq_one, one_mul, mul_sum]
    _ ≤ potential S R - a * γ :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left (signal.2 i iS) ha) _
    _ ≤ potential S R - a * γ * potential S R := by
        nlinarith [mul_nonneg ha hγ, potential_le_one S R]
    _ = _ := by
        simp only [a]
        ring

/-! ### The whole search -/

/-- After `n` attempts a parent is missing with probability at most
`2 (1 - γ (2 - η) / 2^(r+2)) ^ n`. -/
theorem explore_failure_le {L : ℕ} {η : ℝ} (bits : Fintype.card I ≤ 2 ^ b) (law : IsProbVec w)
    (signal : ParentSignal F w S γ) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (size : #S ≤ r) (h0 : 0 < η)
    (h1 : η ≤ 1) (enough : EnoughProbes r L η) (n : ℕ) :
    ((exploreStage I Y r b L).iterate n).mean F w (fun R => if R = S then 0 else 1) ∅ ≤
      2 * (1 - γ * (2 - η) / 2 ^ (r + 2)) ^ n := by
  have keep := keeps_exploreStage (F := F) (w := w) bits signal size L
  have factor : 0 ≤ 1 - γ * (2 - η) / 2 ^ (r + 2) := by
    have p : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
    rw [sub_nonneg, div_le_one (by positivity), pow_add]
    nlinarith
  calc _ ≤ ((exploreStage I Y r b L).iterate n).mean F w (fun R => 2 * potential S R) ∅ :=
        Stage.mean_mono _ law fun k z pos =>
          wrong_le_potential (keep.iterate n k ∅ z (empty_subset S) pos)
    _ = 2 * ((exploreStage I Y r b L).iterate n).mean F w (potential S) ∅ :=
        Stage.mean_const_mul ..
    _ ≤ 2 * ((1 - γ * (2 - η) / 2 ^ (r + 2)) ^ n * potential S ∅) :=
        mul_le_mul_of_nonneg_left (Stage.iterate_mean_le law keep factor
          (fun R known => mean_potential_le bits law signal hγ size h0 h1 enough known) n
          (empty_subset S)) (by norm_num)
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left (potential_le_one S ∅) (pow_nonneg factor n)
        linarith

/-- The number of probes in the theorem is enough. -/
theorem enoughProbes (r : ℕ) (η : ℝ) : EnoughProbes r (probes r η) η := by
  unfold EnoughProbes probes
  split_ifs with one
  · exact Or.inl one
  · exact Or.inr (Nat.le_ceil _)

/-- **The search with exploration.** -/
theorem explorationCost : ExplorationCost.{u, v} := by
  intro I _ _ Y b r η γ δ bits hr h0 h1 hγ hγ1 hδ hδ1
  classical
  let L := probes r η
  let N := attempts r η γ δ
  let A : Stage I Y := (exploreStage I Y r b L).iterate N
  have cost : A.Costs r (L + b) (N * 2) := (costs_exploreStage bits L).iterate N
  have h := A.recovers (γ := γ) (δ := δ) cost fun {U} _ F w S law signal size => by
    refine (explore_failure_le bits law signal hγ.le hγ1 size h0 h1.le
      (enoughProbes r η) N).trans ?_
    let a : ℝ := γ * (2 - η) / 2 ^ (r + 2)
    have ha : 0 < a := div_pos (mul_pos hγ (by linarith)) (by positivity)
    have factor : 0 ≤ 1 - a := by
      have p : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
      rw [sub_nonneg, div_le_one (by positivity), pow_add]
      nlinarith
    have many : Real.log (2 / δ) ≤ N * a := by
      have h := Nat.le_ceil (2 ^ (r + 2) * Real.log (2 / δ) / ((2 - η) * γ))
      have pos : 0 < (2 - η) * γ := mul_pos (by linarith) hγ
      rw [div_le_iff₀ pos] at h
      have p2 : (0 : ℝ) < 2 ^ (r + 2) := by positivity
      change _ ≤ (attempts r η γ δ : ℝ) * (γ * (2 - η) / 2 ^ (r + 2))
      rw [mul_div_assoc', le_div_iff₀ p2]
      calc Real.log (2 / δ) * 2 ^ (r + 2) = 2 ^ (r + 2) * Real.log (2 / δ) := mul_comm _ _
        _ ≤ _ := h
        _ = _ := by rw [attempts]; ring
    calc 2 * (1 - a) ^ N ≤ 2 * Real.exp (-a) ^ N := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ factor ?_ N) (by norm_num)
          linarith [Real.add_one_le_exp (-a)]
      _ = 2 * Real.exp (-(N * a)) := by
          rw [← Real.exp_nat_mul]
          congr 2
          ring
      _ ≤ 2 * Real.exp (-Real.log (2 / δ)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg many)) (by norm_num)
      _ = δ := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
          field_simp
  have eq : N * 2 + (L + b) * r = 2 * attempts r η γ δ + r * (probes r η + b) := by
    change N * 2 + (L + b) * r = 2 * N + r * (L + b)
    ring
  rwa [eq] at h

end WhichStep.Parents
