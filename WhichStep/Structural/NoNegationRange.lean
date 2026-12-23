module

public import WhichStep.Structural.Merge
public import WhichStep.Structural.NoNegationCriterion

/-! # Models without negation: the range of blame

The model `M` is without negation and consists of `y` and of inputs. This file proves
`BlameWithoutNegation`, `SurelyBlamed` and `SomebodyIsBlamed`.

* The NESS causes of `y` in `M` are the members of the sets that are just enough for `y`
  (`ness_iff_just`). Each of them decides about `y` when all inputs outside the set are out of
  the way (`JustEnough.decides`). So it is blamed in every refinement without negation
  (`ness_cause_blamed`).
* Let `C` contain all NESS causes of `y`, and let its members have the actual value `p` of `y`.
  The refinement `gated` has three added variables, the gates `T`, `U` and `K`. Each gate has
  the value `p` if its condition holds, and `y` has the value `p` if some gate does
  (`gated_blames`).
  * `T`: the NESS causes of `y` are enough for `p`, without the other inputs.
  * `U`: the old equation gives `p`, and an input whose actual value is not `p` has it now.
  * `K`: all members of `C` have the value `p`.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-! ## Inputs, and sets that are just enough -/

section

variable {U ι : Type} {M : Model U ι (fun _ => Bool)} {u : U} {x y i : ι} {P S : ι → Prop}

/-- The equation of an input depends on the context only. -/
theorem OnlyInputs.const (neg : NoNegation M) (inp : OnlyInputs M y) (h : i ≠ y)
    (a a' : (j : ι) → M.rank j < M.rank i → Bool) : M.eqn u i a = M.eqn u i a' := by
  obtain ⟨l, all⟩ := neg.finite
  exact eqn_of_reads (finiteBefore_of_list M l all) fun j _ r => absurd r (inp u i h j)

/-- As long as nobody sets an input, it has its actual value. -/
theorem OnlyInputs.free (neg : NoNegation M) (inp : OnlyInputs M y) (h : i ≠ y)
    {d : Act (fun _ : ι => Bool)} (hd : d i = none) : M.solve u d i = M.actual u i :=
  (M.solve_free hd).trans ((inp.const neg h _ _).trans (actual_eqn M u i).symm)

/-- Every NESS cause of `y` is a direct one, because no input has a cause. -/
theorem OnlyInputs.direct (inp : OnlyInputs M y) (h : Ness M u x y) : DirectNess M u x y := by
  obtain ⟨v, first, _⟩ := h.first
  by_cases q : v = y
  · exact q ▸ first
  · exact absurd first.reads (inp u v q x)

/-- Every set that suffices for `y` contains one that is just enough. -/
theorem Suffices.just (neg : NoNegation M) (suf : Suffices M u S y) :
    ∃ P, (∀ i, P i → S i) ∧ JustEnough M u y P := by
  obtain ⟨l, all⟩ := neg.finite
  obtain ⟨r, total, small⟩ := exists_ranks all
  obtain ⟨P, sub, suf, least⟩ := minimal_group r total l.length (fun D => Suffices M u D y) S
    (fun i _ => small i) suf
  have need : ∀ i, P i → ¬ Suffices M u (fun k => P k ∧ k ≠ i) y := fun i hi q =>
    (least _ (fun _ h => h.1) q i hi).2 rfl
  refine ⟨P, sub, fun i hi => neg.increasing.direct_same ⟨P, hi, suf, need i hi⟩, suf,
    fun i hi => ?_⟩
  obtain ⟨s, hs⟩ := Classical.not_forall.mp (need i hi)
  obtain ⟨hs, ne⟩ := Classical.not_imp.mp hs
  exact ⟨s, fun j hj q => hs j ⟨hj, q⟩, ne⟩

/-- Some set of inputs is just enough for `y`. It can be empty. -/
theorem exists_just (neg : NoNegation M) (u : U) (y : ι) : ∃ P, JustEnough M u y P := by
  obtain ⟨P, _, h⟩ := (suffices_all M u y).just neg
  exact ⟨P, h⟩

/-- A member of a set that is just enough is a direct NESS cause. -/
theorem JustEnough.direct (h : JustEnough M u y P) (hx : P x) : DirectNess M u x y := by
  refine ⟨P, hx, h.enough, fun q => ?_⟩
  obtain ⟨s, hs, ne⟩ := h.needed x hx
  exact ne (q s fun k hk => hs k hk.1 hk.2)

/-- A set that is just enough for `y` does not contain `y`. -/
theorem JustEnough.ne (h : JustEnough M u y P) (hx : P x) : x ≠ y :=
  fun q => Nat.lt_irrefl _ (q ▸ (h.direct hx).before)

/-- **The NESS causes of `y` are the members of the sets that are just enough.** -/
theorem ness_iff_just (neg : NoNegation M) (inp : OnlyInputs M y) :
    Ness M u x y ↔ ∃ P, JustEnough M u y P ∧ P x := by
  refine ⟨fun h => ?_, fun ⟨P, h, hx⟩ => (h.direct hx).ness⟩
  obtain ⟨S, hx, suf, need⟩ := inp.direct h
  obtain ⟨P, sub, h⟩ := suf.just neg
  refine ⟨P, h, Classical.byContradiction fun no => need ?_⟩
  exact Suffices.mono (S := P) h.enough fun k hk _ => ⟨sub k hk, fun q => no (q ▸ hk)⟩

/-- **A member of a set that is just enough decides** about `y` when all other inputs are out
of the way. -/
theorem JustEnough.decides (neg : NoNegation M) (inp : OnlyInputs M y)
    (h : JustEnough M u y P) (hx : P x) : Decides M u (fun i => ¬ P i ∧ i ≠ y) x y := by
  have xy := h.ne hx
  have y_out : ¬ (¬ P y ∧ y ≠ y) := fun g => g.2 rfl
  refine ⟨fun g => g.1 hx, y_out, xy, ?_, fun q => ?_⟩
  · refine (M.solve_free (allTo_out (G := fun i => ¬ P i ∧ i ≠ y) y_out)).trans
      (h.enough _ fun i hi => ?_)
    exact inp.free neg (h.ne hi) (allTo_out (G := fun i => ¬ P i ∧ i ≠ y) fun g => g.1 hi)
  · obtain ⟨s, hs, ne⟩ := h.needed x hx
    let G : ι → Prop := fun k => (¬ P k ∧ k ≠ y) ∨ k = x
    have free : allTo G (!M.actual u y) y = none :=
      allTo_out fun g => g.elim y_out fun q => xy q.symm
    refine ne (neg.increasing.up _ (fun j l r => ?_) ((M.solve_free free).symm.trans q))
    have r : M.solve u (allTo G (!M.actual u y)) j = M.actual u y := r
    have out : ¬ G j := fun g => not_self_ne ((M.solve_set (allTo_in g)).symm.trans r)
    have hj : P j := Classical.byContradiction fun no =>
      out (.inl ⟨no, fun q => Nat.lt_irrefl _ (q ▸ l)⟩)
    exact (hs j hj fun q => out (.inr q)).trans (h.same j hj)

/-- **A NESS cause of `y` in `M` is blamed in every refinement without negation**, by all four
definitions. -/
theorem ness_cause_blamed {κ : Type} {N : Model U κ (fun _ => Bool)} {e : ι → κ}
    (neg : NoNegation M) (inp : OnlyInputs M y) (negN : NoNegation N)
    (inj : ∀ i j, e i = e j → i = j) (ref : Refines (W := fun _ => Bool) e N M)
    (h : Ness M u x y) (t : FourTests) : t.Blames N u (e x) (e y) := by
  obtain ⟨P, just, hx⟩ := (ness_iff_just neg inp).mp h
  exact ((just.decides neg inp hx).persists inj ref).blames negN t

/-- An input that does not have the value of `y` is blamed in no refinement without
negation. -/
theorem never_blamed {κ : Type} {N : Model U κ (fun _ => Bool)} {e : ι → κ}
    (negN : NoNegation N) (ref : Refines (W := fun _ => Bool) e N M)
    (ne : M.actual u x ≠ M.actual u y) (t : FourTests) : ¬ t.Blames N u (e x) (e y) :=
  negN.increasing.other_value (fun q => ne ((ref.actual u x).symm.trans
    (q.trans (ref.actual u y)))) t

/-- **The conditions on the set of all blamed inputs are necessary.** -/
theorem blamable_of_blamed {ν : Type} {N : Model U (ι ⊕ ν) (fun _ => Bool)} {C : ι → Prop}
    (neg : NoNegation M) (inp : OnlyInputs M y) (negN : NoNegation N)
    (ref : Refines (W := fun _ => Bool) Sum.inl N M) (hy : ¬ C y) {t : FourTests}
    (h : BlamedSet t N u y C) : Blamable M u y C := by
  refine ⟨fun i n => (h i fun q => Nat.lt_irrefl _ (q ▸ n.before)).mp
    (ness_cause_blamed neg inp negN inl_inj ref n t), fun i hi => ?_⟩
  exact Classical.byContradiction fun ne =>
    never_blamed negN ref ne t ((h i fun q => hy (q ▸ hi)).mpr hi)

end

/-! ## Models that are given by functions of states -/

/-- The value `p` if `Q` holds, and the opposite value if not. -/
noncomputable def valueIf (p : Bool) (Q : Prop) : Bool := if Q then p else !p

/-- This value is `p` if and only if `Q` holds. -/
theorem valueIf_iff {p : Bool} {Q : Prop} : valueIf p Q = p ↔ Q :=
  ⟨fun h => Classical.byContradiction fun n => not_self_ne ((ite_eq_right n).symm.trans h),
    fun h => ite_eq_left h⟩

section

variable {U κ : Type} {rank : κ → Nat} {f : U → κ → (κ → Bool) → Bool} {u : U}

/-- The model in which `k` has the equation `f u k`. This function gets a state of all
variables. In it, the variables that are not before `k` have the value `0`. -/
def fromStates (rank : κ → Nat) (f : U → κ → (κ → Bool) → Bool) :
    Model U κ (fun _ => Bool) where
  rank := rank
  eqn u k a := f u k fun j => if l : rank j < rank k then a j l else false

/-- The equation of a variable that is not set, if its function depends only on the variables
before it. -/
theorem fromStates_solve (early : ∀ u k s s', (∀ j, rank j < rank k → s j = s' j) →
    f u k s = f u k s') {d : Act (fun _ : κ => Bool)} {k : κ} (h : d k = none) :
    (fromStates rank f).solve u d k = f u k ((fromStates rank f).solve u d) :=
  ((fromStates rank f).solve_free h).trans (early u k _ _ fun _ l => dite_eq_left l)

/-- When the equations are increasing. In each context we may look at one of the two values,
and show that no function loses it if no variable does. -/
theorem fromStates_increasing (p : U → Bool) (up : ∀ u k s s', (∀ j, s j = p u → s' j = p u) →
    f u k s = p u → f u k s' = p u) : Increasing (fromStates rank f) := by
  have key : ∀ u k (a b : (j : κ) → rank j < rank k → Bool), (∀ j l, a j l = p u → b j l = p u) →
      (fromStates rank f).eqn u k a = p u → (fromStates rank f).eqn u k b = p u := by
    refine fun u k a b le => up u k _ _ fun j q => ?_
    by_cases l : rank j < rank k
    · exact (dite_eq_left l).trans (le j l ((dite_eq_left l).symm.trans q))
    · exact (dite_eq_right l).trans ((dite_eq_right l).symm.trans q)
  intro u k a b le q
  cases hp : p u with
  | true =>
    exact (key u k a b (fun j l r => (le j l (r.trans hp)).trans hp.symm)
      (q.trans hp.symm)).trans hp
  | false =>
    refine Classical.byContradiction fun n => ?_
    have back := key u k b a (fun j l r => ?_) ((Bool.eq_false_iff.mpr n).trans hp.symm)
    · exact Bool.noConfusion (q.symm.trans (back.trans hp))
    · refine Eq.trans (Bool.eq_false_iff.mpr fun s => ?_) hp.symm
      exact Bool.noConfusion ((le j l s).symm.trans (r.trans hp))

/-- If an equation reads `x`, then its function tells apart two states that differ only
at `x`. -/
theorem fromStates_reads {k x : κ} (r : Reads (fromStates rank f) u k x) :
    ∃ s s' : κ → Bool, (∀ j, j ≠ x → s j = s' j) ∧ f u k s ≠ f u k s' := by
  obtain ⟨a, a', same, ne⟩ := r
  refine ⟨_, _, fun j q => ?_, ne⟩
  by_cases l : rank j < rank k
  · exact (dite_eq_left l).trans ((same j l q).trans (dite_eq_left l).symm)
  · simp only [dite_eq_right l]

end

/-! ## The model with three gates -/

section

variable {U ι : Type}

/-- When the gates `T`, `U` and `K` open. The state `s` gives the values of the inputs, and `p`
is the actual value of `y`. -/
def Opens (M : Model U ι (fun _ => Bool)) (u : U) (y : ι) (C : ι → Prop) (s : ι → Bool)
    (g : Fin 3) : Prop :=
  match g with
  | 0 => M.eqn u y (fun j _ => if Ness M u j y then s j else !M.actual u y) = M.actual u y
  | 1 => M.eqn u y (fun j _ => s j) = M.actual u y ∧
      ∃ i, s i = M.actual u y ∧ M.actual u i ≠ M.actual u y
  | 2 => ∀ i, C i → s i = M.actual u y

/-- The values of the inputs in a state of all variables. No equation reads the value at the
place of `y`. -/
noncomputable def inputsOf (M : Model U ι (fun _ => Bool)) (u : U) (y : ι)
    (s : ι ⊕ Fin 3 → Bool) : ι → Bool :=
  fun i => if i = y then !M.actual u y else s (.inl i)

/-- The order in the model with three gates: first the inputs, then the gates, then `y`. -/
noncomputable def gatedRank (y : ι) : ι ⊕ Fin 3 → Nat
  | .inl i => if i = y then 2 else 0
  | .inr _ => 1

/-- The functions of the model with three gates. The inputs keep their actual values. -/
noncomputable def gatedValue (M : Model U ι (fun _ => Bool)) (y : ι) (C : U → ι → Prop) (u : U)
    (k : ι ⊕ Fin 3) (s : ι ⊕ Fin 3 → Bool) : Bool :=
  match k with
  | .inl i => if i = y then valueIf (M.actual u y) (∃ g, s (.inr g) = M.actual u y)
      else M.actual u i
  | .inr g => valueIf (M.actual u y) (Opens M u y (C u) (inputsOf M u y s) g)

/-- **The model with the three gates** `T`, `U` and `K`. -/
noncomputable def gated (M : Model U ι (fun _ => Bool)) (y : ι) (C : U → ι → Prop) :
    Model U (ι ⊕ Fin 3) (fun _ => Bool) := fromStates (gatedRank y) (gatedValue M y C)

variable {M : Model U ι (fun _ => Bool)} {y i : ι} {C : U → ι → Prop} {u : U}
  {d : Act (fun _ : ι ⊕ Fin 3 => Bool)} {g : Fin 3}

/-- The functions depend only on earlier variables. -/
theorem gatedValue_early (u : U) (k : ι ⊕ Fin 3) (s s' : ι ⊕ Fin 3 → Bool)
    (same : ∀ j, gatedRank y j < gatedRank y k → s j = s' j) :
    gatedValue M y C u k s = gatedValue M y C u k s' := by
  cases k with
  | inl i =>
    by_cases q : i = y
    · have r : gatedRank y (.inl i) = 2 := ite_eq_left q
      have e : ∀ g, s (.inr g) = s' (.inr g) := fun g =>
        same _ (by rw [r]; exact Nat.lt_succ_self 1)
      simp only [gatedValue, e]
    · exact (ite_eq_right q).trans (ite_eq_right q).symm
  | inr g =>
    have e : inputsOf M u y s = inputsOf M u y s' := by
      funext i
      by_cases q : i = y
      · exact (ite_eq_left q).trans (ite_eq_left q).symm
      · have r : gatedRank y (.inl i) = 0 := ite_eq_right q
        exact (ite_eq_right q).trans ((same _ (by rw [r]; exact Nat.zero_lt_one)).trans
          (ite_eq_right q).symm)
    simp only [gatedValue, e]

/-- An input that nobody sets has its actual value. -/
theorem gated_input (q : i ≠ y) (h : d (.inl i) = none) :
    (gated M y C).solve u d (.inl i) = M.actual u i :=
  (fromStates_solve gatedValue_early h).trans (ite_eq_right q)

/-- If nobody sets `y`, it has the value `p` when some gate has it. -/
theorem gated_outcome (h : d (.inl y) = none) : (gated M y C).solve u d (.inl y) =
    valueIf (M.actual u y) (∃ g, (gated M y C).solve u d (.inr g) = M.actual u y) :=
  (fromStates_solve gatedValue_early h).trans (ite_eq_left rfl)

/-- If nobody sets a gate, it has the value `p` when it opens. -/
theorem gated_gate (h : d (.inr g) = none) : (gated M y C).solve u d (.inr g) =
    valueIf (M.actual u y) (Opens M u y (C u) (inputsOf M u y ((gated M y C).solve u d)) g) :=
  fromStates_solve gatedValue_early h

/-- No gate closes if no input loses the value `p`. -/
theorem Opens.up (inc : Increasing M) {C : ι → Prop} {s s' : ι → Bool}
    (le : ∀ i, s i = M.actual u y → s' i = M.actual u y) (h : Opens M u y C s g) :
    Opens M u y C s' g := by
  match g, h with
  | 0, h =>
    refine inc.up _ (fun j _ q => ?_) h
    by_cases n : Ness M u j y
    · exact (ite_eq_left n).trans (le j ((ite_eq_left n).symm.trans q))
    · exact absurd ((ite_eq_right n).symm.trans q) fun r => not_self_ne r
  | 1, ⟨h, i, hi, ne⟩ => exact ⟨inc.up _ (fun j _ q => le j q) h, i, le i hi, ne⟩
  | 2, h => exact fun i hi => le i (h i hi)

/-- The model with three gates is without negation. -/
theorem gated_noNegation (neg : NoNegation M) : NoNegation (gated M y C) := by
  constructor
  · obtain ⟨l, all⟩ := neg.finite
    refine ⟨l.map .inl ++ (List.finRange 3).map .inr, ?_⟩
    rintro (i | g)
    · exact List.mem_append_left _ (List.mem_map_of_mem (all i))
    · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange g))
  · refine fromStates_increasing (fun u => M.actual u y) fun u k s s' le => ?_
    cases k with
    | inl i =>
      by_cases q : i = y
      · intro h
        obtain ⟨g, hg⟩ := valueIf_iff.mp ((ite_eq_left q).symm.trans h)
        exact (ite_eq_left q).trans (valueIf_iff.mpr ⟨g, le _ hg⟩)
      · exact fun h => (ite_eq_right q).trans ((ite_eq_right q).symm.trans h)
    | inr g =>
      refine fun h => valueIf_iff.mpr ((valueIf_iff.mp h).up neg.increasing fun i r => ?_)
      by_cases q : i = y
      · exact (ite_eq_left q).trans ((ite_eq_left q).symm.trans r)
      · exact (ite_eq_right q).trans (le _ ((ite_eq_right q).symm.trans r))

/-- **Together the gates do what the old equation does.** Some gate opens if and only if the
old equation gives `y` its actual value. -/
theorem some_gate_opens (neg : NoNegation M) {C : ι → Prop} (hC : Blamable M u y C)
    (s : ι → Bool) : (∃ g, Opens M u y C s g) ↔ M.eqn u y (fun j _ => s j) = M.actual u y := by
  have inc := neg.increasing
  constructor
  · rintro ⟨g, h⟩
    match g, h with
    | 0, h =>
      refine inc.up _ (fun j _ q => ?_) h
      by_cases n : Ness M u j y
      · exact (ite_eq_left n).symm.trans q
      · exact absurd ((ite_eq_right n).symm.trans q) fun r => not_self_ne r
    | 1, h => exact h.1
    | 2, h =>
      obtain ⟨P, just⟩ := exists_just neg u y
      exact just.enough s fun i hi =>
        (h i (hC.1 i (just.direct hi).ness)).trans (just.same i hi).symm
  · intro h
    by_cases new : ∃ i, s i = M.actual u y ∧ M.actual u i ≠ M.actual u y
    · exact ⟨1, h, new⟩
    · -- the inputs that have the value `p` suffice, and so do the NESS causes among them
      have suf : Suffices M u (fun i => s i = M.actual u y) y := fun t ht =>
        inc.up _ (fun j _ q => (ht j q).trans
          (Classical.byContradiction fun ne => new ⟨j, q, ne⟩)) h
      obtain ⟨P, sub, just⟩ := suf.just neg
      exact ⟨0, just.enough _ fun i hi => (ite_eq_left (just.direct hi).ness).trans
        ((sub i hi).trans (just.same i hi).symm)⟩

/-- The model with three gates is a refinement. -/
theorem gated_refines (neg : NoNegation M) (inp : OnlyInputs M y)
    (hC : ∀ u, Blamable M u y (C u)) :
    Refines (W := fun _ => Bool) Sum.inl (gated M y C) M := by
  refine refines_of_equations (W := fun _ => Bool) fun u D new i free => ?_
  by_cases q : i = y
  · subst q
    have seen : M.eqn u i (fun j _ => inputsOf M u i ((gated M i C).solve u D) j) =
        M.eqn u i (fun j _ => (gated M i C).solve u D (.inl j)) := by
      congr 1
      funext j l
      exact ite_eq_right fun q => Nat.lt_irrefl _ (q ▸ l)
    have gates : (∃ g, (gated M i C).solve u D (.inr g) = M.actual u i) ↔
        M.eqn u i (fun j _ => (gated M i C).solve u D (.inl j)) = M.actual u i := by
      rw [← seen, ← some_gate_opens neg (hC u)]
      have one : ∀ g, (gated M i C).solve u D (.inr g) = M.actual u i ↔
          Opens M u i (C u) (inputsOf M u i ((gated M i C).solve u D)) g := fun g => by
        rw [gated_gate (new (.inr g) fun _ => nofun)]
        exact valueIf_iff
      exact ⟨fun ⟨g, h⟩ => ⟨g, (one g).mp h⟩, fun ⟨g, h⟩ => ⟨g, (one g).mpr h⟩⟩
    rw [gated_outcome free]
    by_cases h : M.eqn u i (fun j _ => (gated M i C).solve u D (.inl j)) = M.actual u i
    · rw [h]
      exact valueIf_iff.mpr (gates.mpr h)
    · rw [eq_not h]
      exact ite_eq_right fun q => h (gates.mp q)
  · rw [gated_input q free]
    exact (actual_eqn M u i).trans (inp.const neg q _ _)

/-- **No definition blames an input outside `C`.** If it has the value of `y`, only the gate `U`
reads it, and `U` is closed. -/
theorem gated_clears (neg : NoNegation M) (inp : OnlyInputs M y)
    (hC : ∀ u, Blamable M u y (C u)) (iy : i ≠ y) (hi : ¬ C u i) (t : FourTests) :
    ¬ t.Blames (gated M y C) u (.inl i) (.inl y) := by
  have ref := gated_refines neg inp hC
  have act : (gated M y C).actual u (.inl y) = M.actual u y := ref.actual u y
  by_cases same : M.actual u i = M.actual u y
  · suffices s : Screens (gated M y C) u (.inr 1) (.inl i) (.inl y) from
      s.clears (gated_noNegation neg).increasing t
    refine ⟨nofun, fun d h => (gated_input iy h).trans (gated_input iy rfl).symm, fun k r => ?_,
      fun q => ?_, fun d free q => ?_⟩
    · obtain ⟨s, s', eq, ne⟩ := fromStates_reads r
      -- an equation that treats the two states alike does not read `i`
      cases k with
      | inl j =>
        refine absurd ?_ ne
        have e : ∀ g, s (.inr g) = s' (.inr g) := fun g => eq _ nofun
        simp only [gatedValue, e]
      | inr g =>
        have e : ∀ j, j ≠ i → inputsOf M u y s j = inputsOf M u y s' j := by
          intro j q
          by_cases r : j = y
          · exact (ite_eq_left r).trans (ite_eq_left r).symm
          · exact (ite_eq_right r).trans ((eq _ fun h => q (Sum.inl.inj h)).trans
              (ite_eq_right r).symm)
        match g, ne with
        | 0, ne =>
          refine absurd (congrArg (valueIf _) ?_) ne
          have e' : (fun j => if Ness M u j y then inputsOf M u y s j else !M.actual u y) =
              fun j => if Ness M u j y then inputsOf M u y s' j else !M.actual u y := by
            funext j
            by_cases n : Ness M u j y
            · exact (ite_eq_left n).trans ((e j fun q => hi (q ▸ (hC u).1 j n)).trans
                (ite_eq_left n).symm)
            · exact (ite_eq_right n).trans (ite_eq_right n).symm
          exact congrArg (fun s : ι → Bool => M.eqn u y (fun j _ => s j) = M.actual u y) e'
        | 1, _ => rfl
        | 2, ne =>
          refine absurd (congrArg (valueIf _) (propext ?_)) ne
          exact forall_congr' fun j => forall_congr' fun hj => by rw [e j fun q => hi (q ▸ hj)]
    · -- the gate `U` is closed
      rw [act, show (gated M y C).actual u (.inr 1) = _ from gated_gate rfl] at q
      obtain ⟨_, j, hj, ne⟩ := valueIf_iff.mp q
      by_cases r : j = y
      · exact ne (by rw [r])
      · exact ne ((gated_input r rfl).symm.trans ((ite_eq_right r).symm.trans hj))
    · rw [act] at q ⊢
      exact (gated_outcome free).trans (valueIf_iff.mpr ⟨1, q⟩)
  · exact never_blamed (gated_noNegation neg) ref same t

/-- **All four definitions blame every member of `C`.** If the gates `T` and `U` get the
opposite of `p`, then only `K` is left, and every member of `C` can close it. -/
theorem gated_decides (neg : NoNegation M) (inp : OnlyInputs M y)
    (hC : ∀ u, Blamable M u y (C u)) (iy : i ≠ y) (hy : ¬ C u y) (hi : C u i) :
    Decides (gated M y C) u (fun k => k = .inr 0 ∨ k = .inr 1) (.inl i) (.inl y) := by
  have act : (gated M y C).actual u (.inl y) = M.actual u y :=
    (gated_refines neg inp hC).actual u y
  have old_out : ∀ j : ι, ¬ ((Sum.inl j : ι ⊕ Fin 3) = .inr 0 ∨ (Sum.inl j : ι ⊕ Fin 3) = .inr 1) :=
    fun j => by simp
  have last_out : ¬ ((Sum.inr 2 : ι ⊕ Fin 3) = .inr 0 ∨ (Sum.inr 2 : ι ⊕ Fin 3) = .inr 1) := by
    simp
  refine ⟨old_out i, old_out y, fun q => iy (Sum.inl.inj q), ?_, ?_⟩
  · rw [act]
    refine (gated_outcome (allTo_out (old_out y))).trans (valueIf_iff.mpr ⟨2, ?_⟩)
    refine (gated_gate (allTo_out last_out)).trans (valueIf_iff.mpr fun j hj => ?_)
    have jy : j ≠ y := fun q => hy (q ▸ hj)
    exact (ite_eq_right jy).trans ((gated_input jy (allTo_out (old_out j))).trans
      ((hC u).2 j hj))
  · rw [act]
    let G : ι ⊕ Fin 3 → Prop := fun k => (k = .inr 0 ∨ k = .inr 1) ∨ k = .inl i
    intro q
    have q : (gated M y C).solve u (allTo G (!M.actual u y)) (.inl y) = M.actual u y := q
    have y_out : ¬ G (.inl y) := fun g =>
      g.elim (old_out y) fun q => iy (Sum.inl.inj q).symm
    have shut : ∀ k, G k → (gated M y C).solve u (allTo G (!M.actual u y)) k ≠ M.actual u y :=
      fun k g r => not_self_ne ((Model.solve_set _ (allTo_in g)).symm.trans r)
    obtain ⟨g, hg⟩ := valueIf_iff.mp ((gated_outcome (allTo_out y_out)).symm.trans q)
    match g, hg with
    | 0, hg => exact shut _ (.inl (.inl rfl)) hg
    | 1, hg => exact shut _ (.inl (.inr rfl)) hg
    | 2, hg =>
      have out : ¬ G (.inr 2) := fun g => g.elim last_out nofun
      have all := valueIf_iff.mp ((gated_gate (allTo_out out)).symm.trans hg)
      exact shut _ (.inr rfl) ((ite_eq_right iy).symm.trans (all i hi))

/-- **In the model with three gates, `C u` is the set of all blamed inputs**, in every context
and under all four definitions. -/
theorem gated_blames (neg : NoNegation M) (inp : OnlyInputs M y)
    (hC : ∀ u, ¬ C u y ∧ Blamable M u y (C u)) (t : FourTests) (u : U) :
    BlamedSet t (gated M y C) u y (C u) := fun _ iy =>
  ⟨fun b => Classical.byContradiction fun no =>
      gated_clears neg inp (fun u => (hC u).2) iy no t b,
    fun hi => (gated_decides neg inp (fun u => (hC u).2) iy (hC u).1 hi).blames
      (gated_noNegation neg) t⟩

end

/-! ## The three theorems -/

/-- **Blame without negation.** -/
theorem blame_without_negation : BlameWithoutNegation := by
  intro U ι M y neg inp
  have all : ∀ C : U → ι → Prop, (∀ u, ¬ C u y ∧ Blamable M u y (C u)) →
      ∃ N : Model U (ι ⊕ Fin 3) (fun _ => Bool), NoNegation N ∧
        Refines (W := fun _ => Bool) Sum.inl N M ∧
          ∀ (t : FourTests) (u : U), BlamedSet t N u y (C u) := fun C hC =>
    ⟨gated M y C, gated_noNegation neg, gated_refines neg inp fun u => (hC u).2,
      gated_blames neg inp hC⟩
  refine ⟨fun u C hy => ?_, all⟩
  have one : Blamable M u y C → ∃ N : Model U (ι ⊕ Fin 3) (fun _ => Bool), NoNegation N ∧
      Refines (W := fun _ => Bool) Sum.inl N M ∧ ∀ t : FourTests, BlamedSet t N u y C := by
    intro hC
    -- in the other contexts, take the NESS causes
    obtain ⟨N, negN, ref, h⟩ := all (fun u' => if u' = u then C else fun i => Ness M u' i y) (by
      intro u'
      by_cases q : u' = u
      · subst q
        rw [ite_eq_left rfl]
        exact ⟨hy, hC⟩
      · rw [ite_eq_right q]
        exact ⟨fun n => Nat.lt_irrefl _ n.before, fun _ n => n,
          fun _ n => neg.increasing.ness_same n⟩)
    refine ⟨N, negN, ref, fun t => ?_⟩
    have := h t u
    rwa [ite_eq_left rfl] at this
  refine ⟨fun t => ⟨fun ⟨ν, N, negN, ref, h⟩ => blamable_of_blamed neg inp negN ref hy h,
    fun hC => ?_⟩, one⟩
  obtain ⟨N, negN, ref, h⟩ := one hC
  exact ⟨Fin 3, N, negN, ref, h t⟩

/-- **Who is surely blamed.** -/
theorem surely_blamed : SurelyBlamed := by
  intro U ι M y u neg inp x xy
  refine ⟨ness_iff_just neg inp, fun t => ⟨fun h ν N negN ref =>
    ness_cause_blamed neg inp negN inl_inj ref h t, fun h => ?_⟩,
    fun ne t ν N negN ref => never_blamed negN ref ne t⟩
  obtain ⟨N, negN, ref, b⟩ := ((blame_without_negation U ι M y neg inp).1 u
    (fun i => Ness M u i y) fun n => Nat.lt_irrefl _ n.before).2
      ⟨fun _ n => n, fun _ n => neg.increasing.ness_same n⟩
  exact (b t x xy).mp (h _ N negN ref)

end WhichStep.Structural
