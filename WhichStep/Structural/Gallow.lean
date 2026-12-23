module

public import WhichStep.Structural.CounterfactualNess
public import WhichStep.Structural.GallowNetworks

/-! # Added variables decide the verdicts of Gallow's theory

This file proves the statements about refinements in `GallowStatement.lean`. They all use one
refinement, `throughCopies`. Every variable gets a copy, and the other variables read the copies in
place of the originals. Just before `y` there is a record of the copies, with one variable for each
entry, and then a last variable. It follows the old equation of `y` as long as the record is right,
and `y` just takes its value.

* Let the actual values of the added variables be at rest. A path that leaves a network at an old
  variable has to go through the copy of this variable. But then the network goes through this copy
  as well, because nothing else reads the old variable. So the path leaves the network at an added
  variable, and this variable has the least deviant value. So no causal network has such a path,
  and `x` alone could have changed `y` (`through_at_rest`).
* Let the actual values of the added variables be remarkable. The network from `x` through its copy,
  its entry in the record and the last variable to `y` is causal (`line_causal`). The entry then has
  its contrast and disagrees with the copy, which has its actual value for the last variable. A path
  outside of this network can only lead from the copy of `x` to the last variable.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-! ## The refinement -/

/-- The variables that `throughCopies` adds: a copy of every variable, a record of the copies, and
the value for `y`. -/
inductive Relay (ι : Type)
  /-- The copy of `i`. -/
  | copy (i : ι)
  /-- The entry for `i` in the record. -/
  | entry (i : ι)
  /-- The value for `y`. -/
  | value

/-- The values of the added variables. -/
abbrev RelayVal {ι : Type} (V : ι → Type) (y : ι) : Relay ι → Type
  | .copy i => V i
  | .entry i => V i
  | .value => V y

section

variable {U ι : Type} {V : ι → Type}

/-- **All arrows lead through added variables.** Every variable has a copy right after it. The other
variables read the copies in place of the originals. Just before `y` there is a record of the copies
of all variables before `y`, and then a variable that checks it. If the record agrees with the
copies, then this variable takes the value of the old equation of `y`. Otherwise it takes the value
`b`. The new equation of `y` copies it. -/
noncomputable def throughCopies (M : Model U ι V) (y : ι) (b : U → V y) :
    Model U (ι ⊕ Relay ι) (Sum.elim V (RelayVal V y)) where
  rank
    | .inl i => 4 * M.rank i + 2
    | .inr (.copy i) => 4 * M.rank i + 3
    | .inr (.entry _) => 4 * M.rank y
    | .inr .value => 4 * M.rank y + 1
  eqn u k a := match k, a with
    | .inl i, a =>
      if q : i = y then
        q ▸ a (.inr .value) (by show 4 * M.rank y + 1 < 4 * M.rank i + 2; rw [q]; omega)
      else M.eqn u i fun j l => a (.inr (.copy j))
        (by show 4 * M.rank j + 3 < 4 * M.rank i + 2; omega)
    | .inr (.copy i), a => a (.inl i) (Nat.lt_succ_self _)
    | .inr (.entry i), a =>
      if l : M.rank i < M.rank y then a (.inr (.copy i))
        (by show 4 * M.rank i + 3 < 4 * M.rank y; omega)
      else M.actual u i
    | .inr .value, a =>
      if ∀ (i : ι) (l : M.rank i < M.rank y),
          a (.inr (.entry i)) (Nat.lt_succ_self _) =
            a (.inr (.copy i)) (by show 4 * M.rank i + 3 < 4 * M.rank y + 1; omega)
      then M.eqn u y fun j l => a (.inr (.copy j))
        (by show 4 * M.rank j + 3 < 4 * M.rank y + 1; omega)
      else b u

variable {M : Model U ι V} {y : ι} {b : U → V y} {u : U}

/-! ### The equations in a given state -/

section

variable (S : (k : ι ⊕ Relay ι) → Sum.elim V (RelayVal V y) k)

/-- A copy follows its original. -/
theorem through_copy (i : ι) :
    (throughCopies M y b).eqn u (.inr (.copy i)) (fun k _ => S k) = S (.inl i) := rfl

/-- `y` takes the value of the last added variable. -/
theorem through_outcome :
    (throughCopies M y b).eqn u (.inl y) (fun k _ => S k) = S (.inr .value) :=
  dite_eq_left (show y = y from rfl)

/-- The other old variables read the copies. -/
theorem through_other {i : ι} (ne : i ≠ y) :
    (throughCopies M y b).eqn u (.inl i) (fun k _ => S k) =
      M.eqn u i fun j _ => S (.inr (.copy j)) :=
  dite_eq_right ne

/-- An entry of the record repeats the copy. -/
theorem through_entry (i : ι) :
    (throughCopies M y b).eqn u (.inr (.entry i)) (fun k _ => S k) =
      if M.rank i < M.rank y then S (.inr (.copy i)) else M.actual u i := rfl

/-- The value for `y`. It depends on the record and on the copies. -/
theorem through_value :
    (throughCopies M y b).eqn u (.inr .value) (fun k _ => S k) =
      (fun (r c : (i : ι) → V i) =>
        if ∀ i, M.rank i < M.rank y → r i = c i then M.eqn u y fun j _ => c j else b u)
        (fun i => S (.inr (.entry i))) fun i => S (.inr (.copy i)) := rfl

/-- If the record is right, then the value is the one of the old equation of `y`. -/
theorem through_right (h : ∀ i, M.rank i < M.rank y →
    S (.inr (.entry i)) = S (.inr (.copy i))) :
    (throughCopies M y b).eqn u (.inr .value) (fun k _ => S k) =
      M.eqn u y fun j _ => S (.inr (.copy j)) :=
  ite_eq_left h

/-- If the record is wrong about some copy, then the value is `b`. -/
theorem through_wrong {i : ι} (l : M.rank i < M.rank y)
    (h : S (.inr (.entry i)) ≠ S (.inr (.copy i))) :
    (throughCopies M y b).eqn u (.inr .value) (fun k _ => S k) = b u :=
  ite_eq_right fun q => h (q i l)

end

/-- The model is a refinement: as long as no added variable is set, every copy and the record are
right. -/
theorem through_refines (M : Model U ι V) (y : ι) (b : U → V y) :
    Refines (Sum.inl (α := ι)) (throughCopies M y b) M := by
  refine refines_of_olds fun u D new i free => ?_
  let S := (throughCopies M y b).solve u D
  have copy : ∀ j, S (.inr (.copy j)) = S (.inl j) := fun j =>
    (Model.solve_free _ (new (.copy j))).trans (through_copy _ j)
  have old : ∀ i, (M.eqn u i fun j _ => S (.inr (.copy j))) = M.eqn u i fun j _ => S (.inl j) :=
    fun i => congrArg (M.eqn u i) (funext fun j => funext fun _ => copy j)
  by_cases q : i = y
  · subst q
    refine (Model.solve_free _ free).trans ((through_outcome _).trans
      ((Model.solve_free _ (new .value)).trans ((through_right _ fun j l => ?_).trans (old i))))
    exact (Model.solve_free _ (new (.entry j))).trans ((through_entry _ j).trans (ite_eq_left l))
  · exact (Model.solve_free _ free).trans ((through_other _ q).trans (old i))

/-! ### The actual values -/

/-- The actual values of the old variables. -/
theorem through_actual (i : ι) : (throughCopies M y b).actual u (.inl i) = M.actual u i :=
  (through_refines M y b).actual u i

/-- The actual value of a copy. -/
theorem through_actual_copy (i : ι) :
    (throughCopies M y b).actual u (.inr (.copy i)) = M.actual u i :=
  (actual_eqn _ u _).trans ((through_copy _ i).trans (through_actual i))

/-- The record contains the actual values. -/
theorem through_actual_entry (i : ι) :
    (throughCopies M y b).actual u (.inr (.entry i)) = M.actual u i := by
  refine (actual_eqn _ u _).trans ((through_entry _ i).trans ?_)
  by_cases l : M.rank i < M.rank y
  · exact (ite_eq_left l).trans (through_actual_copy i)
  · exact ite_eq_right l

/-- The actual value of the last added variable is the one of `y`. -/
theorem through_actual_value :
    (throughCopies M y b).actual u (.inr .value) = M.actual u y :=
  (through_outcome _).symm.trans ((actual_eqn _ u _).symm.trans (through_actual y))

/-! ### The arrows -/

/-- **All arrows of the model.** An old variable is read by its copy alone. A copy is read neither
by `y` nor by another copy. The record is read by the last added variable alone, and this variable
is read by `y` alone. -/
theorem through_arrows {j k : ι ⊕ Relay ι} (h : Reads (throughCopies M y b) u k j) :
    (∃ i, j = .inl i ∧ k = .inr (.copy i)) ∨
    ((∃ i, j = .inr (.copy i)) ∧ k ≠ .inl y ∧ ∀ i, k ≠ .inr (.copy i)) ∨
    ((∃ i, j = .inr (.entry i)) ∧ k = .inr .value) ∨ (j = .inr .value ∧ k = .inl y) := by
  obtain ⟨s, t, same, ne⟩ := reads_iff.mp h
  refine Classical.byContradiction fun no => ne ?_
  match k with
  | .inl i =>
    by_cases q : i = y
    · subst q
      exact (through_outcome s).trans
        ((same _ fun e => no (.inr (.inr (.inr ⟨e.symm, rfl⟩)))).trans (through_outcome t).symm)
    · refine (through_other s q).trans (Eq.trans ?_ (through_other t q).symm)
      exact congrArg (M.eqn u i) (funext fun j => funext fun _ => same _ fun e =>
        no (.inr (.inl ⟨⟨j, e.symm⟩, inl_ne_inl q, fun _ => inl_ne_inr⟩)))
  | .inr (.copy i) => exact same (.inl i) fun e => no (.inl ⟨i, e.symm, rfl⟩)
  | .inr (.entry i) =>
    refine (through_entry s i).trans (Eq.trans ?_ (through_entry t i).symm)
    rw [same (.inr (.copy i)) fun e => no (.inr (.inl ⟨⟨i, e.symm⟩, inr_ne_inl, by simp⟩))]
  | .inr .value =>
    refine (through_value s).trans (Eq.trans ?_ (through_value t).symm)
    have copies : (fun i => s (.inr (.copy i)) : (i : ι) → V i) = fun i => t (.inr (.copy i)) :=
      funext fun i => same _ fun e => no (.inr (.inl ⟨⟨i, e.symm⟩, inr_ne_inl, by simp⟩))
    have record : (fun i => s (.inr (.entry i)) : (i : ι) → V i) = fun i => t (.inr (.entry i)) :=
      funext fun i => same _ fun e => no (.inr (.inr (.inl ⟨⟨i, e.symm⟩, rfl⟩)))
    rw [copies, record]

/-! ## The added variables are at rest -/

variable {dev : Deviance V} {x : ι}

/-- **At rest, only a change of `x` alone counts.** -/
theorem through_at_rest (fin : FiniteBefore (throughCopies M y b))
    (h : GallowCause (throughCopies M y b) (withGrades dev (atRest (throughCopies M y b) u)) u
      (.inl x) (.inl y)) : CanChange M u (fun k => k = x) y := by
  obtain ⟨_, _, n, c, h, _⟩ := h
  refine (canChange_single inl_inj (through_refines M y b)).mp
    (h.alone fin fun d r hd hr out => ?_)
  obtain ⟨l, ⟨reads, off⟩, _⟩ := path_first out
  match d with
  | .inr a =>
    -- the actual value of an added variable is not more deviant than its contrast
    have deviant : atRest (throughCopies M y b) u a (c (.inr a)) <
        atRest (throughCopies M y b) u a ((throughCopies M y b).actual u (.inr a)) :=
      (h.deviant _ _ hd hr out).1
    rw [show atRest (throughCopies M y b) u a ((throughCopies M y b).actual u (.inr a)) = 0 from
      ite_eq_left rfl] at deviant
    exact Nat.not_lt_zero _ deviant
  | .inl i =>
    -- the network goes on from `i` to its copy, like every path
    have next : ∀ {k}, Reads (throughCopies M y b) u k (.inl i) → k = .inr (.copy i) := by
      intro k reads
      rcases through_arrows reads with ⟨i', e, q⟩ | ⟨⟨_, e⟩, _⟩ | ⟨⟨_, e⟩, _⟩ | ⟨e, _⟩
      · obtain rfl := Sum.inl.inj e
        exact q
      all_goals exact absurd e inl_ne_inr
    rcases h.toward hd with q | path
    · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (q ▸ out.before) (h.high hr))
    · obtain ⟨k, hk, _⟩ := path_first path
      obtain rfl := next (h.arrows _ _ hk)
      obtain rfl := next reads
      exact off hk

/-! ## The added variables are remarkable -/

/-- The network from `x` through its copy, its entry in the record and the last added variable to
`y`. -/
inductive Line (x y : ι) : ι ⊕ Relay ι → ι ⊕ Relay ι → Prop
  | copy : Line x y (.inl x) (.inr (.copy x))
  | entry : Line x y (.inr (.copy x)) (.inr (.entry x))
  | value : Line x y (.inr (.entry x)) (.inr .value)
  | outcome : Line x y (.inr .value) (.inl y)

/-- The contrasts on this network: `v` for `x`, its copy and its entry, and `w` for `y` and the last
added variable. -/
noncomputable def lineContrast (M : Model U ι V) (u : U) (x y : ι) (v : V x) (w : V y) :
    (k : ι ⊕ Relay ι) → Sum.elim V (RelayVal V y) k
  | .inl i => change (change (M.actual u) y w) x v i
  | .inr (.copy i) => change (M.actual u) x v i
  | .inr (.entry i) => change (M.actual u) x v i
  | .inr .value => w

/-- The variables on this network. -/
theorem Line.on {k : ι ⊕ Relay ι} (h : OnNetwork (Line x y) k) :
    k = .inl x ∨ k = .inr (.copy x) ∨ k = .inr (.entry x) ∨ k = .inr .value ∨ k = .inl y := by
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h <;> simp

/-- The arrows of this network are arrows of the model. -/
theorem Line.arrows (l : M.rank x < M.rank y) (hb : b u ≠ M.actual u y) {v : V x}
    (hv : v ≠ M.actual u x) {j k : ι ⊕ Relay ι} (h : Line x y j k) :
    Reads (throughCopies M y b) u k j := by
  let S := (throughCopies M y b).actual u
  cases h with
  | copy =>
    refine Reads.of_states (s := change S (.inl x) v) (s' := S) (fun i h => change_other _ _ h)
      fun q => hv ?_
    exact (change_same S (.inl x) v).symm.trans
      ((through_copy _ x).symm.trans (q.trans ((through_copy _ x).trans (through_actual x))))
  | entry =>
    refine Reads.of_states (s := change S (.inr (.copy x)) v) (s' := S)
      (fun i h => change_other _ _ h) fun q => hv ?_
    have at_s := (through_entry (M := M) (b := b) (u := u) (change S (.inr (.copy x)) v) x).trans
      ((ite_eq_left l).trans (change_same S (.inr (.copy x)) v))
    have at_S := (through_entry (M := M) (b := b) (u := u) S x).trans
      ((ite_eq_left l).trans (through_actual_copy x))
    exact at_s.symm.trans (q.trans at_S)
  | value =>
    refine Reads.of_states (s := change S (.inr (.entry x)) v) (s' := S)
      (fun i h => change_other _ _ h) fun q => hb ?_
    have at_copy := change_other S (x := .inr (.entry x)) (k := .inr (.copy x)) v (by simp)
    have wrong := through_wrong (b := b) (u := u) (change S (.inr (.entry x)) v) l fun q => hv
      ((change_same S (.inr (.entry x)) v).symm.trans
        (q.trans (at_copy.trans (through_actual_copy x))))
    exact wrong.symm.trans (q.trans ((actual_eqn _ u _).symm.trans through_actual_value))
  | outcome =>
    refine Reads.of_states (s := change S (.inr .value) (b u)) (s' := S)
      (fun i h => change_other _ _ h) fun q => hb ?_
    exact (change_same S (.inr .value) (b u)).symm.trans ((through_outcome _).symm.trans
      (q.trans ((through_outcome _).trans through_actual_value)))

/-- An added variable whose contrast is not its actual value has a more deviant actual value. -/
theorem remarkable_deviant {ν : Type} {V' : ν → Type} {N : Model U (ι ⊕ ν) (Sum.elim V V')} {a : ν}
    {v : V' a} (h : v ≠ N.actual u (.inr a)) :
    withGrades dev (remarkable N u) (.inr a) (N.actual u (.inr a)) v := by
  show remarkable N u a v < remarkable N u a (N.actual u (.inr a))
  rw [show remarkable N u a v = 0 from ite_eq_right h,
    show remarkable N u a (N.actual u (.inr a)) = 1 from ite_eq_left rfl]
  exact Nat.one_pos

/-- **The network is causal** if the added variables are remarkable. -/
theorem line_causal (l : M.rank x < M.rank y) (hb : b u ≠ M.actual u y) {v : V x}
    (hv : v ≠ M.actual u x) :
    CausalNetwork (throughCopies M y b) (withGrades dev (remarkable (throughCopies M y b) u)) u
      (.inl x) (.inl y) (Line x y) (lineContrast M u x y v (b u)) := by
  have yx : y ≠ x := fun q => Nat.lt_irrefl _ (q ▸ l)
  have arrows : ∀ j k, Line x y j k → Reads (throughCopies M y b) u k j :=
    fun _ _ h => h.arrows l hb hv
  have down : ∀ j k, Line x y j k →
      (throughCopies M y b).rank j < (throughCopies M y b).rank k := fun j k h =>
    (arrows j k h).before
  have end_ : lineContrast M u x y v (b u) (.inl y) = b u :=
    (change_other _ v yx).trans (change_same _ y (b u))
  have new : change (M.actual u) x v x = v := change_same (M.actual u) x v
  -- the network leads from every variable on it to `y`, and from `x` to it
  have p₃ : Relation.TransGen (Line x y) (.inr .value) (.inl y) := .single .outcome
  have p₂ : Relation.TransGen (Line x y) (.inr (.entry x)) (.inl y) := path_cons .value (.inr p₃)
  have p₁ : Relation.TransGen (Line x y) (.inr (.copy x)) (.inl y) := path_cons .entry (.inr p₂)
  have high : ∀ {k}, OnNetwork (Line x y) k →
      (throughCopies M y b).rank k ≤ (throughCopies M y b).rank (.inl y) := by
    intro k hk
    have := fun {k} => path_rank (l := .inl y) (j := k) (throughCopies M y b).rank down
    rcases Line.on hk with rfl | rfl | rfl | rfl | rfl
    · exact Nat.le_of_lt (this (path_cons .copy (.inr p₁)))
    · exact Nat.le_of_lt (this p₁)
    · exact Nat.le_of_lt (this p₂)
    · exact Nat.le_of_lt (this p₃)
    · exact Nat.le_refl _
  have low : ∀ {k}, OnNetwork (Line x y) k →
      (throughCopies M y b).rank (.inl x) ≤ (throughCopies M y b).rank k := by
    intro k hk
    have r₁ := down _ _ (Line.copy (x := x) (y := y))
    have r₂ := Nat.lt_trans r₁ (down _ _ (Line.entry (x := x) (y := y)))
    have r₃ := Nat.lt_trans r₂ (down _ _ (Line.value (x := x) (y := y)))
    rcases Line.on hk with rfl | rfl | rfl | rfl | rfl
    · exact Nat.le_refl _
    · exact Nat.le_of_lt r₁
    · exact Nat.le_of_lt r₂
    · exact Nat.le_of_lt r₃
    · exact Nat.le_of_lt (Nat.lt_trans r₃ (down _ _ (Line.outcome (x := x) (y := y))))
  refine ⟨arrows, fun j k h => ?_, ⟨down, fun j k h => ?_, ⟨_, .outcome⟩, fun k ⟨j, h⟩ => ?_,
    fun q => hb (end_.symm.trans (q.trans (through_actual y)))⟩, fun d r hd hr out => ?_⟩
  · cases h with
    | copy => exact .inr p₁
    | entry => exact .inr p₂
    | value => exact .inr p₃
    | outcome => exact .inl rfl
  · cases h with
    | copy => exact .inl rfl
    | entry => exact .inr ⟨_, .copy⟩
    | value => exact .inr ⟨_, .entry⟩
    | outcome => exact .inr ⟨_, .value⟩
  · -- the contrasts follow from the one of `x`
    let S : (k' : ι ⊕ Relay ι) → Sum.elim V (RelayVal V y) k' := fun j =>
      if Line x y j k then lineContrast M u x y v (b u) j else (throughCopies M y b).actual u j
    cases h with
    | copy =>
      exact new.trans ((change_same _ x v).symm.trans
        ((ite_eq_left (Line.copy (x := x) (y := y))).symm.trans (through_copy S x).symm))
    | entry =>
      exact ((through_entry S x).trans ((ite_eq_left l).trans (ite_eq_left Line.entry))).symm
    | value =>
      refine (through_wrong (b := b) (u := u) S l fun q => hv ?_).symm
      have at_entry : S (.inr (.entry x)) = v := (ite_eq_left Line.value).trans new
      have at_copy : S (.inr (.copy x)) = M.actual u x :=
        (ite_eq_right (fun h => nomatch h)).trans (through_actual_copy x)
      exact at_entry.symm.trans (q.trans at_copy)
    | outcome => exact end_.trans ((ite_eq_left Line.outcome).symm.trans (through_outcome S).symm)
  · -- where a path outside of the network starts and ends
    obtain ⟨k, ⟨reads, off⟩, _⟩ := path_first out
    obtain ⟨j, ⟨reads', off'⟩, _⟩ := path_last out
    have up := out.before
    constructor
    · rcases Line.on hd with rfl | rfl | rfl | rfl | rfl
      · -- only the copy of `x` reads `x`
        rcases through_arrows reads with ⟨_, e, q⟩ | ⟨⟨_, e⟩, _⟩ | ⟨⟨_, e⟩, _⟩ | ⟨e, _⟩
        · obtain rfl := Sum.inl.inj e
          exact absurd (q ▸ .copy) off
        all_goals exact absurd e inl_ne_inr
      · exact remarkable_deviant fun q => hv (new.symm.trans (q.trans (through_actual_copy x)))
      · exact remarkable_deviant fun q => hv (new.symm.trans (q.trans (through_actual_entry x)))
      · exact remarkable_deviant fun q => hb (q.trans through_actual_value)
      · -- nothing on the network comes after `y`
        exact absurd up (Nat.not_lt.mpr (high hr))
    · rcases Line.on hr with rfl | rfl | rfl | rfl | rfl
      · -- nothing on the network comes before `x`
        exact absurd up (Nat.not_lt.mpr (low hd))
      · exact remarkable_deviant fun q => hv (new.symm.trans (q.trans (through_actual_copy x)))
      · exact remarkable_deviant fun q => hv (new.symm.trans (q.trans (through_actual_entry x)))
      · exact remarkable_deviant fun q => hb (q.trans through_actual_value)
      · -- `y` reads the last added variable alone
        rcases through_arrows reads' with ⟨_, _, q⟩ | ⟨_, ne, _⟩ | ⟨_, q⟩ | ⟨e, _⟩
        · exact absurd q inl_ne_inr
        · exact absurd rfl ne
        · exact absurd q inl_ne_inr
        · exact absurd (e ▸ .outcome) off'

/-- **The network is minimal**, because it is a single path. -/
theorem line_minimal (dev : Deviance (Sum.elim V (RelayVal V y))) :
    MinimalNetwork (throughCopies M y b) dev u (.inl x) (.inl y) (Line x y) := by
  intro n c h sub j k arrow
  -- the last arrow leads from the last added variable to `y`, and so on back to `x`
  have a₄ : n (.inr .value) (.inl y) := by
    obtain ⟨j, hj⟩ := h.network.arrives
    cases sub _ _ hj with
    | outcome => exact hj
  have a₃ : n (.inr (.entry x)) (.inr .value) := by
    rcases h.network.start _ _ a₄ with e | ⟨j, hj⟩
    · exact absurd e inr_ne_inl
    · cases sub _ _ hj with
      | value => exact hj
  have a₂ : n (.inr (.copy x)) (.inr (.entry x)) := by
    rcases h.network.start _ _ a₃ with e | ⟨j, hj⟩
    · exact absurd e inr_ne_inl
    · cases sub _ _ hj with
      | entry => exact hj
  have a₁ : n (.inl x) (.inr (.copy x)) := by
    rcases h.network.start _ _ a₂ with e | ⟨j, hj⟩
    · exact absurd e inr_ne_inl
    · cases sub _ _ hj with
      | copy => exact hj
  cases arrow with
  | copy => exact a₁
  | entry => exact a₂
  | value => exact a₃
  | outcome => exact a₄

/-- **Remarkable added variables make `x` a cause of `y`**, with any contrast `v` of `x` other than
the actual value and with the contrast `b` of `y`. -/
theorem through_remarkable (l : M.rank x < M.rank y) (hb : b u ≠ M.actual u y) {v : V x}
    (hv : v ≠ M.actual u x) :
    CausesRather (throughCopies M y b) (withGrades dev (remarkable (throughCopies M y b) u)) u
      (.inl x) (.inl y) v (b u) :=
  have yx : y ≠ x := fun q => Nat.lt_irrefl _ (q ▸ l)
  ⟨_, _, line_causal l hb hv, line_minimal _, change_same _ x v,
    (change_other _ v yx).trans (change_same _ y (b u))⟩

end

/-! ## The statements -/

section

variable {U ι : Type} {V : ι → Type}

/-- The added variables form a finite list. -/
theorem relay_finite {l : List ι} (all : ∀ i, i ∈ l) : ∀ a : Relay ι,
    a ∈ Relay.value :: (l.map .copy ++ l.map .entry)
  | .copy i => .tail _ (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i, all i, rfl⟩)))
  | .entry i => .tail _ (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i, all i, rfl⟩)))
  | .value => .head _

/-- A finite list of the old variables and one of the added ones give a list of all variables. -/
theorem sum_finite {ν : Type} (h : ∃ l : List ι, ∀ i, i ∈ l) (h' : ∃ l : List ν, ∀ a, a ∈ l) :
    ∃ l : List (ι ⊕ ν), ∀ k, k ∈ l := by
  obtain ⟨⟨l, all⟩, ⟨l', all'⟩⟩ := And.intro h h'
  exact ⟨l.map .inl ++ l'.map .inr, fun
    | .inl i => List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i, all i, rfl⟩))
    | .inr a => List.mem_append.mpr (.inr (List.mem_map.mpr ⟨a, all' a, rfl⟩))⟩

/-- **One refinement, and the grades decide.** -/
theorem grades_decide : GradesDecide := by
  intro U ι V M y b size
  have size' : ∃ l : List (Relay ι), ∀ a, a ∈ l := by
    obtain ⟨l, all⟩ := size
    exact ⟨_, relay_finite all⟩
  have both := sum_finite size size'
  refine ⟨Relay ι, RelayVal V y, throughCopies M y b, size', through_refines M y b,
    fun u dev x xy => ⟨⟨fun h => ?_, fun alone => ?_⟩, fun l hb v hv => through_remarkable l hb hv⟩⟩
  · obtain ⟨l, all⟩ := both
    exact through_at_rest (finiteBefore_of_list _ l all) h
  · exact alone_gallow both _ (fun q => xy (Sum.inl.inj q))
      ((canChange_single inl_inj (through_refines M y b)).mpr alone)

/-- **When a verdict of Gallow's theory is final.** -/
theorem gallow_final : GallowFinal := by
  intro U ι V M dev u x y size l ⟨a, ha⟩ ⟨w, hw⟩
  have xy : x ≠ y := fun q => Nat.lt_irrefl _ (q ▸ l)
  have here : CanChange M u (fun k => k = x) y → GallowCause M dev u x y :=
    alone_gallow size dev xy
  refine ⟨⟨fun final => Classical.byContradiction fun cannot => ?_, fun alone => ?_⟩, here⟩
  · obtain ⟨ν, V', N, size', ref, decide_⟩ := grades_decide U ι V M y (fun _ => w) size
    obtain ⟨rest, remark⟩ := decide_ u dev x xy
    by_cases h : GallowCause M dev u x y
    · exact final ⟨ν, V', N, _, size', ref, fun q => cannot (rest.mp (q.mpr h))⟩
    · exact final ⟨ν, V', N, _, size', ref, fun q => h (q.mp ⟨a, w, remark l hw a ha⟩)⟩
  · rintro ⟨ν, V', N, grade, size', ref, differ⟩
    exact differ ⟨fun _ => here alone, fun _ => alone_gallow (sum_finite size size') _
      (fun q => xy (Sum.inl.inj q)) ((canChange_single inl_inj ref).mpr alone)⟩

/-- **Three verdicts that stay open.** -/
theorem verdicts_stay_open : VerdictsStayOpen := by
  intro t U ι V M dev u x y size l hx hy cannot
  have one : ∃ l : List Unit, ∀ a, a ∈ l := ⟨[()], fun _ => List.mem_singleton.mpr rfl⟩
  have two : ∃ l : List Bool, ∀ a, a ∈ l := ⟨[false, true], by decide⟩
  match t with
  | .activeRoutes =>
    exact ⟨⟨_, _, checked M y, fun _ _ => 0, one, checked_refines M y, checked_active l hx hy⟩,
      ⟨_, _, followBoth M y, fun _ _ => 0, two, followBoth_refines M y,
        followBoth_clears M u x y⟩⟩
  | .counterfactualNess =>
    exact ⟨⟨_, _, followSecond M y, fun _ _ => 0, two, followSecond_refines M y,
        followSecond_blames l hx hy⟩,
      ⟨_, _, checked M y, fun _ _ => 0, one, checked_refines M y,
        fun h => cannot (checked_alone h)⟩⟩
  | .causalNetworks =>
    obtain ⟨⟨a, ha⟩, ⟨w, hw⟩⟩ := And.intro hx hy
    have xy : x ≠ y := fun q => Nat.lt_irrefl _ (q ▸ l)
    obtain ⟨ν, V', N, size', ref, decide_⟩ := grades_decide U ι V M y (fun _ => w) size
    obtain ⟨rest, remark⟩ := decide_ u dev x xy
    exact ⟨⟨ν, V', N, _, size', ref, a, w, remark l hw a ha⟩,
      ⟨ν, V', N, _, size', ref, fun h => cannot (rest.mp h)⟩⟩

/-- **Productive causes.** -/
theorem productive_stays_open : ProductiveStaysOpen := by
  intro U ι V M dev u x y size l
  have xy : x ≠ y := fun q => Nat.lt_irrefl _ (q ▸ l)
  constructor
  · intro ⟨a, ha, da⟩ ⟨w, hw, dw⟩ cannot
    obtain ⟨ν, V', N, size', ref, decide_⟩ := grades_decide U ι V M y (fun _ => w) size
    obtain ⟨rest, remark⟩ := decide_ u dev x xy
    refine ⟨⟨ν, V', N, _, size', ref, a, w, remark l hw a ha, ?_, ?_⟩,
      ⟨ν, V', N, _, size', ref, fun ⟨v, w, h, _⟩ => cannot (rest.mp ⟨v, w, h⟩)⟩⟩
    · show dev x (N.actual u (.inl x)) a
      rw [show N.actual u (.inl x) = M.actual u x from ref.actual u x]
      exact da
    · show dev y (N.actual u (.inl y)) w
      rw [show N.actual u (.inl y) = M.actual u y from ref.actual u y]
      exact dw
  · rintro none_ ⟨ν, V', N, grade, _, ref, v, w, _, dv, dw⟩
    have dv : dev x (M.actual u x) v :=
      (congrArg (fun a => dev x a v) (ref.actual u x)).mp dv
    have dw : dev y (M.actual u y) w :=
      (congrArg (fun a => dev y a w) (ref.actual u y)).mp dw
    exact none_.elim (fun h => h v dv) fun h => h w dw

end

end WhichStep.Structural
