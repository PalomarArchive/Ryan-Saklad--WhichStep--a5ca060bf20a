module

public import WhichStep.Structural.Fix
public import WhichStep.Structural.Layer

/-! # Records of all values before one variable

A *record* is an added variable just before `y` that lists the values of all variables before
`y`. This file has three refinements with records. They differ in what `y` does with them.

* `checked` has one record. If it is right, then `y` keeps its old equation. Otherwise `y` takes a
  value other than the actual one.
* `followSecond` has two records, and `y` follows the second one. But if the second one is actual
  and the first one is not, then `y` takes a value other than the actual one.
* `followBoth` has two records. If they agree, then `y` follows them. Otherwise `y` has its actual
  value.

Two copies of one variable would do for the last two models. With a record of all variables, one
and the same refinement serves every variable before `y`.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-! ## Changing one value in a state -/

section

variable {κ : Type} {W : κ → Type}

/-- The state `s`, with the value of `x` changed to `v`. -/
noncomputable def change (s : (k : κ) → W k) (x : κ) (v : W x) : (k : κ) → W k :=
  fun k => if h : k = x then h ▸ v else s k

/-- The changed variable has the new value. -/
theorem change_same (s : (k : κ) → W k) (x : κ) (v : W x) : change s x v x = v :=
  dite_eq_left rfl

/-- The other variables keep their values. -/
theorem change_other (s : (k : κ) → W k) {x k : κ} (v : W x) (h : k ≠ x) :
    change s x v k = s k :=
  dite_eq_right h

end

/-! ## Records -/

section

variable {U ι ν : Type} {V : ι → Type}

/-- Add **records** `ν` just before `y`. Each of them lists the values of all variables before `y`,
and actual values in place of the other old variables. The new equation of `y` is `f`, which reads
the old variables before `y` and the records. -/
noncomputable def records (M : Model U ι V) (y : ι)
    (f : U → ((i : ι) → V i) → (ν → (i : ι) → V i) → V y) :
    Model U (ι ⊕ ν) (Sum.elim V fun _ => (i : ι) → V i) :=
  addLayer M y (fun _ s _ => s) f

variable {M : Model U ι V} {x y : ι} {u : U}
  {f : U → ((i : ι) → V i) → (ν → (i : ι) → V i) → V y}
  {D : Act (Sum.elim V fun _ : ν => (i : ι) → V i)}

/-- The old variables keep their order. -/
theorem records_order {i j : ι} :
    (records M y f).rank (.inl i) < (records M y f).rank (.inl j) ↔ M.rank i < M.rank j :=
  addLayer_order M y _ f

/-- The model is a refinement if `f` gives the old value of `y` whenever all records are right. -/
theorem records_refines (same : ∀ u s, f u s (fun _ => s) = M.eqn u y fun j _ => s j) :
    Refines (Sum.inl (α := ι)) (records M y f) M :=
  addLayer_refines M y _ f same

/-- What a record says about a variable before `y`. -/
theorem records_new (S : (k : ι ⊕ ν) → Sum.elim V (fun _ => (i : ι) → V i) k) (a : ν)
    (l : M.rank x < M.rank y) :
    ((records M y f).eqn u (.inr a) (fun k _ => S k) : (i : ι) → V i) x = S (.inl x) :=
  (congrFun (addLayer_eqn_new M y _ f u S a) x).trans (ite_eq_left l)

/-- The new equation of `y`. -/
theorem records_outcome (S : (k : ι ⊕ ν) → Sum.elim V (fun _ => (i : ι) → V i) k) :
    (records M y f).eqn u (.inl y) (fun k _ => S k) =
      f u (trunc M u (fun i => S (.inl i)) (M.rank y)) fun a => S (.inr a) :=
  addLayer_eqn_outcome M y _ f u S

/-- A record that nobody sets is right about every variable before `y`. -/
theorem record_right {a : ν} (h : D (.inr a) = none) (l : M.rank x < M.rank y) :
    news (records M y f) u D a x = olds (records M y f) u D x :=
  (congrFun (addLayer_new M y _ f u h) x).trans (ite_eq_left l)

/-- In the actual state every record lists the actual values, if the model is a refinement. -/
theorem record_actual (same : ∀ u s, f u s (fun _ => s) = M.eqn u y fun j _ => s j) (a : ν) :
    (records M y f).actual u (.inr a) = M.actual u :=
  addLayer_actual M y _ f u same a

/-- A record reads every variable before `y` that has at least two values. -/
theorem record_reads (a : ν) (l : M.rank x < M.rank y) {v w : V x} (h : v ≠ w) :
    Reads (records M y f) u (.inr a) (.inl x) := by
  let S := (records M y f).actual u
  refine Reads.of_states (s := change S (.inl x) v) (s' := change S (.inl x) w)
    (fun i hi => (change_other _ _ hi).trans (change_other _ _ hi).symm) fun q => h ?_
  have at_x : ∀ v : V x, ((records M y f).eqn u (.inr a)
      (fun k _ => change S (.inl x) v k) : (i : ι) → V i) x = v :=
    fun v => (records_new _ a l).trans (change_same S (.inl x) v)
  exact (at_x v).symm.trans ((congrFun q x).trans (at_x w))

/-! ## One record that `y` checks -/

/-- **One record that `y` checks.** As long as it is right, `y` keeps its old equation. If it is
wrong about some variable before `y`, then `y` takes a value other than the actual one. -/
noncomputable def checked (M : Model U ι V) (y : ι) :
    Model U (ι ⊕ Unit) (Sum.elim V fun _ => (i : ι) → V i) :=
  records M y fun u s r =>
    if r () = s then M.eqn u y (fun j _ => s j) else other (M.actual u y)

/-- The model with the checked record is a refinement. -/
theorem checked_refines (M : Model U ι V) (y : ι) :
    Refines (Sum.inl (α := ι)) (checked M y) M :=
  records_refines fun _ _ => ite_eq_left rfl

/-- The actual value of the checked record. -/
theorem checked_actual : (checked M y).actual u (.inr ()) = M.actual u :=
  record_actual (fun _ _ => ite_eq_left rfl) ()

/-- If the record is wrong about `x`, then the equation of `y` does not give the actual value. -/
theorem checked_wrong {S : (k : ι ⊕ Unit) → Sum.elim V (fun _ => (i : ι) → V i) k}
    (l : M.rank x < M.rank y) (hy : ∃ b, b ≠ M.actual u y)
    (wrong : (S (.inr ()) : (i : ι) → V i) x ≠ S (.inl x)) :
    (checked M y).eqn u (.inl y) (fun k _ => S k) ≠ M.actual u y := by
  have e : (checked M y).eqn u (.inl y) (fun k _ => S k) = other (M.actual u y) :=
    (records_outcome S).trans
      (ite_eq_right fun q => wrong ((congrFun q x).trans (ite_eq_left l)))
  rw [e]
  exact other_ne hy

/-! ## Two records, of which `y` follows the second one -/

/-- **Two records, of which `y` follows the second one.** There is one exception. If the second
record lists the actual values and the first one does not, then `y` takes a value other than the
actual one. -/
noncomputable def followSecond (M : Model U ι V) (y : ι) :
    Model U (ι ⊕ Bool) (Sum.elim V fun _ => (i : ι) → V i) :=
  records M y fun u _ r =>
    if r true = M.actual u ∧ r false ≠ M.actual u then other (M.actual u y)
    else M.eqn u y fun j _ => r true j

/-- The model is a refinement, because both records are right unless they are set. -/
theorem followSecond_refines (M : Model U ι V) (y : ι) :
    Refines (Sum.inl (α := ι)) (followSecond M y) M :=
  records_refines fun _ _ => ite_eq_right fun h => h.2 h.1

/-- The actual values of the two records. -/
theorem followSecond_actual (a : Bool) : (followSecond M y).actual u (.inr a) = M.actual u :=
  record_actual (fun _ _ => ite_eq_right fun h => h.2 h.1) a

/-- The exception: only the second record lists the actual values. -/
theorem followSecond_except {S : (k : ι ⊕ Bool) → Sum.elim V (fun _ => (i : ι) → V i) k}
    (second : S (.inr true) = M.actual u) (first : S (.inr false) ≠ M.actual u) :
    (followSecond M y).eqn u (.inl y) (fun k _ => S k) = other (M.actual u y) :=
  (records_outcome S).trans (ite_eq_left ⟨second, first⟩)

/-- If the second record does not list the actual values, then `y` follows it. -/
theorem followSecond_second {S : (k : ι ⊕ Bool) → Sum.elim V (fun _ => (i : ι) → V i) k}
    (second : S (.inr true) ≠ M.actual u) :
    (followSecond M y).eqn u (.inl y) (fun k _ => S k) =
      M.eqn u y fun j _ => (S (.inr true) : (i : ι) → V i) j :=
  (records_outcome S).trans (ite_eq_right fun h => second h.1)

/-- The equation of `y` depends only on the two records. -/
theorem followSecond_only {S S' : (k : ι ⊕ Bool) → Sum.elim V (fun _ => (i : ι) → V i) k}
    (same : ∀ a, S (.inr a) = S' (.inr a)) :
    (followSecond M y).eqn u (.inl y) (fun k _ => S k) =
      (followSecond M y).eqn u (.inl y) fun k _ => S' k := by
  refine (records_outcome S).trans (Eq.trans ?_ (records_outcome S').symm)
  exact congrArg (fun r : Bool → (i : ι) → V i =>
    if r true = M.actual u ∧ r false ≠ M.actual u then other (M.actual u y)
    else M.eqn u y fun j _ => r true j) (funext same)

/-! ## Two records that have to agree -/

/-- **Two records that have to agree.** If they do, then `y` follows them. Otherwise it has its
actual value. -/
noncomputable def followBoth (M : Model U ι V) (y : ι) :
    Model U (ι ⊕ Bool) (Sum.elim V fun _ => (i : ι) → V i) :=
  records M y fun u _ r =>
    if r false = r true then M.eqn u y (fun j _ => r false j) else M.actual u y

/-- The model is a refinement, because the two records agree unless one of them is set. -/
theorem followBoth_refines (M : Model U ι V) (y : ι) :
    Refines (Sum.inl (α := ι)) (followBoth M y) M :=
  records_refines fun _ _ => ite_eq_left rfl

/-- The actual values of the two records. -/
theorem followBoth_actual (a : Bool) : (followBoth M y).actual u (.inr a) = M.actual u :=
  record_actual (fun _ _ => ite_eq_left rfl) a

/-- If the records agree, then `y` follows them. -/
theorem followBoth_agree {S : (k : ι ⊕ Bool) → Sum.elim V (fun _ => (i : ι) → V i) k}
    (h : S (.inr false) = S (.inr true)) :
    (followBoth M y).eqn u (.inl y) (fun k _ => S k) =
      M.eqn u y fun j _ => (S (.inr false) : (i : ι) → V i) j :=
  (records_outcome S).trans (ite_eq_left h)

/-- If the records differ, then `y` has its actual value. -/
theorem followBoth_differ {S : (k : ι ⊕ Bool) → Sum.elim V (fun _ => (i : ι) → V i) k}
    (h : S (.inr false) ≠ S (.inr true)) :
    (followBoth M y).eqn u (.inl y) (fun k _ => S k) = M.actual u y :=
  (records_outcome S).trans (ite_eq_right h)

end

end WhichStep.Structural
