module

public import WhichStep.Structural.NoNegationRange

/-! # Models without negation: somebody is blamed

This file proves `SomebodyIsBlamed`. The model `M` is without negation and consists of `y` and
of inputs, and `y = 1`.

If `y` would be `0` with all inputs at `0`, then some set of inputs is just enough for `y`, and
it is not empty. Its members are blamed in `M` and in every refinement without negation.

For the degree of responsibility, turn off the inputs that are on, one after the other. At some
point `y` turns off as well (`list_switch`). The input that was turned off last decides about
`y` when the earlier ones are off. So before `y` depends on this input, it is enough to change
fewer than `m` others, where `m` is the number of inputs that are on. Added variables do not
matter for this.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-! ## One element makes the difference -/

/-- Suppose that a property of sets fails for the empty set and holds for the set of all
elements of a list. Then some element `x` of the list makes the difference: the property fails
for the elements of some shorter list, and holds for them together with `x`. -/
theorem list_switch {α : Type} (Q : (α → Prop) → Prop) (empty : ¬ Q (fun _ => False)) :
    ∀ l : List α, Q (fun k => k ∈ l) → ∃ (x : α) (t : List α), x ∈ l ∧
      (∀ k, k ∈ t → k ∈ l) ∧ t.length < l.length ∧ ¬ Q (fun k => k ∈ t) ∧
        Q (fun k => k ∈ t ∨ k = x) := by
  intro l
  induction l with
  | nil =>
    intro h
    have e : (fun k : α => k ∈ ([] : List α)) = fun _ => False :=
      funext fun k => eq_false List.not_mem_nil
    rw [e] at h
    exact absurd h empty
  | cons a t ih =>
    intro h
    by_cases q : Q (fun k => k ∈ t)
    · obtain ⟨x, s, hx, sub, len, h⟩ := ih q
      exact ⟨x, s, .tail _ hx, fun k hk => .tail _ (sub k hk), Nat.lt_succ_of_lt len, h⟩
    · refine ⟨a, t, .head _, fun k hk => .tail _ hk, Nat.lt_succ_self _, q, ?_⟩
      have e : (fun k => k ∈ t ∨ k = a) = fun k => k ∈ a :: t := by
        funext k
        exact propext ⟨fun h => List.mem_cons.mpr h.symm, fun h => (List.mem_cons.mp h).symm⟩
      rw [e]
      exact h

/-! ## A lower bound for the degree -/

/-- If `n` is less than `m`, then `1/m` is at most `1/(n+1)`. -/
theorem one_div_le {m n : Nat} (h : n < m) : 1 / (m : Rat) ≤ 1 / ((n : Rat) + 1) := by
  have cast : (n : Rat) + 1 = ((n + 1 : Nat) : Rat) := (Rat.natCast_add n 1).symm
  rw [cast]
  have pos : (0 : Rat) < ((n + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos n)
  have pos' : (0 : Rat) < (m : Rat) := Rat.natCast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le n) h)
  refine Rat.not_lt.mp fun q => ?_
  have q := (Rat.lt_div_iff pos').mp q
  have one : 1 / ((n + 1 : Nat) : Rat) * ((n + 1 : Nat) : Rat) = 1 :=
    Rat.div_mul_cancel (fun e => Rat.lt_irrefl (e ▸ pos))
  have le : ((n + 1 : Nat) : Rat) ≤ (m : Rat) := Rat.natCast_le_natCast.mpr h
  have nonneg : 0 ≤ 1 / ((n + 1 : Nat) : Rat) := by
    refine Rat.not_lt.mp fun q => ?_
    have := (Rat.div_lt_iff pos).mp q
    rw [Rat.zero_mul] at this
    exact absurd this (by decide)
  have := Rat.mul_le_mul_of_nonneg_left le nonneg
  rw [one] at this
  exact Rat.not_le.mpr q this

section

variable {U κ : Type} {W : κ → Type} {N : Model U κ W} {u : U} {x y : κ} {v : Version}

/-- If `y` depends on `x` after fewer than `m` changes, then the degree is at least `1/m`. -/
theorem le_earlierDegree {n m : Nat} (xy : x ≠ y) (h : DependsAfter v N u x y n) (l : n < m) :
    1 / (m : Rat) ≤ earlierDegree v N u x y := by
  obtain ⟨k, hk, below⟩ := exists_least ⟨n, h⟩
  have kn : k ≤ n := Nat.le_of_not_lt fun l => below n l h
  obtain ⟨w, acc, _⟩ := h
  have cause : v.Cause N u (fun k => k = x) y :=
    (Version.single xy).mpr (v.passes_iff.mpr ⟨w, acc⟩)
  rw [show earlierDegree v N u x y = _ from ite_eq_left ⟨cause, k, hk⟩, leastNumber_eq hk below]
  exact one_div_le (Nat.lt_of_le_of_lt kn l)

end

/-- If `x` decides about `y` when the members of a list are out of the way, then `y` depends on
`x` after as many changes as the list is long. -/
theorem Decides.dependsAfter {U κ : Type} {N : Model U κ (fun _ => Bool)} {u : U} {x y : κ}
    {G : κ → Prop} (inc : Increasing N) (h : Decides N u G x y) {l : List κ}
    (all : ∀ k, G k → k ∈ l) {v : Version} (older : v = .original ∨ v = .updated) :
    DependsAfter v N u x y l.length := by
  refine ⟨_, h.accepts inc older, l, Nat.le_refl _, fun k => ?_⟩
  by_cases g : G k
  · exact .inl (all k g)
  · exact .inr (.inl (allTo_out g))

/-! ## The theorem -/

/-- **Somebody is blamed.** -/
theorem somebody_is_blamed : SomebodyIsBlamed := by
  intro U ι M y u neg inp on
  have inc := neg.increasing
  -- if `y` would be on with all inputs at `0`, then its equation always gives `1`
  have always : ¬ ZeroIfAllZero M u y → ∀ a, M.eqn u y a = true := by
    intro no a
    have one : M.eqn u y (fun _ _ => false) = true := by
      cases h : M.eqn u y (fun _ _ => false) with
      | true => rfl
      | false => exact absurd h no
    exact inc u y (fun _ _ => false) a (fun _ _ q => Bool.noConfusion q) one
  have nobody : ¬ ZeroIfAllZero M u y → ∀ (t : FourTests) i, ¬ t.Blames M u i y := by
    intro no t i b
    cases t with
    | ness =>
      obtain ⟨P, just, hi⟩ := (ness_iff_just neg inp).mp b
      obtain ⟨s, _, ne⟩ := just.needed i hi
      exact ne ((always no _).trans on.symm)
    | version v =>
      obtain ⟨G, ⟨hy, pass, _⟩, _⟩ := b
      obtain ⟨w, con⟩ := Version.to_original pass
      obtain ⟨c, ne⟩ := con.changes
      have free : setGroup G c w y = none := (ite_eq_right hy).trans (con.others y (.inr rfl))
      exact ne ((M.solve_free free).trans ((always no _).trans on.symm))
  have someone : ZeroIfAllZero M u y → ∃ P x, JustEnough M u y P ∧ P x := by
    intro zero
    have zero : M.eqn u y (fun _ _ => false) = false := zero
    obtain ⟨P, just⟩ := exists_just neg u y
    refine Classical.byContradiction fun no => ?_
    have one := just.enough (fun _ => false) fun i hi => absurd ⟨P, i, just, hi⟩ no
    exact Bool.noConfusion (zero.symm.trans (one.trans on))
  refine ⟨fun t => ⟨fun ⟨i, b⟩ => Classical.byContradiction fun no => nobody no t i b,
    fun zero => ?_⟩, fun zero => ⟨?_, fun κ N e negN inj ref => ⟨?_, fun l hl => ?_⟩⟩,
    fun no => ⟨fun i => nobody no .ness i, ?_⟩⟩
  · obtain ⟨P, x, just, hx⟩ := someone zero
    exact ⟨x, (just.decides neg inp hx).blames neg t⟩
  · obtain ⟨P, x, just, hx⟩ := someone zero
    exact ⟨x, (just.direct hx).ness⟩
  · obtain ⟨P, x, just, hx⟩ := someone zero
    exact ⟨x, just.ne hx, ness_cause_blamed neg inp negN inj ref (just.direct hx).ness⟩
  · -- turn off the inputs that are on, one after the other
    have zero : M.eqn u y (fun _ _ => false) = false := zero
    let on' : List ι := l.filter fun i => decide (i ≠ y ∧ M.actual u i = true)
    have mem : ∀ i, i ∈ on' ↔ i ∈ l ∧ i ≠ y ∧ M.actual u i = true := fun i => by
      rw [List.mem_filter, decide_eq_true_iff]
    have y_out : ∀ {t : List ι}, (∀ k, k ∈ t → k ∈ on') → y ∉ t := fun sub h =>
      ((mem y).mp (sub y h)).2.1 rfl
    obtain ⟨x, t, hx, sub, len, keeps, changes⟩ := list_switch
      (fun G => M.solve u (allTo G (!M.actual u y)) y ≠ M.actual u y)
      (fun h => h (congrArg (fun d => M.solve u d y) (funext fun k => allTo_out id))) on' (by
        intro h
        have e : (fun j (_ : M.rank j < M.rank y) =>
            M.solve u (allTo (fun k => k ∈ on') (!M.actual u y)) j) = fun _ _ => false := by
          funext j lt
          have jy : j ≠ y := fun q => Nat.lt_irrefl _ (q ▸ lt)
          by_cases m : j ∈ on'
          · rw [M.solve_set (allTo_in (G := fun k => k ∈ on') m), on]
            rfl
          · rw [inp.free neg jy (allTo_out (G := fun k => k ∈ on') m)]
            exact Bool.eq_false_iff.mpr fun q => m ((mem j).mpr ⟨hl j jy q, jy, q⟩)
        rw [M.solve_free (allTo_out (G := fun k => k ∈ on') (y_out fun _ h => h)), e, on] at h
        exact Bool.noConfusion (zero.symm.trans h))
    have hx := (mem x).mp hx
    have x_out : x ∉ t := by
      intro h
      refine keeps ?_
      have e : (fun k => k ∈ t) = fun k => k ∈ t ∨ k = x := by
        funext k
        exact propext ⟨.inl, fun q => q.elim id fun q => q ▸ h⟩
      rw [e]
      exact changes
    have dec : Decides M u (fun k => k ∈ t) x y :=
      ⟨x_out, y_out sub, hx.2.1, Classical.not_not.mp keeps, changes⟩
    refine ⟨x, hx.2.1, hx.2.2, fun v older => ?_⟩
    have dep := (dec.persists inj ref).dependsAfter negN.increasing (l := t.map e)
      (fun k ⟨i, hi, q⟩ => q ▸ List.mem_map_of_mem hi) older
    rw [List.length_map] at dep
    exact le_earlierDegree (fun q => hx.2.1 (inj _ _ q)) dep
      (Nat.lt_of_lt_of_le len (List.length_filter_le _ _))
  · exact ((blame_without_negation U ι M y neg inp).1 u _ fun h => h.1 rfl).2
      ⟨fun i n => absurd n (nobody no .ness i), fun i hi => hi.2.trans on.symm⟩

end WhichStep.Structural
