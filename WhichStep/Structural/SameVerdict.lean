module

public import WhichStep.Structural.FinalVerdicts

/-! # The cause, the backup and an idle switch

Suppose that an outcome responds in the same way to two candidates before it: both have the same
actual value, and setting only the one or only the other to any value has the same effect. Then
two final verdicts about them are equal (`same_final_verdict`). The candidates may belong to
two different models. For two switches that light a lamp and a third switch that is connected
to nothing, this says: once the verdicts of a rule are final, it gives the cause, the backup and
the idle switch the same verdict (`cause_backup_idle`).
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

section

variable {U ι ι' β B : Type} {K : Type → Prop}

/-- **A pair of variables in a larger model.** Let `M` refine the model `P` with only two
variables `x` and `y`, and let `x` come before `y` in `M`. Then `M` can be given new names so
that the two variables are called as in `P`. In the model with the new names, `y` responds to `x`
as in `P`. -/
theorem pair_names {W : ι → Type} {V : Pair → Type} {M : Model U ι W} {e : Pair → ι}
    (inj : ∀ i j, e i = e j → i = j) (hV : (fun i => W (e i)) = V) {P : Model U Pair V}
    (ref : Refines e M (hV ▸ P)) (before : M.rank (e .x) < M.rank (e .y)) :
    ∃ A : Declared U Pair V, Responds (fun u => P.actual u .x)
        (fun u v => P.solve u (also (fun _ => none) .x v) .y) A ∧
      ∃ (g : ι → Pair ⊕ A.ν) (hW : (fun k => Sum.elim V A.V' (g k)) = W),
        (∀ i j, g i = g j → i = j) ∧ (∀ k, ∃ i, g i = k) ∧ (∀ i, g (e i) = .inl i) ∧
        Refines g A.model (hW ▸ M) := by
  obtain ⟨ν, V', N', g, hW, injg, onto, old, rank, ref'⟩ := keep_names M inj hV (fits_rank M)
  subst hW
  let A : Declared U Pair V := ⟨ν, V', N'⟩
  have table : A.table = P.solve := table_eq_solve (A := A)
    (refines_congr (funext old) hV rfl (Refines.trans injg ref' ref))
  refine ⟨A, ⟨?_, fun u => ?_, fun u v => ?_⟩, g, rfl, injg, onto, old, ref'⟩
  · show N'.rank (.inl .x) < N'.rank (.inl .y)
    rw [← old, ← old, rank, rank]
    exact before
  · rw [table]; rfl
  · rw [table]

/-- **Final verdicts about variables with the same response.** The outcome `y` is a variable of
`M`, and `x` comes before it. The outcome `y'` is a variable of `M'`, and `x'` comes before it.
Suppose that, in every context, `x` and `x'` have the same actual value, and that setting only
`x` to `v` gives `y` the same value as setting only `x'` to `v` gives `y'`. If the verdict of a
rule on `x` and `y` is final in `M`, and that on `x'` and `y'` is final in `M'`, then the two
verdicts are equal. The models may be the same, and so may the outcomes. -/
theorem same_final_verdict (hK : SizeLimit K) (Δ : Rule U β) {M : Model U ι (fun _ => B)}
    {M' : Model U ι' (fun _ => B)} (size : K ι) (size' : K ι') {u : U} {x y : ι} {x' y' : ι'}
    (before : M.rank x < M.rank y) (before' : M'.rank x' < M'.rank y')
    (actual : ∀ u, M.actual u x = M'.actual u x')
    (response : ∀ u v, M.solve u (also (W := fun _ => B) (fun _ => none) x v) y =
      M'.solve u (also (W := fun _ => B) (fun _ => none) x' v) y')
    (final : Final K Δ M u (fun k => k = x) y) (final' : Final K Δ M' u (fun k => k = x') y') :
    Δ.verdict M u x y = Δ.verdict M' u x' y' := by
  -- both models get names in which the candidate and the outcome are the same variables
  have key : ∀ {ι : Type} {M : Model U ι (fun _ => B)} {x y : ι}, K ι → M.rank x < M.rank y →
      Final K Δ M u (fun k => k = x) y →
      ∃ A : Declared U Pair (fun _ => B), Responds (fun u => M.actual u x)
          (fun u v => M.solve u (also (W := fun _ => B) (fun _ => none) x v) y) A ∧
        K (Pair ⊕ A.ν) ∧ Final K Δ A.model u (fun k => k = .inl .x) (.inl .y) ∧
        Δ.verdict A.model u (.inl .x) (.inl .y) = Δ.verdict M u x y := by
    intro ι M x y size before final
    let e : Pair → ι := fun | .x => x | .y => y
    have ne : x ≠ y := fun q => Nat.lt_irrefl _ (q ▸ before)
    have inj : ∀ i j, e i = e j → i = j := by
      intro i j q
      cases i <;> cases j
      · rfl
      · exact absurd q ne
      · exact absurd q.symm ne
      · rfl
    have ref : Refines e M (M.project (W := fun _ => B) e) := M.refines_project inj
    obtain ⟨A, responds, g, hW, injg, onto, old, ref'⟩ :=
      pair_names (V := fun _ => B) inj rfl ref before
    have sizeA := hK.image g onto size
    have keep := final.persists sizeA injg hW ref'
    rw [image_single, show g x = .inl .x from old .x, show g y = .inl .y from old .y] at keep
    refine ⟨A, ?_, sizeA, keep.1, keep.2⟩
    have act : (fun u => (M.project (W := fun _ => B) e).actual u .x) = fun u => M.actual u x :=
      funext fun u => (ref.actual u .x).symm
    have resp : (fun u v => (M.project (W := fun _ => B) e).solve u
        (also (fun _ => none) .x v) .y) =
        fun u v => M.solve u (also (W := fun _ => B) (fun _ => none) x v) y := by
      funext u v
      exact (ref u _ _ (Lifts.also (W := fun _ => B) (e := e) inj
        (s₀ := fun _ => none) (s := fun _ => none) ⟨fun _ => rfl, fun _ _ => rfl⟩ .x v) .y).symm
    rw [← act, ← resp]
    exact responds
  obtain ⟨A, responds, sizeA, finalA, one⟩ := key size before final
  obtain ⟨A', responds', sizeA', finalA', two⟩ := key size' before' final'
  rw [← funext actual, ← funext fun u => funext (response u)] at responds'
  exact one.symm.trans
    ((final_verdict_of_response hK Δ sizeA sizeA' responds responds' finalA finalA').trans two)

end

/-! ## Three switches -/

section

variable {U β : Type} {K : Type → Prop}

/-- Two switches that light the lamp, a third switch, and the lamp. -/
inductive Switches | a | b | idle | lit
  deriving DecidableEq

/-- All three switches are on. The lamp is lit if `a` or `b` is on. The third switch is
connected to nothing. -/
def threeSwitches : Model U Switches (fun _ => Bool) where
  rank | .a => 0 | .b => 0 | .idle => 0 | .lit => 1
  eqn _ i x := match i with
    | .a => true
    | .b => true
    | .idle => true
    | .lit => x .a (by decide) || x .b (by decide)

section

variable (u : U) (d : Act (fun _ : Switches => Bool))

/-- A switch that is not set is on. -/
theorem threeSwitches_on {s : Switches} (hs : s ≠ .lit) (h : d s = none) :
    (threeSwitches (U := U)).solve u d s = true := by
  rw [Model.solve_free _ h]
  cases s <;> first | rfl | exact absurd rfl hs

/-- The equation of the lamp, if it is not set. -/
theorem threeSwitches_lit (h : d .lit = none) : (threeSwitches (U := U)).solve u d .lit =
    ((threeSwitches (U := U)).solve u d .a || (threeSwitches (U := U)).solve u d .b) := by
  rw [Model.solve_free _ h]; rfl

end

/-- No switch alone changes anything. -/
theorem threeSwitches_alone (u : U) {s : Switches} (hs : s ≠ .lit) (v : Bool) :
    (threeSwitches (U := U)).solve u (also (fun _ => none) s v) .lit = true := by
  rw [threeSwitches_lit u _ (also_other _ _ hs.symm)]
  by_cases q : s = .a
  · rw [threeSwitches_on u _ (s := .b) (by decide) (also_other _ _ (by rw [q]; decide)),
      Bool.or_true]
  · rw [threeSwitches_on u _ (s := .a) (by decide) (also_other _ _ fun r => q r.symm),
      Bool.true_or]

/-- If something that is done to `x` can change `y`, then `x` comes before `y`. -/
theorem before_of_change {κ : Type} {W : κ → Type} {N : Model U κ W} {u : U} {x y : κ}
    (ne : x ≠ y) {d d' : Act W} (same : ∀ k, k ≠ x → d k = d' k)
    (change : N.solve u d y ≠ N.solve u d' y) : N.rank x < N.rank y :=
  Classical.byContradiction fun l => change ((fits_rank N).solve (same y ne.symm)
    fun j hj => same j fun q => l (q ▸ hj))

/-- In every refinement of the lamp with three switches, a switch that the lamp reads comes
before the lamp. -/
theorem switch_before {κ : Type} {N : Model U κ (fun _ => Bool)} {e : Switches → κ}
    (inj : ∀ i j, e i = e j → i = j) (ref : Refines e N threeSwitches) (u : U) {s : Switches}
    (hs : s = .a ∨ s = .b) : N.rank (e s) < N.rank (e .lit) := by
  obtain ⟨t, st, lights⟩ : ∃ t : Switches, (s ≠ t ∧ t ≠ .lit ∧ s ≠ .lit) ∧
      ∀ f : Switches → Bool, (f .a || f .b) = (f s || f t) := by
    rcases hs with rfl | rfl
    · exact ⟨.b, by decide, fun _ => rfl⟩
    · exact ⟨.a, by decide, fun _ => Bool.or_comm _ _⟩
  -- turn the other switch off, and then this one as well
  let d : Act (fun _ : Switches => Bool) := also (fun _ => none) t false
  have old : Lifts (W := fun _ => Bool) e d (also (fun _ => none) (e t) false) :=
    Lifts.also (W := fun _ => Bool) inj ⟨fun _ => rfl, fun _ _ => rfl⟩ t false
  have s₁ : (threeSwitches (U := U)).solve u d s = true :=
    threeSwitches_on u d st.2.2 (also_other _ _ st.1)
  have t₁ : (threeSwitches (U := U)).solve u d t = false := Model.solve_set _ (also_same _ _ _)
  have s₂ : (threeSwitches (U := U)).solve u (also d s false) s = false :=
    Model.solve_set _ (also_same _ _ _)
  have t₂ : (threeSwitches (U := U)).solve u (also d s false) t = false :=
    Model.solve_set _ ((also_other _ _ st.1.symm).trans (also_same _ _ _))
  refine before_of_change (u := u) (fun q => st.2.2 (inj _ _ q))
    (d := also (fun _ => none) (e t) false)
    (d' := also (also (fun _ => none) (e t) false) (e s) false)
    (fun k hk => (also_other _ _ hk).symm) ?_
  rw [ref u _ _ old .lit, ref u _ _ (Lifts.also (W := fun _ => Bool) inj old s false) .lit,
    threeSwitches_lit u _ (also_other _ _ st.2.1.symm),
    threeSwitches_lit u _ ((also_other _ _ st.2.2.symm).trans (also_other _ _ st.2.1.symm)),
    lights, lights, s₁, t₁, s₂, t₂]
  decide

/-- **The cause, the backup and the idle switch.** Take any model that refines the lamp with
three switches, for instance one in which the first switch lights the lamp and the second is a
backup. Let the idle switch come before the lamp. The other two do so in any case. If the verdict
of a rule on each switch is final, then the three verdicts are equal. -/
theorem cause_backup_idle (hK : SizeLimit K) (Δ : Rule U β) {κ : Type} (size : K κ)
    {N : Model U κ (fun _ => Bool)} {e : Switches → κ} (inj : ∀ i j, e i = e j → i = j)
    (ref : Refines e N threeSwitches) (u : U) (before : N.rank (e .idle) < N.rank (e .lit))
    (final : ∀ s, s ≠ .lit → Final K Δ N u (fun k => k = e s) (e .lit))
    {s s' : Switches} (hs : s ≠ .lit) (hs' : s' ≠ .lit) :
    Δ.verdict N u (e s) (e .lit) = Δ.verdict N u (e s') (e .lit) := by
  have on : ∀ s, s ≠ .lit → ∀ u, N.actual u (e s) = true := fun s hs u =>
    (ref.actual u s).trans (threeSwitches_on u _ hs rfl)
  have same : ∀ s, s ≠ .lit → ∀ u v,
      N.solve u (also (W := fun _ => Bool) (fun _ => none) (e s) v) (e .lit) = true := by
    intro s hs u v
    exact (ref u _ _ (Lifts.also (W := fun _ => Bool) (e := e) inj (s₀ := fun _ => none)
      (s := fun _ => none) ⟨fun _ => rfl, fun _ _ => rfl⟩ s v) .lit).trans
      (threeSwitches_alone u hs v)
  have first : ∀ s, s ≠ .lit → N.rank (e s) < N.rank (e .lit) := by
    intro s hs
    cases s with
    | a => exact switch_before inj ref u (.inl rfl)
    | b => exact switch_before inj ref u (.inr rfl)
    | idle => exact before
    | lit => exact absurd rfl hs
  exact same_final_verdict hK Δ size size (first s hs) (first s' hs')
    (fun u => (on s hs u).trans (on s' hs' u).symm)
    (fun u v => (same s hs u v).trans (same s' hs' u v).symm) (final s hs) (final s' hs')

end

end WhichStep.Structural
