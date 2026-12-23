module

public import WhichStep.Structural.ProductivePaths

/-! # One added variable can be too few

`copyPair` and `gate` are two small models. In every refinement of `copyPair` by at most one
variable, `x` is a productive actual cause of `y` (`copyPair_blames`). In every refinement of
`gate` by at most one variable, it is not (`gate_spares`).

In `copyPair`, `y` copies `x`. Either `y` still reads `x`. Or the change of `x` reaches `y`
through the added variable, and then the value that this variable takes changes `y` by itself.
In both cases C1 holds without any other variable.

In `gate`, setting `x` alone does not change `y`, and setting `z` to 1 alone does. So C1 needs
the added variable as a witness. The path to `y` then has to be the direct arrow from `x`. But
with a direct arrow, C3 fails: in the model in which `x` is fixed at 1, the values `x = 0` and
`z = 1` change `y` together, and neither does so alone.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-! ## Two variables, and the second one copies the first -/

/-- What `copyPair` does if only `x` is switched on. -/
theorem copyPair_on : copyPair.solve () (setOne .x true) .y = true :=
  (copyPair.solve_free (also_other _ _ (show Pair.y ≠ Pair.x from nofun))).trans
    (copyPair.solve_set (also_same _ _ _))

/-- In `copyPair` both variables are off. -/
theorem copyPair_actual : copyPair.actual () .x = false ∧ copyPair.actual () .y = false :=
  ⟨Model.solve_free _ rfl, (Model.solve_free _ rfl).trans (Model.solve_free _ rfl)⟩

/-- **In every refinement of `copyPair` by at most one variable, `x` is a cause.** -/
theorem copyPair_blames {ν : Type} (one : ∀ a b : ν, a = b) {V' : ν → Type}
    (N : Model Unit (Pair ⊕ ν) (Sum.elim (fun _ => Bool) V'))
    (ref : Refines (Sum.inl (α := Pair)) N copyPair) (r : Reading) :
    Productive r N () (.inl .x) (.inl .y) := by
  -- the values with and without the change of `x`
  let on := N.solve () (setOne (.inl .x) true)
  have onx : on (.inl .x) = true := Model.solve_set _ (also_same _ _ _)
  have ony : on (.inl .y) = true := (ref.setOne inl_inj () .x true .y).trans copyPair_on
  have offx : N.actual () (.inl .x) = false := (ref.actual () .x).trans copyPair_actual.1
  have offy : N.actual () (.inl .y) = false := (ref.actual () .y).trans copyPair_actual.2
  have changes : N.solve () (setOne (.inl .x) true) (.inl .y) ≠ N.actual () (.inl .y) :=
    fun q => nomatch ony.symm.trans (q.trans offy)
  have yx : (.inl .y : Pair ⊕ ν) ≠ .inl .x := inl_ne_inl nofun
  refine productive_of_alone (x' := true) changes ?_
  by_cases direct : Reads N () (.inl .y) (.inl .x)
  · exact .direct direct
  -- `y` gets its new value from the state in which only the added variables change
  let mid : (k : Pair ⊕ ν) → Sum.elim (fun _ => Bool) V' k := fun k =>
    if k = .inl .x then N.actual () k else on k
  have midy : N.eqn () (.inl .y) (fun k _ => mid k) = true := by
    refine Eq.trans (eqn_of_not_reads direct (fun k _ h => ite_eq_right h)) ?_
    exact (N.solve_free (also_other _ _ yx)).symm.trans ony
  have acty : N.eqn () (.inl .y) (fun k _ => N.actual () k) = false :=
    (actual_eqn N () (.inl .y)).symm.trans offy
  -- so there is an added variable that changes
  have some_new : ∃ h : ν, on (.inr h) ≠ N.actual () (.inr h) ∧
      N.rank (.inr h) < N.rank (.inl .y) := by
    refine Classical.byContradiction fun none_new => ?_
    refine absurd (midy.symm.trans (Eq.trans ?_ acty)) nofun
    congr 1
    funext k l
    rcases k with (_ | _) | h
    · exact ite_eq_left rfl
    · exact absurd l (Nat.lt_irrefl _)
    · refine (ite_eq_right inr_ne_inl).trans ?_
      exact Classical.byContradiction fun n => none_new ⟨h, n, l⟩
  obtain ⟨h, moves, hy⟩ := some_new
  -- it comes after `x`, and it reads `x`
  have xh : N.rank (.inl .x) < N.rank (.inr h) := by
    refine Classical.byContradiction fun n => moves ?_
    refine N.hold () (fun _ => none) _ (fun k => N.rank k ≤ N.rank (.inr h) ∧ k ≠ .inl .x)
      ?_ ?_ (.inr h) ⟨Nat.le_refl _, inr_ne_inl⟩
    · rintro a b ⟨la, _⟩ lb
      exact ⟨by omega, fun q => by subst q; omega⟩
    · exact fun k hk => .inl (also_other _ _ hk.2)
  have reads_x : Reads N () (.inr h) (.inl .x) := by
    refine Reads.of_solve (d := setOne (.inl .x) true) (d' := fun _ => none)
      (also_other _ _ inr_ne_inl) rfl (fun k hk l => ?_) moves
    rcases k with (_ | _) | j
    · exact absurd rfl hk
    · omega
    · rw [one j h] at l
      exact absurd l (Nat.lt_irrefl _)
  -- its new value changes `y` by itself
  have alone : N.solve () (setOne (.inr h) (on (.inr h))) (.inl .y) = true := by
    rw [N.solve_free (also_other _ _ inl_ne_inr), ← midy]
    congr 1
    funext k l
    rcases k with (_ | _) | j
    · exact (solve_setOne_before xh).trans (ite_eq_left rfl).symm
    · exact absurd l (Nat.lt_irrefl _)
    · obtain rfl := one j h
      exact (Model.solve_set _ (also_same _ _ _)).trans (ite_eq_right inr_ne_inl).symm
  have reads_h : Reads N () (.inl .y) (.inr h) := by
    refine Reads.of_solve (d := setOne (.inr h) (on (.inr h))) (d' := fun _ => none)
      (also_other _ _ inl_ne_inr) rfl (fun k hk l => ?_)
      (fun q => nomatch alone.symm.trans (q.trans offy))
    rcases k with (_ | _) | j
    · exact solve_setOne_before xh
    · exact absurd l (Nat.lt_irrefl _)
    · exact absurd (congrArg _ (one j h)) hk
  exact .step reads_x (onPath_of_alone reads_h moves
    (fun q => nomatch alone.symm.trans (q.trans offy))) (.direct reads_h)

/-! ## Three variables -/

/-- The value of `x` in `gate`, if it is not set. -/
def gateX (z : Fin 3) : Bool := decide (z = 2)

/-- The value of `y` in `gate`, if it is not set. -/
def gateY (z : Fin 3) (x : Bool) : Bool := decide (z = 1) && !x

/-- What `gate` does under an intervention that sets `z` as `a` says and `x` as `b` says, and
leaves `y` alone. -/
theorem gate_solve {d : Act GateVal} {a : Option (Fin 3)} {b : Option Bool} (hz : d .z = a)
    (hx : d .x = b) (hy : d .y = none) :
    gate.solve () d .z = a.getD 0 ∧
    gate.solve () d .x = b.getD (gateX (a.getD 0)) ∧
    gate.solve () d .y = gateY (a.getD 0) (b.getD (gateX (a.getD 0))) := by
  have vz : gate.solve () d .z = a.getD 0 := by
    cases a with
    | none => exact gate.solve_free hz
    | some v => exact gate.solve_set hz
  have vx : gate.solve () d .x = b.getD (gateX (a.getD 0)) := by
    cases b with
    | none => exact (gate.solve_free hx).trans (congrArg gateX vz)
    | some v => exact gate.solve_set hx
  exact ⟨vz, vx, (gate.solve_free hy).trans (congr (congrArg gateY vz) vx)⟩

/-- **In every refinement of `gate` by at most one variable, `x` is no cause.** -/
theorem gate_spares {ν : Type} (one : ∀ a b : ν, a = b) {V' : ν → Type}
    (N : Model Unit (Gate ⊕ ν) (Sum.elim GateVal V'))
    (ref : Refines (Sum.inl (α := Gate)) N gate) (r : Reading) :
    ¬ Productive r N () (.inl .x) (.inl .y) := by
  -- what the refinement does if only old variables are set, and `y` is not
  have run : ∀ (D : Act (Sum.elim GateVal V')) (a : Option (Fin 3)) (b : Option Bool),
      (∀ h, D (.inr h) = none) → D (.inl .y) = none → D (.inl .z) = a → D (.inl .x) = b →
      N.solve () D (.inl .z) = a.getD 0 ∧
      N.solve () D (.inl .x) = b.getD (gateX (a.getD 0)) ∧
      N.solve () D (.inl .y) = gateY (a.getD 0) (b.getD (gateX (a.getD 0))) := by
    intro D a b new hy hz hx
    have lift : Lifts (Sum.inl (α := Gate)) (fun i => D (.inl i)) D :=
      ⟨fun _ => rfl, fun k hk => by
        rcases k with i | h
        · exact absurd rfl (hk i)
        · exact new h⟩
    have g := gate_solve (d := fun i => D (.inl i)) hz hx hy
    exact ⟨(ref () _ _ lift .z).trans g.1, (ref () _ _ lift .x).trans g.2.1,
      (ref () _ _ lift .y).trans g.2.2⟩
  have off : N.actual () (.inl .z) = (0 : Fin 3) ∧ N.actual () (.inl .x) = false ∧
      N.actual () (.inl .y) = false :=
    run (fun _ => none) none none (fun _ => rfl) rfl rfl rfl
  have zx : (.inl .z : Gate ⊕ ν) ≠ .inl .x := inl_ne_inl nofun
  have yx : (.inl .y : Gate ⊕ ν) ≠ .inl .x := inl_ne_inl nofun
  have yz : (.inl .y : Gate ⊕ ν) ≠ .inl .z := inl_ne_inl nofun
  -- `z` comes before `x`, because setting `z` to 2 switches `x` on
  have before : N.rank (.inl .z) < N.rank (.inl .x) := by
    refine Classical.byContradiction fun n => ?_
    have h : N.solve () (setOne (.inl .z) (2 : Fin 3)) (.inl .x) = true :=
      (run _ (some 2) none (fun h => also_other _ _ inr_ne_inl) (also_other _ _ yz)
        (also_same _ _ _) (also_other _ _ zx.symm)).2.1
    have same := N.hold () (fun _ => none) (setOne (.inl .z) (2 : Fin 3))
      (fun k => N.rank k ≤ N.rank (.inl .x) ∧ k ≠ .inl .z)
      (by
        rintro a b ⟨la, _⟩ lb
        exact ⟨by omega, fun q => by subst q; omega⟩)
      (fun k hk => .inl (also_other _ _ hk.2)) (.inl .x) ⟨Nat.le_refl _, zx.symm⟩
    exact absurd (h.symm.trans (same.trans off.2.1)) nofun
  rintro ⟨x', w, works, third⟩
  rw [off.2.2] at works third
  obtain ⟨dep, path⟩ := works_iff.mp works
  have x1 : x' = true := by
    have h := dep.other
    rw [off.2.1] at h
    exact (Bool.eq_false_or_eq_true x').resolve_right h
  subst x1
  -- `z` is not held: on its own it can change `y`
  have wz : w (.inl .z) = none := by
    refine Classical.byContradiction fun n => ?_
    have h := dep.least (setOne (.inl .z) (1 : Fin 3))
      (fun k hk => .inr (by
        have : k = .inl .z := Classical.byContradiction fun m => hk (also_other _ _ m)
        exact this ▸ n))
      (.inl (also_other _ _ zx.symm)) ⟨_, .inl rfl, also_other _ _ zx.symm⟩
    have g : N.solve () (setOne (.inl .z) (1 : Fin 3)) (.inl .y) = true :=
      (run _ (some 1) none (fun h => also_other _ _ inr_ne_inl) (also_other _ _ yz)
        (also_same _ _ _) (also_other _ _ zx.symm)).2.2
    exact absurd (g.symm.trans h) nofun
  -- `x` alone does not change `y`
  have still : N.solve () (setOne (.inl .x) true) (.inl .y) = false :=
    (run _ none (some true) (fun h => also_other _ _ inr_ne_inl) (also_other _ _ yx)
      (also_other _ _ zx) (also_same _ _ _)).2.2
  -- so the added variable is held
  have wh : ∀ h : ν, w (.inr h) ≠ none := by
    intro h n
    have rest : w = fun _ => none := by
      funext k
      rcases k with (_ | _ | _) | j
      · exact wz
      · exact dep.outside.1
      · exact dep.outside.2
      · exact one j h ▸ n
    exact dep.changes (by rw [rest]; exact still)
  -- the last arrow of the path is the direct arrow from `x`
  have direct : Reads N () (.inl .y) (.inl .x) := by
    obtain ⟨p, reads, hp⟩ := path.last
    rcases hp with rfl | ⟨l, free, -⟩
    · exact reads
    · rcases p with (_ | _ | _) | h
      · omega
      · exact absurd l (Nat.lt_irrefl _)
      · exact absurd reads.before (Nat.lt_irrefl _)
      · exact absurd free (wh h)
  -- then C3 fails, by `x = 0` and `z = 1`
  have fixed : ∀ D : Act (Sum.elim GateVal V'), D (.inl .x) = none →
      (N.fix (.inl .x) true).solve () D = N.solve () (also D (.inl .x) true) :=
    fun D h => fix_solve_free _ h
  have fixed' : ∀ (D : Act (Sum.elim GateVal V')) (v : Bool), D (.inl .x) = some v →
      (N.fix (.inl .x) true).solve () D = N.solve () D := fun D v h => fix_solve_set _ h
  have start : (N.fix (.inl .x) true).actual () (.inl .y) = false :=
    (congrFun (fix_actual _) _).trans still
  refine third ⟨false, setOne (.inl .z) (1 : Fin 3), start,
    works_iff.mpr ⟨?_, .direct (reads_fix.mpr ⟨yx, direct⟩)⟩⟩
  constructor
  · intro q
    have : (N.fix (.inl .x) true).actual () (.inl .x) = true :=
      (congrFun (fix_actual _) _).trans (Model.solve_set _ (also_same _ _ _))
    exact absurd (q.trans this) nofun
  · exact ⟨also_other _ _ zx.symm, also_other _ _ yz⟩
  · intro k hk
    have : k = .inl .z := Classical.byContradiction fun m => hk (also_other _ _ m)
    subst this
    have g : ∀ v : Bool, N.solve () (setOne (.inl .x) v) (.inl .z) = (0 : Fin 3) := fun v =>
      (run _ none (some v) (fun h => also_other _ _ inr_ne_inl) (also_other _ _ yx)
        (also_other _ _ zx) (also_same _ _ _)).1
    exact ((congrFun (fixed' _ false (also_same _ _ _)) _).trans (g false)).trans
      ((congrFun (fix_actual _) _).trans (g true)).symm
  · have g : N.solve () (also (setOne (.inl .z) (1 : Fin 3)) (.inl .x) false) (.inl .y) = true :=
      (run _ (some 1) (some false)
        (fun h => (also_other _ _ inr_ne_inl).trans (also_other _ _ inr_ne_inl))
        ((also_other _ _ yx).trans (also_other _ _ yz))
        ((also_other _ _ zx).trans (also_same _ _ _)) (also_same _ _ _)).2.2
    exact fun q =>
      nomatch g.symm.trans ((congrFun (fixed' _ false (also_same _ _ _)) _).symm.trans q)
  · intro d sup hx free
    have only : ∀ k, k ≠ .inl .x → k ≠ .inl .z → d k = none := fun k n n' =>
      Classical.byContradiction fun h => (sup k h).elim n (fun h => h (also_other _ _ n'))
    have new : ∀ h, d (.inr h) = none := fun h => only _ inr_ne_inl inr_ne_inl
    have dy : d (.inl .y) = none := only _ yx yz
    rcases hx with hx | hx
    · -- `x` keeps the value 1
      have g := (run (also d (.inl .x) true) (d (.inl .z)) (some true)
        (fun h => (also_other _ _ inr_ne_inl).trans (new h)) ((also_other _ _ yx).trans dy)
        (also_other _ _ zx) (also_same _ _ _)).2.2
      exact (congrFun (fixed d hx) _).trans (g.trans (Bool.and_false _))
    · -- `z` keeps the value 0
      have dz : d (.inl .z) = none := by
        obtain ⟨k, hk, free⟩ := free
        rcases hk with rfl | hk
        · exact absurd (hx.symm.trans free) nofun
        · have : k = .inl .z := Classical.byContradiction fun m => hk (also_other _ _ m)
          exact this ▸ free
      have g : N.solve () d (.inl .y) = false := (run d none (some false) new dy dz hx).2.2
      exact (congrFun (fixed' d false hx) _).trans g

/-- **One added variable can be too few, in both directions.** -/
theorem one_variable_too_few : OneVariableTooFew :=
  ⟨fun _ one _ N ref r => copyPair_blames one N ref r,
    fun _ one _ N ref r => gate_spares one N ref r⟩

end WhichStep.Structural
