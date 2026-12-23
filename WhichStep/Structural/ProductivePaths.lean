module

public import WhichStep.Structural.ProductiveStatement

/-! # Productive actual causes: paths, and changes of one variable

General facts about the definition in `ProductiveStatement.lean`.

* The definition satisfies clauses C1 and C2 as Lee and Bareinboim (2026) print them, without any
  condition on ranks (`works_iff`).
* The last arrow of a path ends in `y`. It starts in `x` or in a variable that C2 asks to be a
  cause itself (`Linked.last`).
* Suppose that some value of `x` alone changes `y`. Then C1 holds without any other variable,
  and C3 holds. So `x` is a productive actual cause as soon as C2 holds for a path
  (`productive_of_alone`).
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

section

variable {U κ : Type} {W : κ → Type} {N : Model U κ W} {u : U} {r : Reading}

/-! ## Paths -/

/-- A path stays a path if the condition on its variables is weakened. -/
theorem Linked.mono {G G' : κ → Prop} (h : ∀ p, G p → G' p) {y x : κ}
    (l : Linked N u G y x) : Linked N u G' y x := by
  induction l with
  | direct a => exact .direct a
  | step a g _ ih => exact .step a (h _ g) ih

/-- A path starts before the variable in which it ends. -/
theorem Linked.before {G : κ → Prop} {y x : κ} (l : Linked N u G y x) :
    N.rank x < N.rank y := by
  induction l with
  | direct a => exact a.before
  | step a _ _ ih => exact Nat.lt_trans a.before ih

/-- **The last arrow of a path.** It starts in `x`, or in a later variable that satisfies the
condition. -/
theorem Linked.last {G : κ → Prop} {y x : κ} (l : Linked N u G y x) :
    ∃ p, Reads N u y p ∧ (p = x ∨ N.rank x < N.rank p ∧ G p) := by
  induction l with
  | direct a => exact ⟨_, a, .inl rfl⟩
  | step a g _ ih =>
    obtain ⟨q, hq, h⟩ := ih
    rcases h with rfl | ⟨l, h⟩
    · exact ⟨_, hq, .inr ⟨a.before, g⟩⟩
    · exact ⟨_, hq, .inr ⟨Nat.lt_trans a.before l, h⟩⟩

/-- The variables on a path have ranks between its two ends. -/
theorem Linked.ranks {G : κ → Prop} {y x : κ} (l : Linked N u G y x) {n : Nat}
    (h : n ≤ N.rank x) :
    Linked N u (fun p => (n < N.rank p ∧ N.rank p < N.rank y) ∧ G p) y x := by
  induction l with
  | direct a => exact .direct a
  | step a g l ih =>
    have b := a.before
    exact .step a ⟨⟨by omega, l.before⟩, g⟩ (ih (by omega))

/-- What clause C2 asks of a variable `p` on the path. It is left alone by `w`, it changes its
value, and it is a cause of the same outcome. In the printed reading it is one with the value
that it takes and with the same `w`. -/
def OnPath (r : Reading) (N : Model U κ W) (u : U) (y : κ) (t : W y) (x : κ) (x' : W x)
    (w : Act W) (p : κ) : Prop :=
  w p = none ∧ N.solve u (also w x x') p ≠ N.actual u p ∧
    ∃ (p' : W p) (w' : Act W),
      (r = .printed → p' = N.solve u (also w x x') p ∧ w' = w) ∧ Works r u y t N p p' w' ∧
      ¬ ∃ (p'' : W p) (w'' : Act W), (N.fix p p').actual u y = t ∧
        Works r u y t (N.fix p p') p p'' w''

/-- **The definition says what clauses C1 and C2 say.** The conditions on ranks can be left
out. -/
theorem works_iff {y : κ} {t : W y} {x : κ} {x' : W x} {w : Act W} :
    Works r u y t N x x' w ↔
      Depends N u y t x x' w ∧ Linked N u (OnPath r N u y t x x' w) y x := by
  rw [Works]
  refine and_congr_right fun _ => ⟨fun l => l.mono fun p ⟨_, h⟩ => h, fun l => ?_⟩
  exact (l.ranks (Nat.le_refl _)).mono fun p ⟨h, g⟩ => ⟨h, g⟩

/-! ## Changes of one variable -/

/-- If a value of `x` alone changes `y`, then C1 holds without any other variable. -/
theorem Depends.alone {x y : κ} {x' : W x}
    (h : N.solve u (setOne x x') y ≠ N.actual u y) :
    Depends N u y (N.actual u y) x x' (fun _ => none) where
  other := fun q => h (by rw [q, solve_own])
  outside := ⟨rfl, rfl⟩
  keeps := fun _ h => absurd rfl h
  changes := h
  least := by
    rintro d sup - ⟨k, hk, free⟩
    have hk : k = x := hk.resolve_right (fun h => h rfl)
    subst hk
    have : d = fun _ => none := by
      funext j
      refine Classical.byContradiction fun n => ?_
      have q : j = k := (sup j n).resolve_right (fun h => h rfl)
      subst q
      exact n free
    rw [this]
    rfl

/-- If a value of `x` alone changes `y`, then C3 holds for this value. -/
theorem third_of_alone {x y : κ} {x' : W x} (h : N.solve u (setOne x x') y ≠ N.actual u y) :
    ¬ ∃ (x'' : W x) (w'' : Act W), (N.fix x x').actual u y = N.actual u y ∧
      Works r u y (N.actual u y) (N.fix x x') x x'' w'' :=
  fun ⟨_, _, q, _⟩ => h ((congrFun (fix_actual _) y).symm.trans q)

/-- **A variable that alone changes the outcome.** If some value of `x` alone changes `y`, then
`x` is a productive actual cause of `y` as soon as some path satisfies C2. -/
theorem productive_of_alone {x y : κ} {x' : W x}
    (h : N.solve u (setOne x x') y ≠ N.actual u y)
    (l : Linked N u (OnPath r N u y (N.actual u y) x x' (fun _ => none)) y x) :
    Productive r N u x y :=
  ⟨x', _, works_iff.mpr ⟨.alone h, l⟩, third_of_alone h⟩

/-- An intermediate variable `p` that `y` reads can be used on a path if the value that it takes
changes `y` by itself. -/
theorem onPath_of_alone {x y p : κ} {x' : W x} (a : Reads N u y p)
    (c : N.solve u (setOne x x') p ≠ N.actual u p)
    (h : N.solve u (setOne p (N.solve u (setOne x x') p)) y ≠ N.actual u y) :
    OnPath r N u y (N.actual u y) x x' (fun _ => none) p :=
  ⟨rfl, c, _, _, fun _ => ⟨rfl, rfl⟩, works_iff.mpr ⟨.alone h, .direct a⟩, third_of_alone h⟩

end

end WhichStep.Structural
