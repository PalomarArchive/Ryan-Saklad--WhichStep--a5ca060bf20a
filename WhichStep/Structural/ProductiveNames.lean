module

public import WhichStep.Structural.ProductivePaths

/-! # Productive actual causes do not depend on names

If all variables of a model get new names, then every verdict on productive actual causes stays the
same, in both readings (`NewNames.productive`). So two models that differ only in names need one
proof.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

section

variable {U ι κ : Type} {W : κ → Type} {f : ι → κ} {N : Model U κ W}
  {M : Model U ι (fun i => W (f i))} {u : U}

/-- The same variable can be fixed at the same value in both models. -/
theorem NewNames.fix (h : NewNames f N M) (x : ι) (v : W (f x)) :
    NewNames f (N.fix (f x) v) (M.fix x v) where
  inj := h.inj
  onto := h.onto
  rank := h.rank
  eqn u i s := by
    by_cases q : i = x
    · subst q
      exact (fix_eqn_self (N := M) v _).trans (fix_eqn_self (N := N) v _).symm
    · exact (fix_eqn_other (N := M) v q _).trans ((h.eqn u i s).trans
        (fix_eqn_other (N := N) v (fun r => q (h.inj _ _ r)) _).symm)

/-- It makes no difference whether a variable is set before or after the names are changed. -/
theorem also_names (inj : ∀ i j, f i = f j → i = j) (w : Act W) (x : ι) (v : W (f x)) :
    (fun i => also w (f x) v (f i)) = also (W := fun i => W (f i)) (fun i => w (f i)) x v := by
  funext i
  by_cases q : i = x
  · subst q
    rw [also_same, also_same]
  · rw [also_other _ _ q, also_other _ _ (fun r => q (inj _ _ r))]

/-- New names do not change the effect of setting `x` to `x'` and the others as `w` says. -/
theorem NewNames.solve_also (h : NewNames f N M) (u : U) (w : Act W) (x : ι) (v : W (f x))
    (i : ι) : N.solve u (also w (f x) v) (f i) = M.solve u (also (fun i => w (f i)) x v) i :=
  (h.solve u _ i).trans (congrArg (fun d => M.solve u d i) (also_names h.inj w x v))

/-- New names do not change clause C1. -/
theorem NewNames.depends (h : NewNames f N M) {x y : ι} {t : W (f y)} {x' : W (f x)}
    {w : Act W} :
    Depends N u (f y) t (f x) x' w ↔ Depends M u y t x x' (fun i => w (f i)) := by
  have act : ∀ i, N.actual u (f i) = M.actual u i := h.refines.actual u
  have one : ∀ i, N.solve u (setOne (f x) x') (f i) = M.solve u (setOne x x') i :=
    h.solve_also u (fun _ => none) x x'
  constructor
  · intro d
    refine ⟨fun q => d.other (q.trans (act x).symm), d.outside, fun i hi => ?_,
      fun q => d.changes ((h.solve_also u w x x' y).trans q), fun e sup hx free => ?_⟩
    · exact (one i).symm.trans ((d.keeps _ hi).trans (act i))
    · have old : ∀ i, push f e (f i) = e i := push_old h.inj e
      have sup' : ∀ k, push f e k ≠ none → k = f x ∨ w k ≠ none := by
        intro k hk
        obtain ⟨i, rfl⟩ := h.onto k
        rw [old] at hk
        exact (sup i hk).imp (congrArg f) id
      have hx' : push f e (f x) = none ∨ push f e (f x) = some x' := by
        rw [old]
        exact hx
      obtain ⟨i, hi, free⟩ := free
      have g := d.least (push f e) sup' hx' ⟨f i, hi.imp (congrArg f) id, (old i).trans free⟩
      rw [h.solve] at g
      rwa [show (fun i => push f e (f i)) = e from funext old] at g
  · intro d
    refine ⟨fun q => d.other (q.trans (act x)), d.outside, fun k hk => ?_,
      fun q => d.changes ((h.solve_also u w x x' y).symm.trans q), fun e sup hx free => ?_⟩
    · obtain ⟨i, rfl⟩ := h.onto k
      exact (one i).trans ((d.keeps i hk).trans (act i).symm)
    · obtain ⟨k, hk, free⟩ := free
      obtain ⟨j, rfl⟩ := h.onto k
      exact (h.solve u e y).trans (d.least _ (fun i hi => (sup (f i) hi).imp (h.inj _ _) id) hx
        ⟨j, hk.imp (h.inj _ _) id, free⟩)

/-- New names do not change the directed paths. -/
theorem NewNames.linked (h : NewNames f N M) {G : κ → Prop} {x y : ι} :
    Linked N u G (f y) (f x) ↔ Linked M u (fun i => G (f i)) y x := by
  constructor
  · have key : ∀ {k}, Linked N u G (f y) k → ∀ i, f i = k → Linked M u (fun i => G (f i)) y i := by
      intro k l
      induction l with
      | direct a =>
        rintro i rfl
        exact .direct ((h.reads u y i).mp a)
      | @step x p a g _ ih =>
        rintro i rfl
        obtain ⟨j, rfl⟩ := h.onto p
        exact .step ((h.reads u j i).mp a) g (ih j rfl)
    exact fun l => key l x rfl
  · intro l
    induction l with
    | direct a => exact .direct ((h.reads u _ _).mpr a)
    | step a g _ ih => exact .step ((h.reads u _ _).mpr a) g ih

/-- New names do not change clauses C1 and C2. The number `n` only serves the induction. -/
theorem NewNames.works_below {r : Reading} {y : ι} {t : W (f y)} (n : Nat) :
    ∀ {N : Model U κ W} {M : Model U ι (fun i => W (f i))} (_ : NewNames f N M) {x : ι}
      {x' : W (f x)} {w : Act W}, M.rank y - M.rank x < n →
      (Works r u (f y) t N (f x) x' w ↔ Works r u y t M x x' (fun i => w (f i))) := by
  induction n with
  | zero => exact fun _ _ _ _ l => absurd l (Nat.not_lt_zero _)
  | succ n ih =>
    intro N M h x x' w l
    have both := h.solve_also u w x x'
    have act := h.refines.actual u
    rw [Works, Works]
    refine and_congr h.depends (h.linked.trans ⟨Linked.mono ?_, Linked.mono ?_⟩)
    · rintro i ⟨⟨a, b⟩, free, moves, p', w', same, works, third⟩
      have a : M.rank x < M.rank i := by
        rw [h.rank, h.rank]
        exact a
      have b : M.rank i < M.rank y := by
        rw [h.rank, h.rank]
        exact b
      have l' : M.rank y - M.rank i < n := by omega
      refine ⟨⟨a, b⟩, free, fun q => moves ((both i).trans (q.trans (act i).symm)), p',
        fun i => w' (f i), fun q => ?_, (ih h l').mp works, ?_⟩
      · obtain ⟨q₁, q₂⟩ := same q
        exact ⟨q₁.trans (both i), by rw [q₂]⟩
      · rintro ⟨p'', w'', stays, works⟩
        refine third ⟨p'', push f w'', ((h.fix i p').refines.actual u y).trans stays,
          (ih (h.fix i p') l').mpr ?_⟩
        rw [show (fun j => push f w'' (f j)) = w'' from funext (push_old h.inj w'')]
        exact works
    · rintro i ⟨⟨a, b⟩, free, moves, p', w', same, works, third⟩
      have a' : N.rank (f x) < N.rank (f i) := by
        rw [← h.rank, ← h.rank]
        exact a
      have b' : N.rank (f i) < N.rank (f y) := by
        rw [← h.rank, ← h.rank]
        exact b
      have l' : M.rank y - M.rank i < n := by omega
      refine ⟨⟨a', b'⟩, free, fun q => moves ((both i).symm.trans (q.trans (act i))), p',
        push f w', fun q => ?_, (ih h l').mpr ?_, ?_⟩
      · obtain ⟨q₁, q₂⟩ := same q
        refine ⟨q₁.trans (both i).symm, funext fun k => ?_⟩
        obtain ⟨j, rfl⟩ := h.onto k
        exact (push_old h.inj w' j).trans (congrFun q₂ j)
      · rw [show (fun j => push f w' (f j)) = w' from funext (push_old h.inj w')]
        exact works
      · rintro ⟨p'', w'', stays, works⟩
        exact third ⟨p'', fun j => w'' (f j),
          ((h.fix i p').refines.actual u y).symm.trans stays, (ih (h.fix i p') l').mp works⟩

/-- New names do not change clauses C1 and C2. -/
theorem NewNames.works (h : NewNames f N M) {r : Reading} {x y : ι} {t : W (f y)}
    {x' : W (f x)} {w : Act W} :
    Works r u (f y) t N (f x) x' w ↔ Works r u y t M x x' (fun i => w (f i)) :=
  NewNames.works_below _ h (Nat.lt_succ_self _)

/-- **New names do not change the verdicts** on productive actual causes, in both readings. -/
theorem NewNames.productive (h : NewNames f N M) (r : Reading) (u : U) (x y : ι) :
    Productive r N u (f x) (f y) ↔ Productive r M u x y := by
  have back : ∀ w : Act (fun i => W (f i)), (fun j => push f w (f j)) = w := fun w =>
    funext (push_old h.inj w)
  unfold Productive
  rw [h.refines.actual u y]
  constructor
  · rintro ⟨x', w, works, third⟩
    refine ⟨x', fun i => w (f i), h.works.mp works, ?_⟩
    rintro ⟨x'', w'', stays, works⟩
    refine third ⟨x'', push f w'', ((h.fix x x').refines.actual u y).trans stays,
      (h.fix x x').works.mpr ?_⟩
    rw [back]
    exact works
  · rintro ⟨x', w, works, third⟩
    refine ⟨x', push f w, h.works.mpr ?_, ?_⟩
    · rw [back]
      exact works
    · rintro ⟨x'', w'', stays, works⟩
      exact third ⟨x'', fun j => w'' (f j), ((h.fix x x').refines.actual u y).symm.trans stays,
        (h.fix x x').works.mp works⟩

end

end WhichStep.Structural
