module

public import WhichStep.Structural.ActiveRoutes
public import WhichStep.Structural.NoNegationCriterion
public import WhichStep.Structural.OtherVerdicts

/-! # Counterfactual NESS

This file has the results about counterfactual NESS, and it proves the statements in
`TwoMoreTestsStatement.lean`.

* With one checked record, only those variables are counterfactual NESS causes of `y` that could
  have changed `y` alone (`checked_alone`). If `x` is fixed at another value and `y` keeps its
  own, then `x` is a direct NESS cause again: were `x` different and the record not, then `y`
  would change. This step needs no variable between `x` and `y`.
* With two records of which `y` follows the second one, every `x` before `y` is a counterfactual
  NESS cause (`followSecond_blames`). The chain goes through the first record. If `x` is fixed at
  another value, then the first record makes no difference, except in states in which the second
  one lists the actual values. So it is no direct NESS cause any more.
* If `x` alone could have changed `y`, then `x` is a counterfactual NESS cause of `y`, and it
  stays one in every refinement with finitely many variables (`alone_counterfactual`).
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-! ## Chains of direct NESS causes -/

section

variable {U κ : Type} {W : κ → Type} {N : Model U κ W} {u : U} {x y z : κ} {p : List κ}

/-- The start of a chain of direct NESS causes is a NESS cause of its end. -/
theorem NessAlong.ness (h : NessAlong N u y x p) : Ness N u x y := by
  induction p generalizing x with
  | nil => exact DirectNess.ness (N := N) (u := u) h
  | cons z p ih =>
    obtain ⟨first, rest⟩ := h
    exact first.ness.trans (ih rest)

/-- A chain can be continued by one step. -/
theorem NessAlong.snoc (h : NessAlong N u z x p) (last : DirectNess N u z y) :
    NessAlong N u y x (p ++ [z]) := by
  induction p generalizing x with
  | nil => exact ⟨h, last⟩
  | cons k p ih =>
    obtain ⟨first, rest⟩ := h
    exact ⟨first, ih rest⟩

/-- Every NESS cause has a chain. -/
theorem Ness.along (h : Ness N u x y) : ∃ p, NessAlong N u y x p := by
  replace h : Relation.TransGen (DirectNess N u) x y := h
  induction h with
  | single h => exact ⟨[], h⟩
  | tail _ h ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨_, hp.snoc h⟩

/-- A counterfactual NESS cause is a NESS cause. -/
theorem CounterfactualNess.ness (h : CounterfactualNess N u x y) : Ness N u x y :=
  have ⟨_, chain, _⟩ := h
  chain.ness

/-- **A NESS cause that could have changed `y` alone is a counterfactual NESS cause.** -/
theorem Ness.counterfactual (h : Ness N u x y) (alone : CanChange N u (fun k => k = x) y) :
    CounterfactualNess N u x y := by
  obtain ⟨p, chain⟩ := h.along
  obtain ⟨x', _, ne⟩ := canChange_iff.mp alone
  exact ⟨p, chain, x', fun q => ne ((congrFun (fix_actual x').symm y).trans q.1)⟩

end

/-- **Whoever could have changed `y` alone stays a counterfactual NESS cause.** Suppose that `x`
alone could have changed `y` in `M`. Then `x` is a counterfactual NESS cause of `y` in every
refinement of `M` in which every variable has a finite set that suffices for it. -/
theorem alone_counterfactual {U ι κ : Type} {W : κ → Type} {e : ι → κ}
    (inj : ∀ i j, e i = e j → i = j) {N : Model U κ W} {M : Model U ι fun i => W (e i)}
    (ref : Refines e N M) {u : U} {x y : ι} (fin : FiniteReasons N u) (xy : x ≠ y)
    (alone : CanChange M u (fun k => k = x) y) : CounterfactualNess N u (e x) (e y) := by
  have alone := (canChange_single inj ref).mpr alone
  exact (ness_of_passes_alone fin (fun q => xy (inj _ _ q)) alone.passes).counterfactual alone

/-! ## The two refinements -/

section

variable {U ι : Type} {V : ι → Type} {M : Model U ι V} {u : U} {x y : ι}

/-- **Only those who could have changed `y` alone.** In the model with one checked record, every
counterfactual NESS cause of `y` could have changed `y` alone. -/
theorem checked_alone (h : CounterfactualNess (checked M y) u (.inl x) (.inl y)) :
    CanChange M u (fun k => k = x) y := by
  obtain ⟨p, chain, x', no⟩ := h
  have l : M.rank x < M.rank y := records_order.mp chain.ness.before
  have ne : (Sum.inl y : ι ⊕ Unit) ≠ .inl x := inl_ne_inl fun q => Nat.lt_irrefl _ (q ▸ l)
  have act : ∀ i, (checked M y).actual u (.inl i) = M.actual u i :=
    (checked_refines M y).actual u
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := chain.ness.two
  -- otherwise `y` keeps its value when `x` is fixed at `x'`
  refine Classical.byContradiction fun cannot => ?_
  have stays : ∀ i, M.solve u (setOne x x') i = ((checked M y).fix (.inl x) x').actual u (.inl i) :=
    fun i => ((congrFun (fix_actual (N := checked M y) x') _).trans
      ((checked_refines M y).setOne inl_inj u x x' i)).symm
  have keeps : ((checked M y).fix (.inl x) x').actual u (.inl y) = M.actual u y :=
    (stays y).symm.trans (Classical.byContradiction fun q =>
      cannot ⟨setOne x x', fun k hk => also_other _ _ hk, q⟩)
  refine no ⟨keeps.trans (act y).symm, [], fun _ h => absurd h List.not_mem_nil, ?_⟩
  -- and `x` is a direct NESS cause of it
  refine ⟨fun _ => True, trivial, suffices_all _ _ _, fun suf => ?_⟩
  let S := ((checked M y).fix (.inl x) x').actual u
  obtain ⟨d, hd⟩ : ∃ d : V x, d ≠ x' := by
    by_cases q : x' = a
    · exact ⟨(checked M y).actual u (.inl x), fun r => ha (q.symm.trans r.symm)⟩
    · exact ⟨a, fun r => q r.symm⟩
  have at_y := (fix_eqn_other (N := checked M y) (x := .inl x) x' ne _).symm.trans
    (suf (change S (.inl x) d) fun k hk => change_other _ _ hk.2)
  -- the record says `x'`
  have right : (S (.inr ()) : (i : ι) → V i) x = x' :=
    (congrFun (congrFun (fix_actual (N := checked M y) (x := .inl x) x') (.inr ())) x).trans
      ((record_right (also_other _ _ inr_ne_inl) l).trans (Model.solve_set _ (also_same _ _ _)))
  refine checked_wrong l ⟨b, fun q => hb (q.trans (act y).symm)⟩ (fun q => hd ?_)
    (at_y.trans keeps)
  exact (change_same S (.inl x) d).symm.trans
    (q.symm.trans ((congrFun (change_other S (x := .inl x) d inr_ne_inl) x).trans right))

/-- **Everybody is blamed.** In the model with two records of which `y` follows the second one,
every `x` before `y` is a counterfactual NESS cause of `y`, as long as both have a value other
than the actual one. -/
theorem followSecond_blames (l : M.rank x < M.rank y) (hx : ∃ a, a ≠ M.actual u x)
    (hy : ∃ b, b ≠ M.actual u y) :
    CounterfactualNess (followSecond M y) u (.inl x) (.inl y) := by
  obtain ⟨a, ha⟩ := hx
  let N := followSecond M y
  have ne : (Sum.inl y : ι ⊕ Bool) ≠ .inl x := inl_ne_inl fun q => Nat.lt_irrefl _ (q ▸ l)
  have act : ∀ i, N.actual u (.inl i) = M.actual u i := (followSecond_refines M y).actual u
  have list : ∀ b, N.actual u (.inr b) = M.actual u := followSecond_actual
  -- the chain in the actual world
  have first : DirectNess N u (.inl x) (.inr false) := by
    refine ⟨fun _ => True, trivial, suffices_all _ _ _, fun suf => ha ?_⟩
    have q := suf (change (N.actual u) (.inl x) a) fun k hk => change_other _ _ hk.2
    exact ((records_new _ false l).trans (change_same (N.actual u) (.inl x) a)).symm.trans
      (congrFun (q.trans (list false)) x)
  have second : DirectNess N u (.inr false) (.inl y) := by
    refine ⟨fun _ => True, trivial, suffices_all _ _ _, fun suf => other_ne hy ?_⟩
    have q := suf (change (N.actual u) (.inr false) (change (M.actual u) x a))
      fun k hk => change_other _ _ hk.2
    refine (followSecond_except ?_ ?_).symm.trans (q.trans (act y))
    · exact (change_other _ _ (by simp)).trans (list true)
    · have at_f := change_same (N.actual u) (.inr false) (change (M.actual u) x a)
      exact fun q => ha ((change_same (M.actual u) x a).symm.trans (congrFun (at_f.symm.trans q) x))
  refine ⟨[.inr false], ⟨first, second⟩, a, fun ⟨keeps, q, sub, chain⟩ => ?_⟩
  -- the world in which `x` is `a`
  let F := N.fix (.inl x) a
  have at_x : ∀ b, (F.actual u (.inr b) : (i : ι) → V i) x = a := fun b =>
    (congrFun (congrFun (fix_actual (N := N) (x := .inl x) a) (.inr b)) x).trans
      ((record_right (also_other _ _ inr_ne_inl) l).trans (Model.solve_set _ (also_same _ _ _)))
  have wrong : ∀ b, F.actual u (.inr b) ≠ M.actual u := fun b q =>
    ha ((at_x b).symm.trans (congrFun q x))
  have eqn_y : ∀ s : (k : ι ⊕ Bool) → Sum.elim V (fun _ => (i : ι) → V i) k,
      F.eqn u (.inl y) (fun k _ => s k) = N.eqn u (.inl y) fun k _ => s k :=
    fun _ => fix_eqn_other _ ne _
  match q, sub, chain with
  | [], _, chain =>
    -- `y` does not read `x`
    have r : Reads N u (.inl y) (.inl x) :=
      (reads_fix.mp (DirectNess.reads (N := F) (u := u) chain)).2
    obtain ⟨s, t, same, differ⟩ := reads_iff.mp r
    exact differ (followSecond_only fun b => same _ inr_ne_inl)
  | k :: q, sub, ⟨to_k, chain⟩ =>
    obtain rfl := List.mem_singleton.mp (sub k (List.mem_cons_self ..))
    match q, sub, chain with
    | [], _, chain =>
      -- the first record is no direct NESS cause of `y` any more
      obtain ⟨S, _, suf, need⟩ : DirectNess F u (.inr false) (.inl y) := chain
      by_cases h : S (.inr true)
      · refine need fun s hs => ?_
        have at_t : s (.inr true) = F.actual u (.inr true) := hs _ ⟨h, by simp⟩
        have follows := (eqn_y s).trans
          (followSecond_second fun q => wrong true (at_t.symm.trans q))
        have before := (actual_eqn F u (.inl y)).trans
          ((eqn_y _).trans (followSecond_second (wrong true)))
        exact follows.trans ((congrArg (fun r : (i : ι) → V i => M.eqn u y fun j _ => r j)
          at_t).trans before.symm)
      · have q := suf (change (F.actual u) (.inr true) (M.actual u))
          fun k hk => change_other _ _ fun q => h (q ▸ hk)
        have at_f := change_other (F.actual u) (x := .inr true) (k := .inr false) (M.actual u)
          (by simp)
        have except := (eqn_y _).trans (followSecond_except (change_same (F.actual u) _ _)
          fun r => wrong false (at_f.symm.trans r))
        exact other_ne hy (except.symm.trans (q.trans (keeps.trans (act y))))
    | k' :: _, sub, ⟨loop, _⟩ =>
      obtain rfl := List.mem_singleton.mp (sub k' (.tail _ (List.mem_cons_self ..)))
      exact Nat.lt_irrefl _ (DirectNess.before (N := F) (u := u) loop)

end

/-! ## The lamp -/

section

variable {U κ : Type} {N : Model U κ (fun _ => Bool)} {u : U}

/-- **An input that is off is no direct cause of a light that is on.** The light `y` is on if `h`
is on or if the other variables are as `r` says. The value of `r` does not depend on `h`. -/
theorem off_not_direct {h y : κ} (r : (κ → Bool) → Bool)
    (free : ∀ s s' : κ → Bool, (∀ k, k ≠ h → s k = s' k) → r s = r s')
    (light : ∀ s : κ → Bool, N.eqn u y (fun k _ => s k) = (r s || s h))
    (off : N.actual u h = false) (on : N.actual u y = true) : ¬ DirectNess N u h y := by
  rintro ⟨S, _, suf, need⟩
  refine need fun s hs => ?_
  have q := suf (fun k => if k = h then false else s k) fun k hk => by
    by_cases e : k = h
    · rw [e, off]; exact ite_eq_left rfl
    · exact (ite_eq_right e).trans (hs k ⟨hk, e⟩)
  rw [light, on, ite_eq_left rfl, Bool.or_false] at q
  rw [light, on, free s _ fun k hk => (ite_eq_right hk).symm, q]
  rfl

/-- The switch is a counterfactual NESS cause of the light. -/
theorem Backup.counterfactual {x z h y : κ} (b : Backup N u x z h y) :
    CounterfactualNess N u x y := by
  obtain ⟨xh, _, _, yx⟩ := b.apart
  obtain ⟨act_x, act_h, act_y⟩ := b.actual
  refine ⟨[], ⟨fun k => k = x, rfl, fun s hs => ?_, fun suf => ?_⟩, false,
    fun ⟨keeps, q, sub, chain⟩ => ?_⟩
  · rw [b.light, hs x rfl, act_x, act_y]; rfl
  · have q := suf (fun _ => false) fun k hk => absurd hk.1 hk.2
    rw [b.light, act_y] at q
    exact Bool.false_ne_true q
  · obtain rfl : q = [] := List.eq_nil_iff_forall_not_mem.mpr fun k hk =>
      List.not_mem_nil (sub k hk)
    exact off_not_direct (N := N.fix x false) (u := u) (fun s => s h)
      (fun s s' same => same h xh.symm)
      (fun s => (fix_eqn_other (N := N) (x := x) false yx _).trans
        ((b.light s).trans (Bool.or_comm _ _)))
      ((actual_eqn _ u x).trans (fix_eqn_self _ _)) (keeps.trans act_y) chain

/-- In the full log the switch `x` is a counterfactual NESS cause of the light. The chain leads
through `both`. -/
theorem FullLog.counterfactual {x z both only rest y : κ} (f : FullLog N u x z both only rest y)
    (yx : y ≠ x) : CounterfactualNess N u x y := by
  obtain ⟨xz, bx, ox, rx, ob, rb, oz, rz, bz⟩ := f.apart
  obtain ⟨act_x, act_z, act_b, act_o, act_r, act_y⟩ := f.actual
  refine ⟨[both], ⟨⟨fun k => k = x ∨ k = z, .inl rfl, fun s hs => ?_, fun suf => ?_⟩,
    ⟨fun k => k = both, rfl, fun s hs => ?_, fun suf => ?_⟩⟩, false,
    fun ⟨keeps, q, sub, chain⟩ => ?_⟩
  · rw [f.at_both, hs x (.inl rfl), hs z (.inr rfl), act_x, act_z, act_b]; rfl
  · have q := suf (fun k => decide (k = z)) fun k hk => by
      rw [hk.1.resolve_left hk.2, act_z]; exact decide_eq_true rfl
    rw [f.at_both, act_b, decide_eq_false xz] at q
    exact absurd q (by simp)
  · rw [f.light, hs both rfl, act_b, act_y]; exact Bool.or_true _
  · have q := suf (fun _ => false) fun k hk => absurd hk.1 hk.2
    rw [f.light, act_y] at q
    exact Bool.false_ne_true q
  · match q, sub, chain with
    | [], _, chain =>
      -- the light does not read the switch
      have r : Reads N u y x := (reads_fix.mp (DirectNess.reads (N := N.fix x false) (u := u)
        chain)).2
      obtain ⟨s, t, same, differ⟩ := reads_iff.mp r
      refine differ ?_
      rw [f.light, f.light, same _ ox, same _ rx, same _ bx]
    | k :: q, sub, ⟨to_k, chain⟩ =>
      obtain rfl := List.mem_singleton.mp (sub k (List.mem_cons_self ..))
      match q, sub, chain with
      | [], _, chain =>
        have at_x : (N.fix x false).actual u x = false :=
          (actual_eqn _ u x).trans (fix_eqn_self _ _)
        refine off_not_direct (N := N.fix x false) (u := u) (fun s => s only || s rest)
          (fun s s' same => by rw [same _ ob, same _ rb])
          (fun s => (fix_eqn_other (N := N) (x := x) false yx _).trans (f.light s))
          ((actual_eqn _ u _).trans ((fix_eqn_other (N := N) (x := x) false bx _).trans
            ((f.at_both _).trans ?_))) (keeps.trans act_y) chain
        rw [at_x]
        rfl
      | k' :: _, sub, ⟨loop, _⟩ =>
        obtain rfl := List.mem_singleton.mp (sub k' (.tail _ (List.mem_cons_self ..)))
        exact Nat.lt_irrefl _ (DirectNess.before (N := N.fix x false) (u := u) loop)

/-- **Counterfactual NESS on the lamp.** In the first description only `a` is a counterfactual
NESS cause of the light, in the second one only `b`, and in the full log both are. -/
theorem lamp_counterfactual (u : U) :
    (CounterfactualNess (lampFirst (U := U)) u .a .lit ∧
      ¬ CounterfactualNess (lampFirst (U := U)) u .b .lit) ∧
    (¬ CounterfactualNess (lampSecond (U := U)) u .a .lit ∧
      CounterfactualNess (lampSecond (U := U)) u .b .lit) ∧
    (CounterfactualNess (lampThree (U := U)) u .a .lit ∧
      CounterfactualNess (lampThree (U := U)) u .b .lit) :=
  ⟨⟨(lampFirst_backup u).counterfactual,
      fun h => backup_not_ness u ((first_names.ness u .backup .lit).mp h.ness)⟩,
    ⟨fun h => backup_not_ness u ((second_names.ness u .backup .lit).mp h.ness),
      (lampSecond_backup u).counterfactual⟩,
    (lampThree_a u).counterfactual (by decide), (lampThree_b u).counterfactual (by decide)⟩

end

/-! ## The statements -/

/-- **The lamp.** -/
theorem tests_on_the_lamp : TestsOnTheLamp := fun _ u t =>
  match t with
  | .counterfactualNess => lamp_counterfactual u
  | .activeRoute => lamp_active u

/-- **One added variable.** -/
theorem one_record : OneRecord := fun _ _ _ M y =>
  ⟨_, checked M y, checked_refines M y, fun u _ => ⟨checked_active, checked_alone,
    fun ⟨l, all⟩ xy alone => alone_counterfactual inl_inj (checked_refines M y)
      (finiteReasons_of_before (finiteBefore_of_list _ (l.map .inl ++ [.inr ()]) fun
        | .inl i => List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i, all i, rfl⟩))
        | .inr () => List.mem_append.mpr (.inr (List.mem_singleton.mpr rfl))) u) xy alone⟩⟩

/-- **Two added variables.** -/
theorem two_records : TwoRecords := fun _ _ _ M y =>
  ⟨⟨_, followSecond M y, followSecond_refines M y, fun _ _ => followSecond_blames⟩,
    ⟨_, followBoth M y, followBoth_refines M y, fun u x => followBoth_clears M u x y⟩⟩

section

variable {U ι : Type} {V : ι → Type} {M : Model U ι V} {u : U} {x y : ι} {K : Type → Prop}

/-- If a refinement that keeps the names says "yes" and another one says "no", then the verdict
of the test is not final. -/
theorem ChainTest.not_final (t : ChainTest) {ν ν' : Type} {V₁ : ν → Type} {V₂ : ν' → Type}
    {N₁ : Model U (ι ⊕ ν) (Sum.elim V V₁)} {N₂ : Model U (ι ⊕ ν') (Sum.elim V V₂)}
    (size₁ : K (ι ⊕ ν)) (size₂ : K (ι ⊕ ν')) (ref₁ : Refines (Sum.inl (α := ι)) N₁ M)
    (ref₂ : Refines (Sum.inl (α := ι)) N₂ M) (yes : t.Blames N₁ u (.inl x) (.inl y))
    (no : ¬ t.Blames N₂ u (.inl x) (.inl y)) : ¬ Final K t.rule M u (fun k => k = x) y := by
  intro final
  have one := final _ size₁ _ Sum.inl inl_inj rfl N₁ ref₁
  have two := final _ size₂ _ Sum.inl inl_inj rfl N₂ ref₂
  obtain ⟨_, ⟨_, rfl, rfl⟩, h⟩ := (iff_of_eq (one.trans two.symm)).mp
    ⟨.inl x, ⟨x, rfl, rfl⟩, yes⟩
  exact no h

/-- The verdict on active routes is not final. -/
theorem active_not_final (hK : SizeLimit K) (size : K ι) (l : M.rank x < M.rank y)
    (hx : ∃ a, a ≠ M.actual u x) (hy : ∃ b, b ≠ M.actual u y) :
    ¬ Final K ChainTest.activeRoute.rule M u (fun k => k = x) y :=
  ChainTest.not_final .activeRoute (hK.sum size hK.one) (hK.sum size (hK.image
    (Sum.elim (fun _ : Unit => false) fun _ : Unit => true)
    (fun | false => ⟨.inl (), rfl⟩ | true => ⟨.inr (), rfl⟩) (hK.sum hK.one hK.one)))
    (checked_refines M y) (followBoth_refines M y) (checked_active l hx hy)
    (followBoth_clears M u x y)

/-- If `x` alone could not have changed `y`, then the verdict of the counterfactual NESS test is
not final. -/
theorem counterfactual_not_final (hK : SizeLimit K) (size : K ι) (l : M.rank x < M.rank y)
    (hx : ∃ a, a ≠ M.actual u x) (hy : ∃ b, b ≠ M.actual u y)
    (cannot : ¬ CanChange M u (fun k => k = x) y) :
    ¬ Final K ChainTest.counterfactualNess.rule M u (fun k => k = x) y :=
  ChainTest.not_final .counterfactualNess (hK.sum size (hK.image
    (Sum.elim (fun _ : Unit => false) fun _ : Unit => true)
    (fun | false => ⟨.inl (), rfl⟩ | true => ⟨.inr (), rfl⟩) (hK.sum hK.one hK.one)))
    (hK.sum size hK.one) (followSecond_refines M y) (checked_refines M y)
    (followSecond_blames l hx hy) fun h => cannot (checked_alone h)

end

/-- **When a verdict is final.** -/
theorem when_final : WhenFinal := by
  intro U ι V M u x y size l hx hy
  have xy : x ≠ y := fun q => Nat.lt_irrefl _ (q ▸ l)
  have finite : ∀ {κ : Type} {W : κ → Type} (N : Model U κ W), (∃ l : List κ, ∀ k, k ∈ l) →
      FiniteReasons N u := fun N ⟨l, all⟩ =>
    finiteReasons_of_before (finiteBefore_of_list N l all) u
  have here : CanChange M u (fun k => k = x) y → CounterfactualNess M u x y := fun alone =>
    alone_counterfactual (e := id) (fun _ _ q => q) (refines_self M) (finite M size) xy alone
  refine ⟨⟨fun final => Classical.byContradiction fun cannot =>
    counterfactual_not_final SizeLimit.finite size l hx hy cannot final,
    fun alone κ size' W e inj hV N ref => ?_⟩, here,
    active_not_final SizeLimit.finite size l hx hy⟩
  subst hV
  exact propext ⟨fun _ => ⟨x, rfl, here alone⟩, fun _ => ⟨e x, ⟨x, rfl, rfl⟩,
    alone_counterfactual inj ref (finite N size') xy alone⟩⟩

/-- **No verdict is final.** -/
theorem tests_never_final : TestsNeverFinal := by
  intro U V K hK hx hy a f u
  refine ⟨fun A size hA => active_not_final hK size hA.before (hx _) (hy _),
    fun same A size hA => counterfactual_not_final hK size hA.before (hx _) (hy _) fun alone => ?_⟩
  obtain ⟨v, ne⟩ := hA.canChange.mp alone
  exact ne (same v)

end WhichStep.Structural
