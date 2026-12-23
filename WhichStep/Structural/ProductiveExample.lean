module

public import WhichStep.Structural.ProductiveNames

/-! # Productive actual causes in the lamp and in the story of the captain

* `productive_rows`: the verdicts on the two switches in the first description of the lamp, in the
  second one and in the full log. The two readings differ in the full log. There the algorithms
  blame both switches, and the printed text blames none.
* `captain`: the captain in a firing squad is a cause according to the algorithms, and he is none
  according to the printed text.

The file starts with general facts about clause C1 with at most one other variable.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-! ## Clause C1 with at most one other variable -/

section

variable {U κ : Type} {W : κ → Type} {N : Model U κ W} {u : U} {x y z p : κ} {x' : W x}
  {w : Act W} {t : W y}

/-- An intervention on one variable sets only this one. -/
theorem setOne_support {v : W z} {k : κ} (h : setOne z v k ≠ none) : k = z :=
  Classical.byContradiction fun q => h (also_other _ _ q)

/-- **Clause C1 with one other variable.** The values `x'` and `c` of `x` and `z` change `y`
together. Neither `x'` nor any value of `z` does so alone, and `z` keeps its actual value when only
`x` is set to `x'`. -/
theorem Depends.pair {c : W z} (xz : x ≠ z) (yz : y ≠ z) (other : x' ≠ N.actual u x)
    (keeps : N.solve u (setOne x x') z = N.actual u z)
    (changes : N.solve u (also (setOne z c) x x') y ≠ N.actual u y)
    (first : N.solve u (setOne x x') y = N.actual u y)
    (second : ∀ v, N.solve u (setOne z v) y = N.actual u y) :
    Depends N u y (N.actual u y) x x' (setOne z c) where
  other := other
  outside := ⟨also_other _ _ xz, also_other _ _ yz⟩
  keeps := fun k hk => by
    obtain rfl := setOne_support hk
    exact keeps
  changes := changes
  least := by
    rintro d sup hx ⟨k, hk, free⟩
    have only : ∀ j, j ≠ x → j ≠ z → d j = none := fun j n n' =>
      Classical.byContradiction fun h => (sup j h).elim n (fun h => n' (setOne_support h))
    rcases hx with hx | hx
    · cases hz : d z with
      | none =>
        have : d = fun _ => none := by
          funext j
          by_cases q : j = x
          · rw [q]
            exact hx
          · by_cases q' : j = z
            · rw [q']
              exact hz
            · exact only j q q'
        rw [this]
        rfl
      | some v =>
        have : d = setOne z v := by
          funext j
          by_cases q' : j = z
          · subst q'
            exact hz.trans (also_same _ _ _).symm
          · refine Eq.trans ?_ (also_other _ _ q').symm
            by_cases q : j = x
            · rw [q]
              exact hx
            · exact only j q q'
        rw [this]
        exact second v
    · have hz : d z = none := by
        rcases hk with rfl | hk
        · exact absurd (hx.symm.trans free) nofun
        · exact setOne_support hk ▸ free
      have : d = setOne x x' := by
        funext j
        by_cases q : j = x
        · subst q
          exact hx.trans (also_same _ _ _).symm
        · refine Eq.trans ?_ (also_other _ _ q).symm
          by_cases q' : j = z
          · rw [q']
            exact hz
          · exact only j q q'
      rw [this]
      exact first

/-- If `x'` alone changes `y`, then C1 allows no other variable. -/
theorem Depends.empty (d : Depends N u y t x x' w) (alone : N.solve u (setOne x x') y ≠ t) :
    w = fun _ => none := by
  funext k
  refine Classical.byContradiction fun n => alone ?_
  exact d.least _ (fun j hj => .inl (setOne_support hj)) (.inr (also_same _ _ _))
    ⟨k, .inr n, also_other _ _ (fun q => n (by rw [q]; exact d.outside.1))⟩

/-- **Clause C1 in the model in which `x` is fixed at `x'`**, in terms of the model itself. This is
what C3 has to exclude. -/
theorem Depends.of_fix {x'' : W x} (d : Depends (N.fix x x') u y t x x'' w) :
    x'' ≠ x' ∧ (w x = none ∧ w y = none) ∧
    (∀ k, w k ≠ none → N.solve u (setOne x x'') k = N.solve u (setOne x x') k) ∧
    N.solve u (also w x x'') y ≠ t ∧
    ∀ e : Act W, e x = none → (∀ k, e k ≠ none → w k ≠ none) →
      N.solve u (also e x x') y = t := by
  have act : ∀ k, (N.fix x x').actual u k = N.solve u (setOne x x') k := congrFun (fix_actual x')
  refine ⟨fun q => d.other ?_, d.outside, fun k hk => ?_, fun q => d.changes ?_,
    fun e hx sup => ?_⟩
  · rw [act, q]
    exact (N.solve_set (also_same _ _ _)).symm
  · rw [← act, ← d.keeps k hk]
    exact (congrFun (fix_solve_set x' (also_same _ _ _)) k).symm
  · exact (congrFun (fix_solve_set x' (also_same _ _ _)) y).trans q
  · exact (congrFun (fix_solve_free x' hx) y).symm.trans
      (d.least e (fun k hk => .inr (sup k hk)) (.inl hx) ⟨x, .inl rfl, hx⟩)

/-- **On a path in the reading of the algorithms.** It is enough that `p` changes, that a path
leads from `p` to `y`, and that some value of `p` alone changes `y`. -/
theorem onPath_algorithms {p' : W p} (free : w p = none)
    (moves : N.solve u (also w x x') p ≠ N.actual u p)
    (alone : N.solve u (setOne p p') y ≠ N.actual u y)
    (path : Linked N u (OnPath .algorithms N u y (N.actual u y) p p' (fun _ => none)) y p) :
    OnPath .algorithms N u y (N.actual u y) x x' w p :=
  ⟨free, moves, p', fun _ => none, nofun, works_iff.mpr ⟨.alone alone, path⟩,
    third_of_alone alone⟩

/-- **On a path in the printed reading.** There `p` uses the same setting `w` as `x`. If the new
value of `p` alone changes `y`, then this setting is empty. -/
theorem OnPath.empty (o : OnPath .printed N u y t x x' w p)
    (alone : N.solve u (setOne p (N.solve u (also w x x') p)) y ≠ t) : w = fun _ => none := by
  obtain ⟨-, -, p', w', same, works, -⟩ := o
  obtain ⟨rfl, rfl⟩ := same rfl
  exact (works_iff.mp works).1.empty alone

end

/-! ## Yes/no variables -/

section

variable {U κ : Type} {N : Model U κ (fun _ => Bool)} {u : U} {x y k j : κ} {t : Bool}

/-- What an intervention does to a yes/no variable after one more variable is set. -/
theorem also_ite [DecidableEq κ] (d : Act (fun _ : κ => Bool)) (x k : κ) (v : Bool) :
    also (W := fun _ => Bool) d x v k = if k = x then some v else d k := by
  by_cases q : k = x
  · subst q
    exact (also_same _ _ _).trans (ite_eq_left rfl).symm
  · exact (also_other _ _ q).trans (ite_eq_right q).symm

/-- If switching `j` in the state `s` changes what the equation of `k` gives, then `k` reads
`j`. -/
theorem reads_of_switch [DecidableEq κ] (s : κ → Bool)
    (h : N.eqn u k (fun i _ => s i) ≠ N.eqn u k (fun i _ => if i = j then !s i else s i)) :
    Reads N u k j :=
  .of_states (s := s) (s' := fun i => if i = j then !s i else s i)
    (fun _ hi => (ite_eq_right hi).symm) h

/-- The other value of a variable that is on is `false`. -/
theorem Depends.off {x' : Bool} {w : Act (fun _ : κ => Bool)}
    (d : Depends N u y t x x' w) (on : N.actual u x = true) : x' = false :=
  (Bool.eq_false_or_eq_true x').resolve_left fun q => d.other (q.trans on.symm)

end

/-! ## A direct switch and a backup switch -/

section

variable {U : Type}

/-- The values of the lamp with a direct switch and a backup switch under an intervention. -/
theorem lampVia_values (u : U) (d : Act (fun _ : Via => Bool)) :
    (lampVia (U := U)).solve u d .direct = (d .direct).getD true ∧
    (lampVia (U := U)).solve u d .backup = (d .backup).getD true ∧
    (lampVia (U := U)).solve u d .via = (d .via).getD
      ((lampVia (U := U)).solve u d .backup && !(lampVia (U := U)).solve u d .direct) ∧
    (lampVia (U := U)).solve u d .lit = (d .lit).getD
      ((lampVia (U := U)).solve u d .direct || (lampVia (U := U)).solve u d .via) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [Model.solve]; rfl)

/-- In both readings the direct switch is a productive actual cause of the light. Switch off the
backup as well. -/
theorem direct_productive (r : Reading) (u : U) :
    Productive r (lampVia (U := U)) u .direct .lit := by
  refine ⟨false, setOne .backup false, works_iff.mpr ⟨.pair (by decide) (by decide) ?_ ?_ ?_ ?_ ?_,
    .direct (reads_of_switch (fun _ => false) (show false ≠ true by decide))⟩, ?_⟩
  · simp [Model.actual, lampVia_values]
  · simp [Model.actual, lampVia_values, setOne, also_ite]
  · simp [Model.actual, lampVia_values, setOne, also_ite]
  · simp [Model.actual, lampVia_values, setOne, also_ite]
  · intro v
    simp [Model.actual, lampVia_values, setOne, also_ite]
  · -- once the direct switch is off, switching it on does not change the light
    rintro ⟨x'', w, -, works⟩
    obtain ⟨other, ⟨-, hl⟩, -, changes, -⟩ := (works_iff.mp works).1.of_fix
    obtain rfl : x'' = true := (Bool.eq_false_or_eq_true x'').resolve_right other
    exact changes (by simp [Model.actual, lampVia_values, also_ite, hl])

/-- In both readings the backup switch is no productive actual cause of the light. A path from it
leads through `via`, which would have to go on. But then the lamp is lit. -/
theorem backup_not_productive (r : Reading) (u : U) :
    ¬ Productive r (lampVia (U := U)) u .backup .lit := by
  rintro ⟨x', w, works, -⟩
  obtain ⟨dep, path⟩ := works_iff.mp works
  obtain ⟨p, reads, hp⟩ := path.last
  rcases hp with rfl | ⟨l, -, moves, -⟩
  · obtain ⟨c, c', same, ne⟩ := reads
    exact ne (by
      show (c .direct _ || c .via _) = (c' .direct _ || c' .via _)
      exact congr (congrArg or (same .direct _ (by decide))) (same .via _ (by decide)))
  · cases p with
    | direct => exact absurd l (Nat.not_lt_zero _)
    | backup => exact absurd l (Nat.lt_irrefl _)
    | via =>
      have off : (lampVia (U := U)).actual u .via = false := lampVia_actual u .via
      rw [off] at moves
      have on := (Bool.eq_false_or_eq_true _).resolve_right moves
      refine dep.changes (((lampVia_values u _).2.2.2).trans ?_)
      rw [on, also_other _ _ (show Via.lit ≠ Via.backup by decide), dep.outside.2, Bool.or_true]
      exact (lampVia_actual u .lit).symm
    | lit => exact absurd reads.before (Nat.lt_irrefl _)

/-! ## The full log -/

/-- The values in the full log under an intervention. -/
theorem lampThree_values (u : U) (d : Act (fun _ : LampThree => Bool)) :
    (lampThree (U := U)).solve u d .a = (d .a).getD true ∧
    (lampThree (U := U)).solve u d .b = (d .b).getD true ∧
    (lampThree (U := U)).solve u d .onlyB = (d .onlyB).getD
      ((lampThree (U := U)).solve u d .b && !(lampThree (U := U)).solve u d .a) ∧
    (lampThree (U := U)).solve u d .onlyA = (d .onlyA).getD
      ((lampThree (U := U)).solve u d .a && !(lampThree (U := U)).solve u d .b) ∧
    (lampThree (U := U)).solve u d .both = (d .both).getD
      ((lampThree (U := U)).solve u d .a && (lampThree (U := U)).solve u d .b) ∧
    (lampThree (U := U)).solve u d .lit = (d .lit).getD
      ((lampThree (U := U)).solve u d .onlyB || (lampThree (U := U)).solve u d .onlyA ||
        (lampThree (U := U)).solve u d .both) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [Model.solve]; rfl)

/-- In the reading of the algorithms, the switch `a` is a productive actual cause of the light in
the full log. Switch off `b` as well. The path leads through `both`, which changes the light by
itself. -/
theorem three_algorithms (u : U) :
    Productive .algorithms (lampThree (U := U)) u .a .lit := by
  have last : Reads (lampThree (U := U)) u .lit .both :=
    reads_of_switch (fun _ => false) (show false ≠ true by decide)
  have first : Reads (lampThree (U := U)) u .both .a :=
    reads_of_switch (fun _ => true) (show true ≠ false by decide)
  refine ⟨false, setOne .b false, works_iff.mpr ⟨.pair (by decide) (by decide) ?_ ?_ ?_ ?_ ?_,
    .step first (onPath_algorithms (p' := false) (also_other _ _ (by decide)) ?_ ?_
      (.direct last)) (.direct last)⟩, ?_⟩
  · simp [Model.actual, lampThree_values]
  · simp [Model.actual, lampThree_values, setOne, also_ite]
  · simp [Model.actual, lampThree_values, setOne, also_ite]
  · simp [Model.actual, lampThree_values, setOne, also_ite]
  · intro v
    cases v <;> simp [Model.actual, lampThree_values, setOne, also_ite]
  · simp [Model.actual, lampThree_values, setOne, also_ite]
  · simp [Model.actual, lampThree_values, setOne, also_ite]
  · -- once `a` is off, switching off `b` changes the light by itself
    rintro ⟨x'', w, -, works⟩
    obtain ⟨other, ⟨-, hl⟩, keeps, changes, least⟩ := (works_iff.mp works).1.of_fix
    obtain rfl : x'' = true := (Bool.eq_false_or_eq_true x'').resolve_right other
    have h₁ : w .onlyB = none := Classical.byContradiction fun n => by
      have := keeps .onlyB n
      simp [lampThree_values, setOne, also_ite] at this
    have h₂ : w .both = none := Classical.byContradiction fun n => by
      have := keeps .both n
      simp [lampThree_values, setOne, also_ite] at this
    have hb : w .b ≠ none := fun h =>
      changes (by simp [Model.actual, lampThree_values, also_ite, hl, h, h₁, h₂])
    have := least (setOne .b false) (also_other _ _ (by decide))
      (fun k hk => by rw [setOne_support hk]; exact hb)
    simp [Model.actual, lampThree_values, setOne, also_ite] at this

/-- In the printed reading, the switch `a` is no productive actual cause of the light in the full
log. The witness has to switch off `b`, and the path has to lead through `both`. Then `both` needs
`onlyA` in the witness, and `a` does not. -/
theorem three_printed (u : U) : ¬ Productive .printed (lampThree (U := U)) u .a .lit := by
  rintro ⟨x', w, works, -⟩
  obtain ⟨dep, path⟩ := works_iff.mp works
  obtain ⟨ha, hl⟩ := dep.outside
  obtain rfl : x' = false := dep.off (by simp [Model.actual, lampThree_values])
  have h₁ : w .onlyB = none := Classical.byContradiction fun n => by
    have := dep.keeps .onlyB n
    simp [Model.actual, lampThree_values, setOne, also_ite] at this
  have hb : w .b = some false := by
    cases h : w .b with
    | none =>
      exact absurd (by simp [Model.actual, lampThree_values, also_ite, h, h₁, hl]) dep.changes
    | some v =>
      cases v with
      | false => rfl
      | true =>
        exact absurd (by simp [Model.actual, lampThree_values, also_ite, h, h₁, hl]) dep.changes
  obtain ⟨p, reads, hp⟩ := path.last
  rcases hp with rfl | ⟨l, free, moves, p', w', same, alone, -⟩
  · obtain ⟨c, c', same, ne⟩ := reads
    exact ne (by
      show (c .onlyB _ || c .onlyA _ || c .both _) = (c' .onlyB _ || c' .onlyA _ || c' .both _)
      exact congr (congrArg or (congr (congrArg or (same .onlyB _ (by decide)))
        (same .onlyA _ (by decide)))) (same .both _ (by decide)))
  · cases p with
    | a => exact absurd l (Nat.lt_irrefl _)
    | b => exact absurd l (Nat.lt_irrefl _)
    | onlyB => exact moves (by simp [Model.actual, lampThree_values, also_ite, hb, h₁])
    | onlyA => exact moves (by simp [Model.actual, lampThree_values, also_ite, hb, free])
    | lit => exact absurd reads.before (Nat.lt_irrefl _)
    | both =>
      obtain ⟨-, rfl⟩ := same rfl
      have needed : w' .onlyA ≠ none := fun h => (works_iff.mp alone).1.changes (by
        simp [Model.actual, lampThree_values, also_ite, ha, hb, hl, h])
      have := dep.least (also (setOne .b false) .a false) (fun k hk => by
        by_cases q : k = .a
        · exact .inl q
        · rw [also_other _ _ q] at hk
          rw [setOne_support hk, hb]
          exact .inr nofun) (.inr (also_same _ _ _))
        ⟨.onlyA, .inr needed, (also_other _ _ (by decide)).trans (also_other _ _ (by decide))⟩
      simp [Model.actual, lampThree_values, setOne, also_ite] at this

/-- **Productive actual causes in the three models of the lamp.** In both readings, only the switch
`a` is a cause of the light in the first description, and only `b` is one in the second. In the
full log each switch is a cause in the reading of the algorithms, and none is one in the printed
reading. -/
theorem productive_rows (u : U) (r : Reading) :
    (Productive r (lampFirst (U := U)) u .a .lit ∧
      ¬ Productive r (lampFirst (U := U)) u .b .lit) ∧
    (¬ Productive r (lampSecond (U := U)) u .a .lit ∧
      Productive r (lampSecond (U := U)) u .b .lit) ∧
    (Productive r (lampThree (U := U)) u .a .lit ↔ r = .algorithms) ∧
    (Productive r (lampThree (U := U)) u .b .lit ↔ r = .algorithms) := by
  have log : Productive r (lampThree (U := U)) u .a .lit ↔ r = .algorithms := by
    cases r with
    | printed => exact ⟨fun h => absurd h (three_printed u), nofun⟩
    | algorithms => exact ⟨fun _ => rfl, fun _ => three_algorithms u⟩
  exact ⟨⟨(first_names.productive r u .direct .lit).mpr (direct_productive r u),
      fun h => backup_not_productive r u ((first_names.productive r u .backup .lit).mp h)⟩,
    ⟨fun h => backup_not_productive r u ((second_names.productive r u .backup .lit).mp h),
      (second_names.productive r u .direct .lit).mpr (direct_productive r u)⟩,
    log, (three_swap.productive r u .a .lit).trans log⟩

/-! ## The captain -/

/-- The captain `x`, his two soldiers `a` and `b`, and the death `y` of the prisoner. -/
inductive Squad | x | a | b | y
  deriving DecidableEq

/-- The captain gives the order. Each soldier shoots if he does. The prisoner dies if at least one
soldier shoots. -/
def squad : Model U Squad (fun _ => Bool) where
  rank | .x => 0 | .a => 1 | .b => 1 | .y => 2
  eqn _ i s := match i with
    | .x => true
    | .a => s .x (by decide)
    | .b => s .x (by decide)
    | .y => s .a (by decide) || s .b (by decide)

/-- The values in this story under an intervention. -/
theorem squad_values (u : U) (d : Act (fun _ : Squad => Bool)) :
    (squad (U := U)).solve u d .x = (d .x).getD true ∧
    (squad (U := U)).solve u d .a = (d .a).getD ((squad (U := U)).solve u d .x) ∧
    (squad (U := U)).solve u d .b = (d .b).getD ((squad (U := U)).solve u d .x) ∧
    (squad (U := U)).solve u d .y = (d .y).getD
      ((squad (U := U)).solve u d .a || (squad (U := U)).solve u d .b) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [Model.solve]; rfl)

/-- **The captain.** The prisoner dies because of the order. According to the algorithms, the order
is a productive actual cause of the death. According to the printed text it is none: without the
order nobody shoots, so no other variable is needed. But each soldier is a cause only if the other
one is held back. -/
theorem captain (u : U) :
    Productive .algorithms (squad (U := U)) u .x .y ∧
      ¬ Productive .printed (squad (U := U)) u .x .y := by
  constructor
  · have last : Reads (squad (U := U)) u .y .a :=
      reads_of_switch (fun _ => false) (show false ≠ true by decide)
    have first : Reads (squad (U := U)) u .a .x :=
      reads_of_switch (fun _ => false) (show false ≠ true by decide)
    refine productive_of_alone (x' := false) ?_ (.step first ⟨rfl, ?_, false, setOne .b false,
      nofun, works_iff.mpr ⟨.pair (by decide) (by decide) ?_ ?_ ?_ ?_ ?_, .direct last⟩, ?_⟩
      (.direct last))
    · simp [Model.actual, squad_values, setOne, also_ite]
    · simp [Model.actual, squad_values, also_ite]
    · simp [Model.actual, squad_values]
    · simp [Model.actual, squad_values, setOne, also_ite]
    · simp [Model.actual, squad_values, setOne, also_ite]
    · simp [Model.actual, squad_values, setOne, also_ite]
    · intro v
      simp [Model.actual, squad_values, setOne, also_ite]
    · rintro ⟨x'', w, -, works⟩
      obtain ⟨other, ⟨-, hy⟩, -, changes, -⟩ := (works_iff.mp works).1.of_fix
      obtain rfl : x'' = true := (Bool.eq_false_or_eq_true x'').resolve_right other
      exact changes (by simp [Model.actual, squad_values, also_ite, hy])
  · rintro ⟨x', w, works, -⟩
    obtain ⟨dep, path⟩ := works_iff.mp works
    obtain rfl : x' = false := dep.off (by simp [Model.actual, squad_values])
    obtain rfl := dep.empty (by simp [Model.actual, squad_values, setOne, also_ite])
    obtain ⟨p, reads, hp⟩ := path.last
    rcases hp with rfl | ⟨l, -, -, p', w', same, alone, -⟩
    · obtain ⟨c, c', same, ne⟩ := reads
      exact ne (by
        show (c .a _ || c .b _) = (c' .a _ || c' .b _)
        exact congr (congrArg or (same .a _ (by decide))) (same .b _ (by decide)))
    · obtain ⟨-, rfl⟩ := same rfl
      have changes := (works_iff.mp alone).1.changes
      cases p with
      | x => exact absurd l (Nat.lt_irrefl _)
      | a => exact changes (by simp [Model.actual, squad_values, also_ite])
      | b => exact changes (by simp [Model.actual, squad_values, also_ite])
      | y => exact absurd reads.before (Nat.lt_irrefl _)

end

end WhichStep.Structural
