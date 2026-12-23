module

public import WhichStep.Structural.NoNegation
public import WhichStep.Structural.OneRange

/-! # Models without negation: two criteria

The equations are increasing. Let `p` be the actual value of `y`.

* **When `x` is not blamed** (`Screens`). Only one variable `h` reads the input `x`. The actual
  value of `h` is not `p`, and `y` would have the value `p` whenever `h` has it. Then none of
  the four definitions blames `x` (`Screens.clears`). For whenever `y` changes, `h` has its
  actual value, and behind it `x` has no effect.
* **When `x` is blamed** (`Decides`). If all members of a group `G` get the opposite of `p`,
  then `y` keeps the value `p`. If `x` gets it as well, then `y` changes. Then all four
  definitions blame `x` (`Decides.blames`). The condition is about interventions on `G` and `x`
  only. So it persists in every refinement (`Decides.persists`).
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-! ## A variable that acts through one other variable only -/

/-- The equation of `v` reads every direct NESS cause of `v`. -/
theorem DirectNess.reads {U κ : Type} {W : κ → Type} {N : Model U κ W} {u : U} {x v : κ}
    (h : DirectNess N u x v) : Reads N u v x := by
  obtain ⟨S, _, suf, need⟩ := h
  refine Classical.byContradiction fun no => need fun s hs => ?_
  rw [← suf (fun k => if k = x then N.actual u k else s k) fun k hk => ?_]
  · exact eqn_of_not_reads no fun i _ q => (ite_eq_right q).symm
  · by_cases q : k = x
    · exact ite_eq_left q
    · exact (ite_eq_right q).trans (hs k ⟨hk, q⟩)

/-- The first step of a chain of direct NESS causes. -/
theorem Ness.first {U κ : Type} {W : κ → Type} {N : Model U κ W} {u : U} {x y : κ}
    (h : Ness N u x y) : ∃ v, DirectNess N u x v ∧ (v = y ∨ Ness N u v y) := by
  replace h : Relation.TransGen (DirectNess N u) x y := h
  induction h with
  | single h => exact ⟨_, h, .inl rfl⟩
  | tail _ h ih =>
    obtain ⟨v, first, rest⟩ := ih
    refine ⟨v, first, .inr ?_⟩
    rcases rest with rfl | rest
    · exact h.ness
    · exact rest.trans h.ness

section

variable {U κ : Type} {N : Model U κ (fun _ => Bool)} {u : U} {G : κ → Prop} {x y h : κ}

/-- In the context `u`, the variable `h` **screens** `x` from `y`. -/
structure Screens (N : Model U κ (fun _ => Bool)) (u : U) (h x y : κ) : Prop where
  /-- `x` and `h` are two variables. -/
  ne : x ≠ h
  /-- As long as nobody sets `x`, it has its actual value. -/
  input : ∀ d, d x = none → N.solve u d x = N.actual u x
  /-- No variable except `h` reads `x`. -/
  only : ∀ k, Reads N u k x → k = h
  /-- The actual value of `h` is not the one of `y`. -/
  other : N.actual u h ≠ N.actual u y
  /-- If `h` has the actual value of `y` and nobody sets `y`, then `y` has it too. -/
  forces : ∀ d, d y = none → N.solve u d h = N.actual u y → N.solve u d y = N.actual u y

/-- If two interventions differ at most at `x` and `h` has the same value under both, then so
has every variable except `x`. -/
theorem Screens.same (s : Screens N u h x y) {d d' : Act (fun _ : κ => Bool)}
    (eq : ∀ k, k ≠ x → d k = d' k) (at_h : N.solve u d h = N.solve u d' h) :
    ∀ k, k ≠ x → N.solve u d k = N.solve u d' k := by
  have key : ∀ r k, N.rank k = r → k ≠ x → N.solve u d k = N.solve u d' k := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro k hr q
      by_cases kh : k = h
      · rw [kh]
        exact at_h
      · cases hd : d k with
        | some v => rw [N.solve_set hd, N.solve_set ((eq k q).symm.trans hd)]
        | none =>
          rw [N.solve_free hd, N.solve_free ((eq k q).symm.trans hd)]
          exact eqn_of_not_reads (fun r => kh (s.only k r))
            fun i hi ne => ih _ (hr ▸ hi) i rfl ne
  exact fun k => key _ k rfl

/-- Hold `h` at the value that it has. Then nothing changes. -/
theorem held_same {d : Act (fun _ : κ => Bool)} {b : Bool} (at_h : N.solve u d h = b) (k : κ) :
    N.solve u (fun k => if k = h then some b else d k) k = N.solve u d k := by
  refine N.hold u _ _ (fun _ => True) (fun _ _ _ _ => trivial) (fun i _ => ?_) k trivial
  by_cases q : i = h
  · right
    rw [q, at_h]
    exact ite_eq_left rfl
  · exact .inl (ite_eq_right q)

/-- The step for the two older versions. A contingency for `G` becomes one for `G` without `x`,
if it also sets `h` to its actual value. -/
theorem Screens.older (s : Screens N u h x y) {w : Act (fun _ : κ => Bool)} (gx : G x)
    (gy : ¬ G y) (c : Contingency N u G y w) : ∃ w', Contingency N u (groupWithout G x) y w' ∧
      ((∀ P Z, N.solve u (reset N u G w P Z) y = N.actual u y) →
        ∀ P Z, N.solve u (reset N u (groupWithout G x) w' P Z) y = N.actual u y) := by
  have hh : N.actual u h = !N.actual u y := eq_not s.other
  have hy : h ≠ y := fun q => s.other (by rw [q])
  have yx : y ≠ x := fun q => gy (q ▸ gx)
  have wx : w x = none := c.others x (.inl gx)
  let w' : Act (fun _ : κ => Bool) := fun k =>
    if k = h ∧ ¬ G h then some (!N.actual u y) else w k
  have at_h : ¬ G h → w' h = some (!N.actual u y) := fun g => ite_eq_left ⟨rfl, g⟩
  have at_k : ∀ k, ¬ (k = h ∧ ¬ G h) → w' k = w k := fun k q => ite_eq_right q
  have w'x : w' x = none := (at_k x fun q => s.ne q.1).trans wx
  have group : ∀ k, k ≠ x → groupWithout G x k = G k := fun k q =>
    propext ⟨fun g => g.1, fun g => ⟨g, q⟩⟩
  obtain ⟨v, hv⟩ := c.changes
  -- in condition (i), `h` has its actual value
  have off : N.solve u (setGroup G v w) h = !N.actual u y :=
    eq_not fun q => hv (s.forces _ ((ite_eq_right gy).trans (c.others y (.inr rfl))) q)
  have wh : ¬ G h → w h = none ∨ w h = some (!N.actual u y) := by
    intro g
    cases e : w h with
    | none => exact .inl rfl
    | some b =>
      right
      rw [← off, N.solve_set (show setGroup G v w h = some b from (ite_eq_right g).trans e)]
  -- each new intervention of condition (ii) does the same as one of the old ones
  have back : ∀ P Z, ∃ Z', N.solve u (reset N u (groupWithout G x) w' P Z) y =
      N.solve u (reset N u G w P Z') y := by
    intro P Z
    let Z' : κ → Prop := fun k => if k = h then P h else Z k
    have Zh : Z' h = P h := ite_eq_left rfl
    have Zk : ∀ k, k ≠ h → Z' k = Z k := fun k q => ite_eq_right q
    refine ⟨Z', (N.hold u (reset N u (groupWithout G x) w' P Z) (reset N u G w P Z')
      (fun _ => True) (fun _ _ _ _ => trivial) (fun k _ => ?_) y trivial).symm⟩
    by_cases kx : k = x
    · right
      have out : ¬ groupWithout G x x := fun g => g.2 rfl
      have at_x : N.solve u (reset N u (groupWithout G x) w' P Z) x = N.actual u x := by
        by_cases z : Z x
        · exact N.solve_set (reset_back out w'x z)
        · exact s.input _ (reset_free out w'x z)
      rw [kx, at_x]
      exact reset_group gx
    · left
      by_cases kh : k = h
      · rw [kh]
        by_cases g : G h
        · rw [reset_group g, reset_group (show groupWithout G x h from ⟨g, s.ne.symm⟩)]
        · have g' : ¬ groupWithout G x h := fun q => g q.1
          by_cases ph : P h
          · rw [reset_set g' (at_h g) ph]
            rcases wh g with e | e
            · rw [reset_back g e (Zh.symm ▸ ph), hh]
            · exact reset_set g e ph
          · rw [reset_unset g' (at_h g) ph]
            rcases wh g with e | e
            · exact reset_free g e fun z => ph (Zh ▸ z)
            · exact reset_unset g e ph
      · unfold reset
        rw [group k kx, at_k k fun q => kh q.1, Zk k kh]
  refine ⟨w', ⟨fun k hk => ?_, ⟨v, fun q => hv ?_⟩, fun Z => ?_⟩, fun all P Z => ?_⟩
  · have : ¬ (k = h ∧ ¬ G h) := by
      rintro ⟨rfl, g⟩
      exact hk.elim (fun r => g r.1) hy
    rw [at_k k this]
    exact c.others k (hk.imp (fun g => g.1) id)
  · have new : setGroup (groupWithout G x) v w' h = some (!N.actual u y) := by
      by_cases g : G h
      · refine (ite_eq_left (show groupWithout G x h from ⟨g, s.ne.symm⟩)).trans ?_
        rw [← off, N.solve_set (show setGroup G v w h = some (v h) from ite_eq_left g)]
      · exact (ite_eq_right fun q => g q.1).trans (at_h g)
    rw [← held_same off]
    refine Eq.trans (s.same (fun k kx => ?_)
      ((N.solve_set (ite_eq_left rfl)).trans (N.solve_set new).symm) y yx) q
    by_cases kh : k = h
    · rw [kh, new]
      exact ite_eq_left rfl
    · refine (ite_eq_right kh).trans ?_
      unfold setGroup
      rw [group k kx, at_k k fun q => kh q.1]
  · obtain ⟨Z', e⟩ := back (fun _ => True) Z
    exact e.trans (c.safe Z')
  · obtain ⟨Z', e⟩ := back P Z
    exact e.trans (all P Z')

/-- **A screened variable is not blamed**, by none of the four definitions. -/
theorem Screens.clears (inc : Increasing N) (s : Screens N u h x y) (t : FourTests) :
    ¬ t.Blames N u x y := by
  cases t with
  | ness =>
    intro n
    obtain ⟨v, first, rest⟩ := Ness.first n
    obtain rfl := s.only v first.reads
    rcases rest with rfl | n
    · exact s.other rfl
    · exact s.other (inc.ness_same n)
  | version v =>
    refine v.not_blamed fun G gx gy pass => ?_
    cases v with
    | original =>
      obtain ⟨w, c⟩ := pass
      obtain ⟨w', c', _⟩ := s.older gx gy c
      exact ⟨w', c'⟩
    | updated =>
      obtain ⟨w, c, parts⟩ := pass
      obtain ⟨w', c', parts'⟩ := s.older gx gy c
      exact ⟨w', c', parts' parts⟩
    | modified =>
      obtain ⟨d, budget, change⟩ := pass
      have change : N.solve u d y ≠ N.actual u y := change
      have free : d y = none := ((budget y).resolve_left gy).resolve_right fun e =>
        change (N.solve_set e)
      have off : N.solve u d h = !N.actual u y := eq_not fun q => change (s.forces d free q)
      let d₁ : Act (fun _ : κ => Bool) := fun k => if k = h then some (!N.actual u y) else d k
      let d' : Act (fun _ : κ => Bool) := fun k => if k = x then none else d₁ k
      have d₁h : d₁ h = some (!N.actual u y) := ite_eq_left rfl
      refine ⟨d', fun k => ?_, fun q => change ?_⟩
      · by_cases kx : k = x
        · exact .inr (.inl (ite_eq_left kx))
        · rw [show d' k = d₁ k from ite_eq_right kx]
          by_cases kh : k = h
          · refine .inr (.inr ?_)
            rw [kh, d₁h, eq_not s.other]
          · rw [show d₁ k = d k from ite_eq_right kh]
            exact (budget k).imp (fun g => ⟨g, kx⟩) id
      · rw [← held_same off]
        exact (s.same (fun k kx => (ite_eq_right kx).symm) ((N.solve_set d₁h).trans
          (N.solve_set ((ite_eq_right s.ne.symm).trans d₁h)).symm) y
          fun q => gy (q ▸ gx)).trans q

/-! ## A variable that decides -/

/-- `x` **decides** about `y` when the group `G` is out of the way. If all members of `G` get
the opposite of the actual value of `y`, then `y` keeps this value. If `x` gets the opposite as
well, then `y` loses it. -/
structure Decides (N : Model U κ (fun _ => Bool)) (u : U) (G : κ → Prop) (x y : κ) : Prop where
  /-- `x` is not in the group. -/
  x_out : ¬ G x
  /-- `y` is not in the group. -/
  y_out : ¬ G y
  /-- `x` and `y` are two variables. -/
  ne : x ≠ y
  /-- Without the group, `y` keeps its value. -/
  keeps : N.solve u (allTo G (!N.actual u y)) y = N.actual u y
  /-- Without the group and `x`, it does not. -/
  changes : N.solve u (allTo (fun k => G k ∨ k = x) (!N.actual u y)) y ≠ N.actual u y

/-- **The contingency.** In both older versions, setting `G` to the opposite value is a
contingency for `x`. -/
theorem Decides.accepts (inc : Increasing N) (h : Decides N u G x y) {v : Version}
    (older : v = .original ∨ v = .updated) :
    v.Accepts N u (fun k => k = x) y (allTo G (!N.actual u y)) := by
  have safe : ∀ P Z, N.solve u
      (reset N u (fun k => k = x) (allTo G (!N.actual u y)) P Z) y = N.actual u y := by
    intro P Z
    refine inc.compare _ (fun k => ?_) y h.keeps
    by_cases g : G k
    · exact start_other (allTo_in g)
    · by_cases q : k = x
      · exact .inr fun r =>
          (N.solve_set (reset_group (C := fun k => k = x) q)).trans (inc.allTo_le r)
      · by_cases z : Z k
        · exact .inr fun r => (N.solve_set (reset_back (C := fun k => k = x) q (allTo_out g)
            z)).trans (inc.allTo_le r)
        · exact .inl ⟨allTo_out g, reset_free (C := fun k => k = x) q (allTo_out g) z⟩
  have both : setGroup (fun k => k = x) (fun _ => !N.actual u y) (allTo G (!N.actual u y)) =
      allTo (fun k => G k ∨ k = x) (!N.actual u y) := by
    funext k
    by_cases q : k = x
    · exact (ite_eq_left q).trans (allTo_in (G := fun k => G k ∨ k = x) (.inr q)).symm
    · refine (ite_eq_right q).trans ?_
      by_cases g : G k
      · exact (allTo_in g).trans (allTo_in (G := fun k => G k ∨ k = x) (.inl g)).symm
      · exact (allTo_out g).trans
          (allTo_out (G := fun k => G k ∨ k = x) fun r => r.elim g q).symm
  have con : Contingency N u (fun k => k = x) y (allTo G (!N.actual u y)) := by
    refine ⟨fun k hk => allTo_out fun g => ?_, ⟨fun _ => !N.actual u y, ?_⟩, safe _⟩
    · rcases hk with q | q
      · exact h.x_out (q ▸ g)
      · exact h.y_out (q ▸ g)
    · rw [both]
      exact h.changes
  rcases older with rfl | rfl
  · exact ⟨con, trivial⟩
  · exact ⟨con, safe⟩

/-- A finite list of all variables gives them distinct ranks. -/
theorem exists_ranks {l : List κ} (all : ∀ k, k ∈ l) :
    ∃ r : κ → Nat, (∀ i j, r i = r j → i = j) ∧ ∀ i, r i < l.length := by
  refine ⟨fun k => l.idxOf k, fun i j q => ?_, fun i => List.idxOf_lt_length_of_mem (all i)⟩
  have h₁ := List.getElem_idxOf (List.idxOf_lt_length_of_mem (all i))
  have h₂ := List.getElem_idxOf (List.idxOf_lt_length_of_mem (all j))
  rw [← h₁, ← h₂]
  congr 1

/-- In the modified version, `x` belongs to a cause. The group `G` together with `x` passes, and
no part of `G` passes. So a minimal passing group inside contains `x`. -/
theorem Decides.modified (neg : NoNegation N) (h : Decides N u G x y) :
    Version.modified.Blames N u x y := by
  have inc := neg.increasing
  obtain ⟨l, all⟩ := neg.finite
  obtain ⟨r, total, small⟩ := exists_ranks all
  have pass : Passes N u (Keeps N u y) (fun k => G k ∨ k = x) := by
    refine ⟨_, fun k => ?_, h.changes⟩
    by_cases g : G k ∨ k = x
    · exact .inl g
    · exact .inr (.inl (allTo_out g))
  obtain ⟨D, sub, passD, least⟩ := minimal_group r total l.length
    (fun D => Passes N u (Keeps N u y) D) _ (fun i _ => small i) pass
  refine ⟨D, ⟨fun hy => (sub y hy).elim h.y_out fun q => h.ne q.symm, passD, least⟩,
    Classical.byContradiction fun hx => ?_⟩
  exact inc.all_other passD (inc.allTo_mono (fun k hk =>
    (sub k hk).resolve_right fun q => hx (q ▸ hk)) h.keeps)

/-- Let the set `S` suffice for `v`, and let it no longer suffice when its members in `D` are
left out. Then some member of `D` is a direct NESS cause of `v`. To find it, leave out the
members of `D` one by one. -/
theorem direct_between {W : κ → Type} {N : Model U κ W} {v : κ} {S D : κ → Prop} (l : List κ)
    (all : ∀ k, D k → k ∈ l) (suf : Suffices N u S v)
    (need : ¬ Suffices N u (fun k => S k ∧ ¬ D k) v) : ∃ j, D j ∧ DirectNess N u j v := by
  have key : ∀ (t : List κ) (S : κ → Prop), Suffices N u S v →
      ¬ Suffices N u (fun k => S k ∧ ¬ (D k ∧ k ∈ t)) v → ∃ j, D j ∧ DirectNess N u j v := by
    intro t
    induction t with
    | nil =>
      exact fun S suf no =>
        absurd (suf.mono fun k hk _ => ⟨hk, fun q => List.not_mem_nil q.2⟩) no
    | cons a t ih =>
      intro S suf no
      by_cases q : Suffices N u (fun k => S k ∧ ¬ (D k ∧ k = a)) v
      · refine ih _ q fun r => no (r.mono fun k hk _ => ⟨hk.1.1, fun m => ?_⟩)
        rcases List.mem_cons.mp m.2 with e | e
        · exact hk.1.2 ⟨m.1, e⟩
        · exact hk.2 ⟨m.1, e⟩
      · have both : D a ∧ S a := by
          refine Classical.byContradiction fun n =>
            q (suf.mono fun k hk _ => ⟨hk, fun m => n ?_⟩)
          exact ⟨m.2 ▸ m.1, m.2 ▸ hk⟩
        exact ⟨a, both.1, S, both.2, suf,
          fun r => q (r.mono fun k hk _ => ⟨hk.1, fun m => hk.2 m.2⟩)⟩
  exact key l S suf fun r => need (r.mono fun k hk _ => ⟨hk.1, fun d => hk.2 ⟨d, all k d⟩⟩)

/-- Under the NESS test, `x` is a cause. Compare the state without `G` with the state without
`G` and `x`. Every variable that differs between them has a direct NESS cause that differs too.
Going back from `y` in this way, we arrive at `x`. -/
theorem Decides.ness (neg : NoNegation N) (h : Decides N u G x y) : Ness N u x y := by
  have inc := neg.increasing
  obtain ⟨l, all⟩ := neg.finite
  let p := N.actual u y
  let s := N.solve u (allTo G (!p))
  let s' := N.solve u (allTo (fun k => G k ∨ k = x) (!p))
  have act : ∀ k, s k = p → N.actual u k = p := fun k q => inc.allTo_le q
  have key : ∀ r v, N.rank v = r → v ≠ x → s v = p → s' v ≠ p → Ness N u x v := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro v hr vx sv sv'
      have vG : ¬ G v := fun g => not_self_ne ((N.solve_set (allTo_in g)).symm.trans sv)
      have suf : Suffices N u (fun k => s k = p) v := by
        intro t ht
        rw [act v sv]
        exact inc.up p (fun j _ q => (ht j q).trans (act j q))
          ((N.solve_free (allTo_out vG)).symm.trans sv)
      have need : ¬ Suffices N u (fun k => s k = p ∧ ¬ (s k = p ∧ s' k ≠ p)) v := by
        intro q
        refine sv' (Eq.trans ?_ ((q s' fun k hk => ?_).trans (act v sv)))
        · exact N.solve_free (allTo_out fun q => q.elim vG vx)
        · rw [act k hk.1]
          exact Classical.byContradiction fun n => hk.2 ⟨hk.1, n⟩
      obtain ⟨j, ⟨sj, sj'⟩, dir⟩ := direct_between l (fun k _ => all k) suf need
      by_cases jx : j = x
      · exact jx ▸ dir.ness
      · exact (ih _ (hr ▸ dir.before) j rfl jx sj sj').trans dir.ness
  exact key _ y rfl h.ne.symm h.keeps h.changes

/-- **A variable that decides is blamed**, by all four definitions. -/
theorem Decides.blames (neg : NoNegation N) (h : Decides N u G x y) (t : FourTests) :
    t.Blames N u x y := by
  have older : ∀ v : Version, v = .original ∨ v = .updated → v.Blames N u x y := fun v hv =>
    ⟨_, (Version.single h.ne).mpr (v.passes_iff.mpr ⟨_, h.accepts neg.increasing hv⟩), rfl⟩
  cases t with
  | ness => exact h.ness neg
  | version v =>
    cases v with
    | original => exact older _ (.inl rfl)
    | updated => exact older _ (.inr rfl)
    | modified => exact h.modified neg

/-- A variable that decides still does so in every refinement. -/
theorem Decides.persists {ι : Type} {e : ι → κ} (inj : ∀ i j, e i = e j → i = j)
    {M : Model U ι (fun _ => Bool)} (ref : Refines (W := fun _ => Bool) e N M) {G : ι → Prop}
    {x y : ι} (h : Decides M u G x y) :
    Decides N u (fun k => ∃ i, G i ∧ e i = k) (e x) (e y) := by
  have act : N.actual u (e y) = M.actual u y := ref.actual u y
  have lift : ∀ (G : ι → Prop) (b : Bool), Lifts (W := fun _ => Bool) e (allTo G b)
      (allTo (fun k => ∃ i, G i ∧ e i = k) b) := by
    intro G b
    refine ⟨fun i => ?_, fun k new => allTo_out fun ⟨i, _, q⟩ => new i q⟩
    by_cases g : G i
    · rw [allTo_in g]
      exact allTo_in ⟨i, g, rfl⟩
    · rw [allTo_out g]
      exact allTo_out fun ⟨j, hj, q⟩ => g (inj _ _ q ▸ hj)
  have image : (fun k => (∃ i, G i ∧ e i = k) ∨ k = e x) =
      fun k => ∃ i, (G i ∨ i = x) ∧ e i = k := by
    funext k
    refine propext ⟨?_, ?_⟩
    · rintro (⟨i, hi, q⟩ | q)
      · exact ⟨i, .inl hi, q⟩
      · exact ⟨x, .inr rfl, q.symm⟩
    · rintro ⟨i, hi | hi, q⟩
      · exact .inl ⟨i, hi, q⟩
      · exact .inr (by rw [← q, hi])
  refine ⟨fun ⟨i, hi, q⟩ => h.x_out (inj _ _ q ▸ hi), fun ⟨i, hi, q⟩ => h.y_out (inj _ _ q ▸ hi),
    fun q => h.ne (inj _ _ q), ?_, ?_⟩
  · rw [act]
    exact (ref u _ _ (lift G _) y).trans h.keeps
  · rw [act, image, ref u _ _ (lift _ _) y]
    exact h.changes

end

end WhichStep.Structural
