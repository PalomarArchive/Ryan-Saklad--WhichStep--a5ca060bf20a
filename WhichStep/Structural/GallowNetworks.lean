module

public import WhichStep.Structural.Contributors
public import WhichStep.Structural.GallowStatement
public import WhichStep.Structural.OneRange

/-! # Causal networks and changes of one variable

This file relates the causal networks of Gallow (2021) to the question whether `x` alone could
have changed `y`. Every equation has to depend on finitely many inputs.

* If no path outside of a causal network connects two of its variables, then `x` alone could have
  changed `y` (`CausalNetwork.alone`). The contrasts are then the values after this change.
* Conversely, if `x` alone could have changed `y`, then all arrows on the directed paths from `x` to
  `y` together are a causal network, and no path outside of it connects two of its variables
  (`allPaths_causal`). This is Gallow's Proposition A.1 for a single variable.
* Every causal network of a finite model contains a minimal one (`CausalNetwork.minimal`). So in a
  finite model, `x` is a cause of `y` in Gallow's theory if `x` alone could have changed `y`
  (`alone_gallow`).
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-! ## Paths -/

section

variable {κ : Type} {R R' : κ → κ → Prop} {j k l : κ}

/-- A step and a path that continues it are a path. -/
theorem path_cons (h : R j k) (p : k = l ∨ Relation.TransGen R k l) : Relation.TransGen R j l :=
  p.elim (fun q => q ▸ .single h) fun p => (Relation.TransGen.single h).trans p

/-- A path and a step that continues it are a path. -/
theorem path_snoc (p : j = k ∨ Relation.TransGen R j k) (h : R k l) : Relation.TransGen R j l :=
  p.elim (fun q => q ▸ .single h) fun p => p.tail h

/-- A path has a first step. -/
theorem path_first (h : Relation.TransGen R j l) :
    ∃ k, R j k ∧ (k = l ∨ Relation.TransGen R k l) := by
  induction h with
  | single h => exact ⟨_, h, .inl rfl⟩
  | tail _ h ih =>
    obtain ⟨k, first, rest⟩ := ih
    exact ⟨k, first, .inr (path_snoc rest h)⟩

/-- A path has a last step. -/
theorem path_last (h : Relation.TransGen R j l) :
    ∃ k, R k l ∧ (j = k ∨ Relation.TransGen R j k) := by
  cases h with
  | single h => exact ⟨_, h, .inl rfl⟩
  | tail p h => exact ⟨_, h, .inr p⟩

/-- A larger set of arrows has more paths. -/
theorem path_mono (sub : ∀ j k, R j k → R' j k) (h : Relation.TransGen R j l) :
    Relation.TransGen R' j l := by
  induction h with
  | single h => exact .single (sub _ _ h)
  | tail _ h ih => exact ih.tail (sub _ _ h)

/-- If the rank grows with every step, then it grows along every path. -/
theorem path_rank (rank : κ → Nat) (up : ∀ j k, R j k → rank j < rank k)
    (h : Relation.TransGen R j l) : rank j < rank l := by
  induction h with
  | single h => exact up _ _ h
  | tail _ h ih => exact Nat.lt_trans ih (up _ _ h)

/-- **Induction from the end of a path to its start.** -/
theorem path_rec (h : Relation.TransGen R j l) : ∀ P : κ → Prop, (∀ k, R k l → P k) →
    (∀ i k, R i k → P k → P i) → P j := by
  induction h with
  | single h => exact fun P last _ => last _ h
  | tail _ h ih => exact fun P last step => ih P (fun k hk => step k _ hk (last _ h)) step

end

/-! ## Variables on a network -/

section

variable {U κ : Type} {W : κ → Type} {N : Model U κ W} {dev : Deviance W} {u : U} {x y : κ}
  {n : κ → κ → Prop} {c : (k : κ) → W k}

/-- A variable on the network is `x`, or an arrow of the network leads to it. -/
theorem CausalNetwork.parent (h : CausalNetwork N dev u x y n c) {k : κ} (hk : OnNetwork n k) :
    k = x ∨ ∃ j, n j k :=
  hk.elim .inr fun ⟨l, hl⟩ => h.network.start k l hl

/-- A variable on the network is `y`, or the network leads from it to `y`. -/
theorem CausalNetwork.toward (h : CausalNetwork N dev u x y n c) {k : κ} (hk : OnNetwork n k) :
    k = y ∨ Relation.TransGen n k y :=
  hk.elim (fun ⟨j, hj⟩ => h.onward j k hj) fun ⟨l, hl⟩ => .inr (path_cons hl (h.onward k l hl))

/-- No variable on the network comes after `y`. -/
theorem CausalNetwork.high (h : CausalNetwork N dev u x y n c) {k : κ} (hk : OnNetwork n k) :
    N.rank k ≤ N.rank y :=
  (h.toward hk).elim (fun q => q ▸ Nat.le_refl _) fun p =>
    Nat.le_of_lt (path_rank N.rank h.network.down p)

/-- `x` is on the network, and no variable on the network comes before it. -/
theorem CausalNetwork.low (h : CausalNetwork N dev u x y n c) : ∀ r k, N.rank k = r →
    OnNetwork n k → OnNetwork n x ∧ N.rank x ≤ N.rank k := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro k hr hk
    rcases h.parent hk with q | ⟨j, hj⟩
    · exact ⟨q ▸ hk, q ▸ Nat.le_refl _⟩
    · have l := h.network.down j k hj
      have ⟨on, low⟩ := ih _ (hr ▸ l) j rfl (.inr ⟨k, hj⟩)
      exact ⟨on, Nat.le_trans low (Nat.le_of_lt l)⟩

/-- `x` is on every causal network from `x` to `y`. -/
theorem CausalNetwork.has_start (h : CausalNetwork N dev u x y n c) : OnNetwork n x :=
  (h.low _ y rfl (.inl h.network.arrives)).1

/-- A path outside of the network leads to later variables. -/
theorem Outside.before {d r : κ} (h : Outside N u n d r) : N.rank d < N.rank r :=
  path_rank N.rank (fun _ _ h => h.1.before) h

/-! ## Networks without departure variables -/

/-- **A change has a reason.** If an intervention changes `k` without setting it, then it changes
some variable that the equation of `k` depends on. -/
theorem changed_input (fin : FiniteBefore N) {d : Act W} {k : κ} (free : d k = none)
    (ne : N.solve u d k ≠ N.actual u k) : ∃ j, Reads N u k j ∧ N.solve u d j ≠ N.actual u j := by
  refine Classical.byContradiction fun no => ne ?_
  rw [Model.solve_free _ free, actual_eqn]
  exact eqn_of_reads fin fun j _ r => Classical.byContradiction fun q => no ⟨j, r, q⟩

/-- **Where a change of `x` arrives.** If it changes `k`, then `k` is on the network, or a path
outside of the network leads from the network to `k`. -/
theorem CausalNetwork.reached (h : CausalNetwork N dev u x y n c) (fin : FiniteBefore N)
    {v : W x} : ∀ r k, N.rank k = r → N.solve u (setOne x v) k ≠ N.actual u k →
      OnNetwork n k ∨ ∃ d, OnNetwork n d ∧ Outside N u n d k := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro k hr ne
    by_cases q : k = x
    · exact .inl (q ▸ h.has_start)
    · obtain ⟨j, reads, hj⟩ := changed_input fin (also_other _ _ q) ne
      by_cases m : n j k
      · exact .inl (.inl ⟨j, m⟩)
      · rcases ih _ (hr ▸ reads.before) j rfl hj with on | ⟨d, hd, path⟩
        · exact .inr ⟨j, on, .single ⟨reads, m⟩⟩
        · exact .inr ⟨d, hd, path.tail ⟨reads, m⟩⟩

/-- **A closed network is a change of `x` alone.** If no path outside of a causal network leads from
one of its variables to another one, then `x` alone could have changed `y`. -/
theorem CausalNetwork.alone (h : CausalNetwork N dev u x y n c) (fin : FiniteBefore N)
    (closed : ∀ d r, OnNetwork n d → OnNetwork n r → ¬ Outside N u n d r) :
    CanChange N u (fun k => k = x) y := by
  -- the contrasts are the values after the change
  have key : ∀ r k, N.rank k = r → OnNetwork n k → c k = N.solve u (setOne x (c x)) k := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro k hr hk
      by_cases q : k = x
      · subst q
        exact (Model.solve_set _ (also_same _ _ _)).symm
      · have arrow := (h.parent hk).resolve_left q
        refine (h.network.contrast k arrow).trans
          (Eq.trans ?_ (Model.solve_free _ (also_other _ _ q)).symm)
        refine eqn_of_reads fin fun j hj reads => ?_
        by_cases m : n j k
        · exact (ite_eq_left m).trans (ih _ (hr ▸ hj) j rfl (.inr ⟨k, m⟩))
        · refine (ite_eq_right m).trans (Classical.byContradiction fun ne => ?_)
          rcases h.reached fin _ j rfl (Ne.symm ne) with on | ⟨d, hd, path⟩
          · exact closed j k on hk (.single ⟨reads, m⟩)
          · exact closed d k hd hk (path.tail ⟨reads, m⟩)
  exact ⟨setOne x (c x), fun k hk => also_other _ _ hk, fun q =>
    h.network.differs ((key _ y rfl (.inl h.network.arrives)).trans q)⟩

/-! ## All paths together -/

/-- The arrow from `j` to `k`: the equation of `k` depends on `j`. -/
abbrev Arrow (N : Model U κ W) (u : U) (j k : κ) : Prop := Reads N u k j

/-- **All arrows on directed paths** from `x` to `y`. -/
def allPaths (N : Model U κ W) (u : U) (x y j k : κ) : Prop :=
  Arrow N u j k ∧ (x = j ∨ Relation.TransGen (Arrow N u) x j) ∧
    (k = y ∨ Relation.TransGen (Arrow N u) k y)

/-- A path to `y` that starts at `x` or after `x` consists of such arrows. -/
theorem allPaths_path {k : κ} (h : Relation.TransGen (Arrow N u) k y)
    (reach : x = k ∨ Relation.TransGen (Arrow N u) x k) :
    Relation.TransGen (allPaths N u x y) k y := by
  refine (path_rec h (fun k => Relation.TransGen (Arrow N u) k y ∧
    ((x = k ∨ Relation.TransGen (Arrow N u) x k) → Relation.TransGen (allPaths N u x y) k y))
    (fun k arrow => ⟨.single arrow, fun reach => .single ⟨arrow, reach, .inl rfl⟩⟩)
    fun i k arrow ⟨rest, ih⟩ => ⟨path_cons arrow (.inr rest), fun reach => ?_⟩).2 reach
  exact path_cons ⟨arrow, reach, .inr rest⟩ (.inr (ih (.inr (path_snoc reach arrow))))

/-- **All paths together are a causal network** if `x` alone could have changed `y`. The contrasts
are the values after the change. No path outside of this network connects two of its variables, so
it does not matter which values are deviant. -/
theorem allPaths_causal (fin : FiniteBefore N) (dev : Deviance W) (xy : x ≠ y) {v : W x}
    (ne : N.solve u (setOne x v) y ≠ N.actual u y) :
    CausalNetwork N dev u x y (allPaths N u x y) (N.solve u (setOne x v)) := by
  -- a variable that changes is `x` or comes after `x` on a path
  have reach : ∀ r k, N.rank k = r → N.solve u (setOne x v) k ≠ N.actual u k →
      x = k ∨ Relation.TransGen (Arrow N u) x k := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro k hr ne
      by_cases q : k = x
      · exact .inl q.symm
      · obtain ⟨j, reads, hj⟩ := changed_input fin (also_other _ _ q) ne
        exact .inr (path_snoc (ih _ (hr ▸ reads.before) j rfl hj) reads)
  have path : Relation.TransGen (Arrow N u) x y := (reach _ y rfl ne).resolve_left xy
  have after : ∀ {j k}, allPaths N u x y j k → Relation.TransGen (Arrow N u) x k :=
    fun h => path_snoc h.2.1 h.1
  refine ⟨fun _ _ h => h.1, fun j k h => ?_, ⟨fun _ _ h => Reads.before h.1, fun j k h => ?_, ?_,
    fun k ⟨i, hi⟩ => ?_, ne⟩, fun d r hd hr out => ?_⟩
  · exact h.2.2.imp id fun p => allPaths_path p (.inr (after h))
  · rcases h.2.1 with q | p
    · exact .inl q.symm
    · obtain ⟨i, last, before⟩ := path_last p
      exact .inr ⟨i, last, before, .inr (path_cons h.1 h.2.2)⟩
  · obtain ⟨j, last, before⟩ := path_last path
    exact ⟨j, last, before, .inl rfl⟩
  · have kx : k ≠ x := by
      rintro rfl
      exact Nat.lt_irrefl _ (path_rank N.rank (fun _ _ h => Reads.before h) (after hi))
    refine (Model.solve_free _ (also_other _ _ kx)).trans (eqn_of_reads fin fun j hj reads => ?_)
    by_cases m : allPaths N u x y j k
    · exact (ite_eq_left m).symm
    · refine Eq.trans ?_ (ite_eq_right m).symm
      exact Classical.byContradiction fun ne => m ⟨reads, reach _ j rfl ne, hi.2.2⟩
  · -- the first step of a path outside of the network would be in the network
    obtain ⟨l, ⟨first, off⟩, rest⟩ := path_first out
    refine absurd ⟨first, ?_, ?_⟩ off
    · exact hd.elim (fun ⟨_, h⟩ => .inr (after h)) fun ⟨_, h⟩ => h.2.1
    · have on : r = y ∨ Relation.TransGen (Arrow N u) r y :=
        hr.elim (fun ⟨_, h⟩ => h.2.2) fun ⟨_, h⟩ => .inr (path_cons h.1 h.2.2)
      rcases rest with q | rest
      · exact q ▸ on
      · have rest := path_mono (R' := Arrow N u) (fun _ _ h => h.1) rest
        exact .inr (on.elim (fun q => q ▸ rest) rest.trans)

/-! ## Minimal networks -/

/-- The members of a finite list can be numbered. -/
theorem exists_numbers {α : Type} (l : List α) (all : ∀ a, a ∈ l) :
    ∃ f : α → Nat, (∀ a b, f a = f b → a = b) ∧ ∀ a, f a < l.length := by
  have place : ∀ a, ∃ n, l[n]? = some a := fun a => List.mem_iff_getElem?.mp (all a)
  refine ⟨fun a => (place a).choose, fun a b q => ?_, fun a => ?_⟩
  · have ha := (place a).choose_spec
    have hb := (place b).choose_spec
    exact Option.some.inj (ha.symm.trans ((congrArg (fun n => l[n]?) q).trans hb))
  · exact (List.getElem?_eq_some_iff.mp (place a).choose_spec).1

/-- **Every causal network of a finite model contains a minimal one.** -/
theorem CausalNetwork.minimal (h : CausalNetwork N dev u x y n c)
    (size : ∃ l : List κ, ∀ k, k ∈ l) : ∃ n' c', CausalNetwork N dev u x y n' c' ∧
      MinimalNetwork N dev u x y n' ∧ ∀ j k, n' j k → n j k := by
  obtain ⟨l, all⟩ := size
  obtain ⟨f, inj, bound⟩ := exists_numbers (l.flatMap fun a => l.map fun b => (a, b))
    fun ⟨a, b⟩ => List.mem_flatMap.mpr ⟨a, all a, List.mem_map.mpr ⟨b, all b, rfl⟩⟩
  obtain ⟨D, sub, ⟨c', h'⟩, least⟩ := minimal_group f inj _
    (fun D => ∃ c', CausalNetwork N dev u x y (fun j k => D (j, k)) c') (fun p => n p.1 p.2)
    (fun p _ => bound p) ⟨c, h⟩
  exact ⟨fun j k => D (j, k), c', h', fun n' c'' h'' sub' j k =>
    least (fun p => n' p.1 p.2) (fun p => sub' p.1 p.2) ⟨c'', h''⟩ (j, k), fun j k => sub (j, k)⟩

/-- **Whoever could have changed `y` alone is a cause in Gallow's theory**, in every model with
finitely many variables and whatever counts as deviant. -/
theorem alone_gallow (size : ∃ l : List κ, ∀ k, k ∈ l) (dev : Deviance W) (xy : x ≠ y)
    (alone : CanChange N u (fun k => k = x) y) : GallowCause N dev u x y := by
  obtain ⟨v, _, ne⟩ := canChange_iff.mp alone
  obtain ⟨l, all⟩ := size
  obtain ⟨n, c, h, least, _⟩ :=
    (allPaths_causal (finiteBefore_of_list N l all) dev xy ne).minimal ⟨l, all⟩
  exact ⟨c x, c y, n, c, h, least, rfl, rfl⟩

end

end WhichStep.Structural
