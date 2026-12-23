module

public import WhichStep.Structural.GallowRemarkableJoin

/-! # Verdicts for remarkable additions with one old mediator or parallel routes

Only the old paths between the two endpoints at the given context are restricted.
Any number of variables may lie elsewhere or be added in a refinement.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

namespace RemarkableLink

variable {U ι : Type} {V : ι → Type} {M : Model U ι V} {dev : Deviance V} {u : U}
  {x y j k : ι} {n : ι → ι → Prop} {c : (i : ι) → V i}

/-- A network arrow out of the only selected parent gives one intervention.
Set the parent to its contrast, free the child, and hold everything else. -/
theorem of_one_parent (net : CausalNetwork M dev u x y n c)
    (edge : n j k) (one : ∀ i, n i k → i = j) (hit : c k ≠ M.actual u k)
    (start : c j ≠ M.actual u j → dev j (M.actual u j) (c j))
    (stop : dev k (M.actual u k) (c k)) :
    c j ≠ M.actual u j ∧ RemarkableLink M dev u ⟨j, c j⟩ ⟨k, c k⟩ := by
  have lt := net.network.down j k edge
  have ne : j ≠ k := fun e => Nat.ne_of_lt lt (congrArg M.rank e)
  let d := fun i => if i = k then none else some (if n i k then c i else M.actual u i)
  have before (i) (hi : M.rank i < M.rank k) :
      M.solve u d i = if n i k then c i else M.actual u i := by
    exact M.solve_set (ite_eq_right fun e => Nat.ne_of_lt hi (congrArg M.rank e))
  have result : M.solve u d k = c k := by
    rw [M.solve_free (show d k = none from ite_eq_left rfl), net.network.contrast k ⟨j, edge⟩]
    congr 1
    funext i hi
    exact before i hi
  have source : M.solve u d j = c j := (before j lt).trans (ite_eq_left edge)
  have rest (i) (ij : i ≠ j) (ik : i ≠ k) : d i = some (M.actual u i) := by
    have no : ¬ n i k := fun h => ij (one i h)
    simp [d, ik, no]
  have diff : c j ≠ M.actual u j := by
    intro e
    apply hit
    rw [net.network.contrast k ⟨j, edge⟩, actual_eqn]
    congr 1
    funext i _
    by_cases h : n i k
    · rw [ite_eq_left h, one i h]; exact e
    · exact ite_eq_right h
  refine ⟨diff, ne, d, ?_, source, result, hit, ?_⟩
  · intro i
    by_cases ij : i = j
    · exact .inl ij
    by_cases ik : i = k
    · exact .inr (.inl (ite_eq_left ik))
    · exact .inr (.inr (rest i ij ik))
  · intro i changed
    by_cases ij : i = j
    · subst i; rw [source]; exact start diff
    by_cases ik : i = k
    · subst i; rw [result]; exact stop
    exact absurd (M.solve_set (rest _ ij ik)) changed

private theorem route_of_path (h : Relation.TransGen (Arrow M u) j k) :
    ∃ p, Route M u k j p := by
  induction h with
  | single a => exact ⟨[], a⟩
  | @tail i k path a ih =>
    clear path
    obtain ⟨p, hp⟩ := ih
    refine ⟨p ++ [i], ?_⟩
    induction p generalizing j with
    | nil => exact ⟨hp, a⟩
    | cons z p ih => exact ⟨hp.1, ih hp.2⟩

private theorem bridge (p : Relation.TransGen (Arrow M u) x k)
    (q : Relation.TransGen (Arrow M u) k y) : Between M u x y k := by
  obtain ⟨s, hs⟩ := route_of_path p
  obtain ⟨t, ht⟩ := route_of_path q
  refine ⟨s ++ k :: t, ?_, List.mem_append.mpr (.inr (by simp))⟩
  clear p
  induction s generalizing x with
  | nil => exact ⟨hs, ht⟩
  | cons z s ih => exact ⟨hs.1, ih hs.2⟩

private theorem from_start (net : CausalNetwork M dev u x y n c) (on : OnNetwork n k)
    (other : k ≠ x) : Relation.TransGen (Arrow M u) x k := by
  have step : ∀ r i, M.rank i = r → OnNetwork n i → i ≠ x →
      Relation.TransGen (Arrow M u) x i := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro i hr inside neq
      obtain ⟨a, g⟩ := (net.parent inside).resolve_left neq
      by_cases e : a = x
      · subst a; exact .single (net.arrows _ _ g)
      · exact (ih _ (hr ▸ net.network.down a i g) a rfl (.inr ⟨i, g⟩) e).tail
          (net.arrows _ _ g)
  exact step _ k rfl on other

private theorem to_finish (net : CausalNetwork M dev u x y n c) (on : OnNetwork n k)
    (other : k ≠ y) : Relation.TransGen (Arrow M u) k y :=
  path_mono net.arrows ((net.toward on).resolve_left other)

private theorem between (net : CausalNetwork M dev u x y n c) (on : OnNetwork n k)
    (kx : k ≠ x) (ky : k ≠ y) : Between M u x y k :=
  bridge (from_start net on kx) (to_finish net on ky)

/-- A path meeting an intermediate variable has one arrow on each side of it. -/
private theorem single (one : ∀ i j, Between M u x y i → Between M u x y j → i = j)
    {R : ι → ι → Prop} (sub : ∀ i j, R i j → Arrow M u i j)
    (left : Relation.TransGen R x k) (right : Relation.TransGen R k y) :
    R x k ∧ R k y := by
  have kbetween := bridge (path_mono sub left) (path_mono sub right)
  constructor
  · obtain ⟨i, e, first⟩ := path_last left
    rcases first with rfl | p
    · exact e
    · have eq := one i k (bridge (path_mono sub p)
        (path_mono sub (path_cons e (.inr right)))) kbetween
      exact absurd (congrArg M.rank eq) (Nat.ne_of_lt (sub _ _ e).before)
  · obtain ⟨i, e, last⟩ := path_first right
    rcases last with rfl | p
    · exact e
    · have eq := one k i kbetween (bridge (path_mono sub (left.tail e)) (path_mono sub p))
      exact absurd (congrArg M.rank eq) (Nat.ne_of_lt (sub _ _ e).before)

private theorem middle_edges (net : CausalNetwork M dev u x y n c)
    (one : ∀ i j, Between M u x y i → Between M u x y j → i = j)
    (on : OnNetwork n k) (kx : k ≠ x) (ky : k ≠ y) :
    (∀ i, n i k → i = x) ∧ n x k ∧ n k y := by
  have mid := between net on kx ky
  have first : ∀ i, n i k → i = x := by
    intro i e
    refine byContradiction fun ne => ?_
    have iy : i ≠ y := fun eq => Nat.not_lt_of_ge (net.high on)
      (eq ▸ net.network.down i k e)
    exact Nat.ne_of_lt (net.network.down _ _ e)
      (congrArg _ (one _ _ (between net (.inr ⟨k, e⟩) ne iy) mid))
  obtain ⟨i, g⟩ := (net.parent on).resolve_left kx
  have xk : n x k := first i g ▸ g
  exact ⟨first, xk, (single one net.arrows (.single xk)
    ((net.toward on).resolve_left ky)).2⟩

private theorem endpoints (net : CausalNetwork M dev u x y n c)
    (one : ∀ i j, Between M u x y i → Between M u x y j → i = j)
    (hj : OnNetwork n j) (hk : OnNetwork n k) (out : Outside M u n j k) :
    j = x ∧ k = y := by
  have cut : Relation.TransGen (Arrow M u) j k :=
    path_mono (fun _ _ h => h.1) out
  have eq : j = x := by
    refine byContradiction fun ne => ?_
    have jy : j ≠ y := fun eq => Nat.not_lt_of_ge (net.high hk) (eq ▸ out.before)
    have jy' := middle_edges net one hj ne jy
    have eq : k = y := by
      refine byContradiction fun ky => ?_
      have a := from_start net hj ne
      have b := to_finish net hk ky
      exact Nat.ne_of_lt out.before (congrArg M.rank
        (one _ _ (bridge a (cut.trans b)) (bridge (a.trans cut) b)))
    subst k
    obtain ⟨i, e, tail⟩ := path_first out
    rcases tail with rfl | rest
    · exact e.2 jy'.2.2
    · have a := from_start net hj ne
      have b : Relation.TransGen (Arrow M u) i y := path_mono (fun _ _ e => e.1) rest
      exact Nat.ne_of_lt e.1.before (congrArg M.rank
        (one _ _ (bridge a cut) (bridge (a.tail e.1) b)))
  subst j
  refine ⟨rfl, ?_⟩
  refine byContradiction fun ky => ?_
  have kx : k ≠ x := fun e => Nat.ne_of_lt out.before (congrArg M.rank e.symm)
  have first := (middle_edges net one hk kx ky).2.1
  obtain ⟨i, e, head⟩ := path_last out
  rcases head with rfl | rest
  · exact e.2 first
  · have a : Relation.TransGen (Arrow M u) x i := path_mono (fun _ _ e => e.1) rest
    have b := to_finish net hk ky
    exact Nat.ne_of_lt e.1.before (congrArg M.rank
      (one _ _ (bridge a (path_cons e.1 (.inr b))) (bridge cut b)))

/-- With at most one intermediate variable, a network with an outside path either uses
only the direct arrow or uses only the two successive arrows. -/
theorem chain_of_outside (net : CausalNetwork M dev u x y n c)
    (one : ∀ i j, Between M u x y i → Between M u x y j → i = j)
    (grade : ∀ i, Between M u x y i → ∀ v, v ≠ M.actual u i → dev i (M.actual u i) v)
    (hj : OnNetwork n j) (hk : OnNetwork n k) (out : Outside M u n j k) :
    Relation.TransGen (RemarkableLink M dev u) ⟨x, c x⟩ ⟨y, c y⟩ := by
  obtain ⟨rfl, rfl⟩ := endpoints net one hj hk out
  obtain ⟨start, stop⟩ := net.deviant _ _ hj hk out
  by_cases direct : n j k
  · obtain ⟨z, cut, tail⟩ := path_first out
    have rest := tail.resolve_left fun e => cut.2 (e.symm ▸ direct)
    have mid := bridge (M := M) (u := u) (.single cut.1)
      (path_mono (fun _ _ e => e.1) rest)
    have only : ∀ i, n i k → i = j := by
      intro i edge
      refine byContradiction fun ne => ?_
      have ik : i ≠ k := fun e => Nat.ne_of_lt (net.network.down _ _ edge) (congrArg M.rank e)
      have on : OnNetwork n i := .inl (net.parent (.inr ⟨_, edge⟩) |>.resolve_left ne)
      have first := (middle_edges net one on ne ik).2.1
      exact cut.2 (one i z (between net on ne ik) mid ▸ first)
    exact .single (of_one_parent net direct only net.network.differs (fun _ => start) stop).2
  · obtain ⟨z, edge⟩ := net.network.arrives
    have zj : z ≠ j := fun e => direct (e ▸ edge)
    have zk : z ≠ k := fun e => Nat.ne_of_lt (net.network.down _ _ edge) (congrArg M.rank e)
    have mid := between net (.inr ⟨k, edge⟩) zj zk
    have only : ∀ i, n i k → i = z := by
      intro i g
      have ij : i ≠ j := fun e => direct (e ▸ g)
      have ik : i ≠ k := fun e => Nat.ne_of_lt (net.network.down _ _ g) (congrArg M.rank e)
      exact one _ _ (between net (.inr ⟨k, g⟩) ij ik) mid
    obtain ⟨diff, last⟩ := of_one_parent net edge only net.network.differs (grade z mid _) stop
    obtain ⟨prev, arrow, _⟩ := middle_edges net one (.inr ⟨k, edge⟩) zj zk
    have first := (of_one_parent net arrow prev diff (fun _ => start) (grade z mid _ diff)).2
    exact (Relation.TransGen.single first).tail last

private theorem along (net : CausalNetwork M dev u x y n c) (on : OnNetwork n k) :
    k = x ∨ k = y ∨ Between M u x y k := by
  by_cases kx : k = x
  · exact .inl kx
  by_cases ky : k = y
  · exact .inr (.inl ky)
  exact .inr (.inr (between net on kx ky))

private theorem parallel_ends (net : CausalNetwork M dev u x y n c)
    (routes : ParallelRoutes M u x y)
    (hj : OnNetwork n j) (hk : OnNetwork n k) (out : Outside M u n j k) :
    j = x ∧ k = y := by
  have to_k : k = y ∨ Relation.TransGen (Arrow M u) k y :=
    (net.toward hk).imp id (path_mono net.arrows)
  have from_j : x = j ∨ Relation.TransGen (Arrow M u) x j := by
    by_cases e : j = x
    · exact .inl e.symm
    · exact .inr (from_start net hj e)
  constructor
  · refine byContradiction fun ne => ?_
    have jy : j ≠ y := fun e => Nat.not_lt_of_ge (net.high hk) (e ▸ out.before)
    obtain ⟨i, step, _⟩ := path_first ((net.toward hj).resolve_left jy)
    obtain ⟨r, cut, last⟩ := path_first out
    have right : r = y ∨ Relation.TransGen (Arrow M u) r y := by
      rcases last with rfl | rest
      · exact to_k
      · have p : Relation.TransGen (Arrow M u) r k := path_mono (fun _ _ e => e.1) rest
        exact .inr (to_k.elim (fun eq => eq ▸ p) (fun q => p.trans q))
    have mid : r = x ∨ r = y ∨ Between M u x y r :=
      .inr (right.imp id (bridge (path_snoc from_j cut.1)))
    have eq := (routes.2 j (between net hj ne jy) i r
      (along net (.inl ⟨j, step⟩)) mid).2 (net.arrows _ _ step) cut.1
    exact cut.2 (eq ▸ step)
  · refine byContradiction fun ne => ?_
    have kx : k ≠ x := fun e => Nat.not_lt_of_ge (net.low _ j rfl hj).2 (e ▸ out.before)
    obtain ⟨i, step⟩ := (net.parent hk).resolve_left kx
    obtain ⟨r, cut, first⟩ := path_last out
    have left : x = r ∨ Relation.TransGen (Arrow M u) x r := by
      rcases first with rfl | rest
      · exact from_j
      · have p : Relation.TransGen (Arrow M u) j r := path_mono (fun _ _ e => e.1) rest
        exact .inr (from_j.elim (fun eq => eq.symm ▸ p) (fun q => q.trans p))
    have mid : r = x ∨ r = y ∨ Between M u x y r :=
      left.imp Eq.symm (fun p => .inr (bridge p (path_cons cut.1 to_k)))
    have eq := (routes.2 k (between net hk kx ne) i r
      (along net (.inr ⟨k, step⟩)) mid).1 (net.arrows _ _ step) cut.1
    exact cut.2 (eq ▸ step)

/-- If a verdict uses an omitted route, holding all off-network variables suffices. -/
theorem parallel_link (net : CausalNetwork M dev u x y n c) (fin : FiniteBefore M)
    (routes : ParallelRoutes M u x y) (xy : x ≠ y)
    (grade : ∀ i, Between M u x y i → ∀ v, v ≠ M.actual u i → dev i (M.actual u i) v)
    (hj : OnNetwork n j) (hk : OnNetwork n k) (out : Outside M u n j k) :
    RemarkableLink M dev u ⟨x, c x⟩ ⟨y, c y⟩ := by
  have induced (i l) (hi : OnNetwork n i) (hl : OnNetwork n l)
      (reads : Reads M u l i) : n i l := by
    refine byContradiction fun no => ?_
    obtain ⟨rfl, rfl⟩ := parallel_ends net routes hi hl (.single ⟨reads, no⟩)
    exact routes.1 reads
  obtain ⟨rfl, rfl⟩ := parallel_ends net routes hj hk out
  obtain ⟨start, stop⟩ := net.deviant _ _ hj hk out
  let t := fun i => if OnNetwork n i then c i else M.actual u i
  let d := fun i => if i = j then some (c i)
    else if OnNetwork n i then none else some (M.actual u i)
  have same : t = M.solve u d := by
    apply M.solve_unique
    intro i
    by_cases a : i = j
    · subst i; simp [t, d, hj]
    by_cases b : OnNetwork n i
    · simpa only [d, t, ite_eq_right a, ite_eq_left b, Option.getD_none] using
        (net.network.contrast i ((net.parent b).resolve_left a)).trans
          (eqn_of_reads fin (a' := fun l _ => t l) fun l _ read => by
            by_cases on : OnNetwork n l
            · exact (ite_eq_left (induced _ _ on b read)).trans (ite_eq_left on).symm
            · have no : ¬ n l i := fun h => on (.inr ⟨i, h⟩)
              exact (ite_eq_right no).trans (ite_eq_right on).symm)
    · simp [d, t, a, b]
  refine ⟨xy, d, ?_, ?_, ?_, net.network.differs, ?_⟩
  · intro i
    by_cases h : i = j
    · exact .inl h
    by_cases g : OnNetwork n i <;> simp [d, h, g]
  · exact (congrFun same j).symm.trans (ite_eq_left hj)
  · exact (congrFun same k).symm.trans (ite_eq_left hk)
  · intro i diff
    rw [← same] at diff ⊢
    have on : OnNetwork n i := byContradiction fun no => diff (ite_eq_right no)
    have e : t i = c i := ite_eq_left on
    rw [e] at diff ⊢
    rcases along net on with rfl | rfl | m
    · exact start
    · exact stop
    · exact grade i m _ diff

/-- A chain for every network admitting an outside path suffices for finality of all
original yes verdicts. Networks with no outside path already give a change by x alone. -/
theorem final_of_chains (lt : M.rank x < M.rank y)
    (varies : ∃ a, a ≠ M.actual u x) (alternative : ∃ b, b ≠ M.actual u y)
    (size : ∃ l : List ι, ∀ i, i ∈ l)
    (chains : ∀ n c, CausalNetwork M dev u x y n c →
      ∀ j k, OnNetwork n j → OnNetwork n k → Outside M u n j k →
      Relation.TransGen (RemarkableLink M dev u) ⟨x, c x⟩ ⟨y, c y⟩) :
    GallowRemarkableFinal M dev u x y := by
  have ne : x ≠ y := fun e => Nat.ne_of_lt lt (congrArg M.rank e)
  constructor
  · intro same
    obtain ⟨a, ha⟩ := varies
    obtain ⟨b, hb⟩ := alternative
    obtain ⟨ν, V', N, extra, ref, decide⟩ := grades_decide U ι V M y (fun _ => b) size
    exact (same ν V' N extra ref).mp ⟨a, b, (decide u dev x ne).2 lt hb a ha⟩
  · intro original ν V' N extra ref
    refine ⟨fun _ => original, fun _ => ?_⟩
    obtain ⟨_, _, n, c, net, _⟩ := original
    by_cases ex : ∃ j k, OnNetwork n j ∧ OnNetwork n k ∧ Outside M u n j k
    · obtain ⟨j, k, hj, hk, path⟩ := ex
      exact gallow_remarkable_chain U ι V M dev u _ _ size
        (chains n c net j k hj hk path) ν V' N extra ref
    · obtain ⟨l, all⟩ := size
      have alone := net.alone (finiteBefore_of_list M l all)
        (fun j k hj hk path => ex ⟨j, k, hj, hk, path⟩)
      exact alone_gallow (sum_finite ⟨l, all⟩ extra) _ (fun e => ne (Sum.inl.inj e))
        ((canChange_single inl_inj ref).mpr alone)

end RemarkableLink

/-- **Exact test with at most one old mediator.** -/
theorem gallow_remarkable_mediator : GallowRemarkableMediator := by
  intro U ι V M dev u x y lt varies alternative size one grade
  exact RemarkableLink.final_of_chains lt varies alternative size fun _ _ net _ _ =>
    RemarkableLink.chain_of_outside net one grade

/-- **Exact test with parallel routes and no direct shortcut.** -/
theorem gallow_remarkable_parallel : GallowRemarkableParallel := by
  intro U ι V M dev u x y lt varies alternative size routes grade
  refine RemarkableLink.final_of_chains lt varies alternative size ?_
  intro n c net j k hj hk path
  obtain ⟨l, all⟩ := size
  exact .single (RemarkableLink.parallel_link net (finiteBefore_of_list M l all)
    routes (fun e => Nat.ne_of_lt lt (congrArg M.rank e)) grade hj hk path)

end WhichStep.Structural
