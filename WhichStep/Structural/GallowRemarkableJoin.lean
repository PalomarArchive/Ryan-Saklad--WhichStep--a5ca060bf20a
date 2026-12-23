module

public import WhichStep.Structural.GallowLimits
public import WhichStep.Structural.GallowRemarkableStatement

/-! # Joining changes at a common contrast

Two networks that meet only at the endpoint of the first can be joined if their contrasts
there agree and the actual value of every member is more deviant than its contrast.
The two sides occupy disjoint rank intervals apart from the join.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

namespace RemarkableLink

variable {U ι : Type} {V : ι → Type} {M : Model U ι V} {dev : Deviance V} {u : U}

/-- A network with the specified endpoint values on which every contrast is less deviant. -/
def Carries (M : Model U ι V) (dev : Deviance V) (u : U) (p q : Sigma V) : Prop :=
  ∃ n c, CausalNetwork M dev u p.1 q.1 n c ∧ c p.1 = p.2 ∧ c q.1 = q.2 ∧
    ∀ i, OnNetwork n i → dev i (M.actual u i) (c i)

/-- All new outside paths have the required endpoints, even those spanning the join. -/
theorem Carries.trans {p q r : Sigma V} (left : Carries M dev u p q)
    (right : Carries M dev u q r) : Carries M dev u p r := by
  obtain ⟨a, s, A, sx, sz, ds⟩ := left
  obtain ⟨b, t, B, tz, ty, dt⟩ := right
  let n := fun j k => a j k ∨ b j k
  let c := fun i => if OnNetwork a i then s i else t i
  have low {k} (h : OnNetwork b k) := (B.low _ k rfl h).2
  have above {j k} (h : b j k) : M.rank q.1 < M.rank k :=
    Nat.lt_of_le_of_lt (low (.inr ⟨_, h⟩)) (B.network.down j k h)
  have first {i} (h : OnNetwork a i) : c i = s i := ite_eq_left h
  have second {i} (h : OnNetwork b i) : c i = t i := by
    by_cases g : OnNetwork a i
    · rcases B.parent h with e | ⟨_, h'⟩
      · subst i; exact (first g).trans (sz.trans tz.symm)
      · exact absurd (above h') (Nat.not_lt.mpr (A.high g))
    · exact ite_eq_right g
  have deviant (k) (h : OnNetwork n k) : dev k (M.actual u k) (c k) := by
    have split : OnNetwork a k ∨ OnNetwork b k := by
      rcases h with ⟨j, h | h⟩ | ⟨j, h | h⟩
      · exact .inl (.inl ⟨j, h⟩)
      · exact .inr (.inl ⟨j, h⟩)
      · exact .inl (.inr ⟨j, h⟩)
      · exact .inr (.inr ⟨j, h⟩)
    rcases split with h | h
    · rw [first h]; exact ds _ h
    · rw [second h]; exact dt _ h
  have endB := second (.inl B.network.arrives)
  have arrows : ∀ j k, n j k → Reads M u k j :=
    fun j k h => h.elim (A.arrows j k) (B.arrows j k)
  have exit : Relation.TransGen n q.1 r.1 := by
    apply path_mono (R := b) (fun _ _ h => Or.inr h)
    refine (B.toward B.has_start).resolve_left ?_
    intro e
    obtain ⟨j, h⟩ := B.network.arrives
    exact Nat.ne_of_lt (above h) (congrArg M.rank e)
  refine ⟨n, c, ⟨arrows, ?_, ⟨fun j k h => (arrows j k h).before, ?_, ?_, ?_,
    fun e => B.network.differs (endB.symm.trans e)⟩,
    fun i j hi hj _ => ⟨deviant i hi, deviant j hj⟩⟩,
    (first A.has_start).trans sx, endB.trans ty, deviant⟩
  · rintro j k (h | h)
    · right
      rcases A.onward j k h with e | m
      · exact e.symm ▸ exit
      · exact (path_mono (R' := n) (fun _ _ h => Or.inl h) m).trans exit
    · exact (B.onward j k h).imp id (path_mono fun _ _ h => Or.inr h)
  · rintro j k (h | h)
    · exact (A.network.start j k h).imp id (fun ⟨i, e⟩ => ⟨i, Or.inl e⟩)
    · right
      rcases B.network.start j k h with e | ⟨i, e⟩
      · obtain ⟨i, g⟩ := A.network.arrives
        exact ⟨i, Or.inl (e.symm ▸ g)⟩
      · exact ⟨i, Or.inr e⟩
  · obtain ⟨i, g⟩ := B.network.arrives
    exact ⟨i, Or.inr g⟩
  · rintro k ⟨i, h | h⟩
    · have hk : OnNetwork a k := .inl ⟨i, h⟩
      rw [first hk, A.network.contrast k ⟨i, h⟩]
      congr 1
      funext j _
      have impossible : ¬ b j k := fun e => Nat.not_le_of_gt (above e) (A.high hk)
      by_cases e : a j k
      · rw [ite_eq_left e, ite_eq_left (show n j k from Or.inl e), first (.inr ⟨_, e⟩)]
      · simp [n, e, impossible]
    · rw [second (.inl ⟨i, h⟩), B.network.contrast k ⟨i, h⟩]
      congr 1
      funext j _
      have impossible : ¬ a j k := fun e => Nat.not_le_of_gt (above h) (A.high (.inl ⟨_, e⟩))
      by_cases e : b j k
      · rw [ite_eq_left e, ite_eq_left (show n j k from Or.inr e), second (.inr ⟨_, e⟩)]
      · simp [n, e, impossible]

/-- A change carries the chosen values across every refinement with remarkable additions. -/
theorem carries {p q : Sigma V} (h : RemarkableLink M dev u p q)
    {ν : Type} {V' : ν → Type} {N : Model U (ι ⊕ ν) (Sum.elim V V')}
    (fin : FiniteBefore N) (ref : Refines (Sum.inl (α := ι)) N M) :
    Carries N (withGrades dev (remarkable N u)) u ⟨.inl p.1, p.2⟩ ⟨.inl q.1, q.2⟩ := by
  obtain ⟨ne, d, budget, hp, hq, diff, down⟩ := h
  let D := push (W := Sum.elim V V') Sum.inl d
  have lift : Lifts (W := Sum.elim V V') Sum.inl d D := push_lifts inl_inj _
  have same : ∀ i, N.solve u D (.inl i) = M.solve u d i := ref u d D lift
  have act : ∀ i, N.actual u (.inl i) = M.actual u i := ref.actual u
  have held : ∀ k, k ≠ .inl p.1 → D k = none ∨ D k = some (N.actual u k) := by
    rintro (i | j) neq
    · rw [lift.1, act]
      exact (budget i).resolve_left fun e => neq (congrArg _ e)
    · exact .inl (lift.2 _ fun _ => inl_ne_inr)
  have deviant : ∀ k, N.solve u D k ≠ N.actual u k →
      withGrades dev (remarkable N u) k (N.actual u k) (N.solve u D k) := by
    rintro (i | j) change
    · have old := down i fun e => change ((same i).trans (e.trans (act i).symm))
      rw [← same i, ← act i] at old
      exact old
    · exact remarkable_deviant change
  have hit : N.solve u D (.inl q.1) ≠ N.actual u (.inl q.1) :=
    fun e => diff (hq.symm.trans ((same _).symm.trans (e.trans (act _))))
  have net := changedPaths_causal fin (fun e => ne (Sum.inl.inj e)) held hit deviant
  refine ⟨_, _, net, (same _).trans hp, (same _).trans hq, fun i on => deviant i ?_⟩
  rcases on with ⟨j, a⟩ | ⟨j, a⟩
  · exact a.1.2.2
  · exact a.1.2.1

end RemarkableLink

/-- A chain of any positive length gives a cause. A minimal subnetwork suffices. -/
theorem gallow_remarkable_chain : GallowRemarkableChain := by
  intro U ι V M dev u p q size path ν V' N size' ref
  have both := sum_finite size size'
  have fin : FiniteBefore N := by
    obtain ⟨l, all⟩ := both
    exact finiteBefore_of_list _ l all
  have joined : RemarkableLink.Carries N (withGrades dev (remarkable N u)) u
      ⟨.inl p.1, p.2⟩ ⟨.inl q.1, q.2⟩ := by
    induction path with
    | single h => exact h.carries fin ref
    | tail _ h ih => exact ih.trans (h.carries fin ref)
  obtain ⟨_, _, net, _⟩ := joined
  obtain ⟨n, c, h, least, _⟩ := net.minimal both
  exact ⟨_, _, n, c, h, least, rfl, rfl⟩

end WhichStep.Structural
