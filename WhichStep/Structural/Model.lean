module


/-! # Recursive structural models, interventions, refinements and projections

Values, contexts and index types are arbitrary. A model is recursive: each
variable has a rank, and an equation reads only the context and variables of
smaller rank. Nothing in this file needs finiteness.
-/

@[expose] public section

namespace WhichStep.Structural

/-- A recursive structural model with contexts `U`, variables `ι`, values `V i`. -/
structure Model (U : Type) (ι : Type) (V : ι → Type) where
  rank : ι → Nat
  eqn : U → (i : ι) → ((j : ι) → rank j < rank i → V j) → V i

/-- An intervention sets some variables and leaves the others (`none`) alone. -/
abbrev Act {ι : Type} (V : ι → Type) := (i : ι) → Option (V i)

section

variable {U ι : Type} {V : ι → Type}

/-- The solution of the model under an intervention. -/
def Model.solve (M : Model U ι V) (u : U) (d : Act V) (i : ι) : V i :=
  (d i).getD (M.eqn u i (fun j _ => M.solve u d j))
termination_by M.rank i

/-- What happens when nobody intervenes. -/
def Model.actual (M : Model U ι V) (u : U) : (i : ι) → V i :=
  M.solve u (fun _ => none)

theorem Model.solve_set (M : Model U ι V) {u : U} {d : Act V} {i : ι} {v : V i}
    (h : d i = some v) : M.solve u d i = v := by
  rw [Model.solve, h]; rfl

theorem Model.solve_free (M : Model U ι V) {u : U} {d : Act V} {i : ι}
    (h : d i = none) : M.solve u d i = M.eqn u i (fun j _ => M.solve u d j) := by
  rw [Model.solve, h]; rfl

/-- The solution is the only assignment that satisfies the modified equations. -/
theorem Model.solve_unique (M : Model U ι V) (u : U) (d : Act V) (x : (i : ι) → V i)
    (h : ∀ i, x i = (d i).getD (M.eqn u i (fun j _ => x j))) : x = M.solve u d := by
  have key : ∀ r i, M.rank i = r → x i = M.solve u d i := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro i hr
      rw [h i, Model.solve]
      congr 2
      funext j hj
      exact ih _ (hr ▸ hj) j rfl
  exact funext fun i => key _ i rfl

/-- **Holding a variable at the value it already has changes nothing.** `P` is
a set of variables that contains the predecessors of its members. If on `P` the
interventions agree, except that `d'` may also hold variables at the values they
take under `d`, then the solutions agree on `P`. -/
theorem Model.hold (M : Model U ι V) (u : U) (d d' : Act V) (P : ι → Prop)
    (down : ∀ i j, P i → M.rank j < M.rank i → P j)
    (h : ∀ i, P i → d' i = d i ∨ d' i = some (M.solve u d i)) :
    ∀ i, P i → M.solve u d' i = M.solve u d i := by
  have key : ∀ r i, M.rank i = r → P i → M.solve u d' i = M.solve u d i := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro i hr hp
      rcases h i hp with e | e
      · cases hd : d i with
        | some v => rw [M.solve_set (e.trans hd), M.solve_set hd]
        | none =>
          rw [M.solve_free (e.trans hd), M.solve_free hd]
          congr 1
          funext j hj
          exact ih (M.rank j) (hr ▸ hj) j rfl (down i j hp hj)
      · exact M.solve_set e
  exact fun i hi => key _ i rfl hi

end

/-- `D` is the intervention `d` on the old variables and leaves new ones alone. -/
def Lifts {ι κ : Type} {W : κ → Type} (e : ι → κ)
    (d : Act (fun i => W (e i))) (D : Act W) : Prop :=
  (∀ i, D (e i) = d i) ∧ ∀ k, (∀ i, e i ≠ k) → D k = none

/-- `N` **refines** `M` along `e`: every intervention on the old variables has
the same effect on the old variables, in every context. The new variables and
the equations of `N` are otherwise unrestricted. -/
def Refines {U ι κ : Type} {W : κ → Type} (e : ι → κ)
    (N : Model U κ W) (M : Model U ι (fun i => W (e i))) : Prop :=
  ∀ u d D, Lifts e d D → ∀ i, N.solve u D (e i) = M.solve u d i

section

open Classical
variable {U ι κ : Type} {W : κ → Type}

/-- Extend a partial choice along an embedding. -/
noncomputable def push (e : ι → κ) (d : Act (fun i => W (e i))) : Act W :=
  fun k => if h : ∃ i, e i = k then h.choose_spec ▸ d h.choose else none

theorem push_old {e : ι → κ} (inj : ∀ i j, e i = e j → i = j)
    (d : Act (fun i => W (e i))) (i : ι) : push e d (e i) = d i := by
  have h : ∃ j, e j = e i := ⟨i, rfl⟩
  have gen : ∀ (j : ι) (q : e j = e i), (q ▸ d j : Option (W (e i))) = d i := by
    intro j q
    have := inj j i q
    subst this
    rfl
  simp only [push, h, dite_true]
  exact gen _ h.choose_spec

theorem push_new {e : ι → κ} (d : Act (fun i => W (e i))) {k : κ}
    (h : ∀ i, e i ≠ k) : push e d k = none := by
  have : ¬ ∃ i, e i = k := fun ⟨i, q⟩ => h i q
  simp [push, this]

theorem push_lifts {e : ι → κ} (inj : ∀ i j, e i = e j → i = j)
    (d : Act (fun i => W (e i))) : Lifts e d (push e d) :=
  ⟨push_old inj d, fun _ h => push_new d h⟩

theorem lifts_unique {e : ι → κ} {d : Act (fun i => W (e i))}
    {D D' : Act W} (h : Lifts e d D) (h' : Lifts e d D') : D = D' := by
  funext k
  by_cases t : ∃ i, e i = k
  · obtain ⟨i, rfl⟩ := t; rw [h.1, h'.1]
  · have t' : ∀ i, e i ≠ k := fun i q => t ⟨i, q⟩
    rw [h.2 k t', h'.2 k t']

/-- **Projection.** Keep only the variables named by `e` and substitute every
other variable out: the equation of a kept variable is its response when the
kept variables before it are set and everything else runs. -/
noncomputable def Model.project (N : Model U κ W) (e : ι → κ) :
    Model U ι (fun i => W (e i)) where
  rank i := N.rank (e i)
  eqn u i x := N.solve u
    (push e (fun j => if h : N.rank (e j) < N.rank (e i) then some (x j h) else none)) (e i)

/-- **Every model refines its projection**, whichever variables are kept. -/
theorem Model.refines_project (N : Model U κ W) {e : ι → κ}
    (inj : ∀ i j, e i = e j → i = j) : Refines e N (N.project e) := by
  intro u d D hD i
  rw [lifts_unique hD (push_lifts inj d)]
  have key : ∀ r (i : ι), N.rank (e i) = r →
      (N.project e).solve u d i = N.solve u (push e d) (e i) := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro i hr
      have own : push e d (e i) = d i := push_old inj d i
      cases hd : d i with
      | some v => rw [Model.solve_set _ hd, Model.solve_set _ (own.trans hd)]
      | none =>
        rw [Model.solve_free _ hd]
        apply N.hold u (push e d) _ (fun k => k = e i ∨ N.rank k < N.rank (e i))
        · rintro a b (rfl | h) l
          · exact .inr l
          · exact .inr (Nat.lt_trans l h)
        · intro k hk
          by_cases t : ∃ j, e j = k
          · obtain ⟨j, rfl⟩ := t
            rw [push_old inj, push_old inj]
            by_cases l : N.rank (e j) < N.rank (e i)
            · right
              simp only [l, dite_true]
              rw [ih _ (hr ▸ l) j rfl]
            · left
              have : j = i := inj _ _ (hk.resolve_right l)
              subst this
              simp [hd]
          · have t' : ∀ j, e j ≠ k := fun j q => t ⟨j, q⟩
            left
            rw [push_new _ t', push_new _ t']
        · exact .inl rfl
  exact (key _ i rfl).symm

/-- A refinement has the same actual values. -/
theorem Refines.actual {e : ι → κ} {N : Model U κ W} {M : Model U ι (fun i => W (e i))}
    (h : Refines e N M) (u : U) (i : ι) : N.actual u (e i) = M.actual u i :=
  h u (fun _ => none) (fun _ => none) ⟨fun _ => rfl, fun _ _ => rfl⟩ i

/-- The equation of `k` gives the value of `k` when every other variable is set. -/
theorem Model.eqn_eq_solve (M : Model U ι V) (u : U) (k : ι) (s : (j : ι) → V j) :
    M.eqn u k (fun j _ => s j) =
      M.solve u (fun j => if j = k then none else some (s j)) k := by
  refine Eq.trans ?_ (M.solve_free (ite_eq_left rfl)).symm
  congr 1
  funext j hj
  exact (M.solve_set (ite_eq_right (fun q => Nat.lt_irrefl _ (q ▸ hj)))).symm

/-- A refinement of a refinement is a refinement. -/
theorem Refines.trans {ι₁ : Type} {f : ι₁ → κ} {e : ι → ι₁} (inj : ∀ i j, f i = f j → i = j)
    {N : Model U κ W} {N₁ : Model U ι₁ (fun k => W (f k))}
    {M : Model U ι (fun i => W (f (e i)))} (h₁ : Refines f N N₁)
    (h₂ : Refines (W := fun k => W (f k)) e N₁ M) : Refines (fun i => f (e i)) N M := by
  intro u d D ⟨old, new⟩ i
  have one := h₁ u (fun k => D (f k)) D
    ⟨fun _ => rfl, fun k hk => new k (fun i q => hk (e i) q)⟩ (e i)
  have two := h₂ u d (fun k => D (f k))
    ⟨old, fun k hk => new (f k) (fun i q => hk i (inj _ _ q))⟩ i
  exact one.trans two

end

end WhichStep.Structural
