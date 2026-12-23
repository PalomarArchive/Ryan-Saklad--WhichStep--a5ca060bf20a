module

public import WhichStep.Structural.Model

/-! # Merging correct descriptions

Several models describe overlapping parts of one set of variables. This file says when a
single model refines all of them (`merge_iff`, and `merge_two` for two models). Any two of
the models have to agree about the variables they share, and one order has to fit all of
them. Then no variables beyond the given ones are needed (`merge_needs_no_more`). There can
be infinitely many models, variables, values and contexts.

Two models that rank the variables they share in the same way always have an order that
fits both (`merge_of_same_order`). In general there may be none: `no_common_order` gives
two refinements of one model that have no common refinement. It is also not enough that
two models give the same distributions when the context is random
(`distributions_not_enough`).
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-! ## Orders that fit a model -/

section

variable {U ι κ : Type} {V : ι → Type} {W : κ → Type}

/-- The order `r` **fits** the model `M` if the equation of each variable depends only on
variables with smaller `r`. By `Model.eqn_eq_solve` this says: when every other variable is
set, the value of `k` depends only on the settings of the variables with smaller `r`. -/
def Fits (M : Model U ι V) (r : ι → Nat) : Prop :=
  ∀ u k (s t : (j : ι) → V j), (∀ j, r j < r k → s j = t j) →
    M.eqn u k (fun j _ => s j) = M.eqn u k (fun j _ => t j)

/-- The ranks of a model fit it. -/
theorem fits_rank (M : Model U ι V) : Fits M M.rank := by
  intro u k s t h
  congr 1
  funext j hj
  exact h j hj

/-- If an order fits, then so does every order that ranks at least the same pairs. -/
theorem Fits.mono {M : Model U ι V} {r r' : ι → Nat} (h : Fits M r)
    (le : ∀ j k, r j < r k → r' j < r' k) : Fits M r' :=
  fun u k s t same => h u k s t (fun j l => same j (le j k l))

/-- If an order fits, then the value of `k` depends only on what is done to `k` and to the
variables before `k` in this order. -/
theorem Fits.solve {M : Model U ι V} {r : ι → Nat} (h : Fits M r) {u : U} {d d' : Act V}
    {k : ι} (own : d k = d' k) (before : ∀ j, r j < r k → d j = d' j) :
    M.solve u d k = M.solve u d' k := by
  have key : ∀ n k, r k = n → d k = d' k → (∀ j, r j < r k → d j = d' j) →
      M.solve u d k = M.solve u d' k := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro k hk own before
      cases hd : d' k with
      | some v => rw [M.solve_set (own.trans hd), M.solve_set hd]
      | none =>
        rw [M.solve_free (own.trans hd), M.solve_free hd]
        exact h u k _ _ (fun j l => ih _ (hk ▸ l) j rfl (before j l)
          (fun i m => before i (Nat.lt_trans m l)))
  exact key _ k rfl own before

/-- The ranks of a refinement fit every model that it refines. -/
theorem Refines.fits {e : ι → κ} (inj : ∀ i j, e i = e j → i = j) {N : Model U κ W}
    {M : Model U ι (fun i => W (e i))} (ref : Refines e N M) :
    Fits M (fun i => N.rank (e i)) := by
  intro u k s t h
  rw [M.eqn_eq_solve, M.eqn_eq_solve, ← ref u _ _ (push_lifts inj _) k,
    ← ref u _ _ (push_lifts inj _) k]
  apply (fits_rank N).solve
  · rw [push_old inj, push_old inj, ite_eq_left rfl, ite_eq_left rfl]
  · intro j l
    by_cases q : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := q
      have ik : i ≠ k := fun q => Nat.lt_irrefl _ (q ▸ l)
      rw [push_old inj, push_old inj, ite_eq_right ik, ite_eq_right ik, h i l]
    · rw [push_new _ (fun i r => q ⟨i, r⟩), push_new _ (fun i r => q ⟨i, r⟩)]

/-! ## Three facts about refinements -/

/-- For a refinement it is enough that the old variables which are not set satisfy the
equations of `M`, as long as no new variable is set. -/
theorem refines_of_equations {e : ι → κ} {N : Model U κ W} {M : Model U ι (fun i => W (e i))}
    (h : ∀ u (D : Act W), (∀ k, (∀ i, e i ≠ k) → D k = none) → ∀ i, D (e i) = none →
      N.solve u D (e i) = M.eqn u i (fun j _ => N.solve u D (e j))) : Refines e N M := by
  intro u d D ⟨old, new⟩ i
  refine congrFun (M.solve_unique u d (fun i => N.solve u D (e i)) (fun j => ?_)) i
  cases hd : d j with
  | some v => exact N.solve_set ((old j).trans hd)
  | none => exact h u D new j ((old j).trans hd)

/-- If `N` refines `N₁` and `M`, and `N₁` contains the variables of `M`, then `N₁`
refines `M`. -/
theorem Refines.cancel {ι₁ : Type} {f : ι₁ → κ} {e : ι → ι₁} (inj : ∀ i j, f i = f j → i = j)
    {N : Model U κ W} {N₁ : Model U ι₁ (fun k => W (f k))}
    {M : Model U ι (fun i => W (f (e i)))} (h₁ : Refines f N N₁)
    (h₂ : Refines (fun i => f (e i)) N M) : Refines (W := fun k => W (f k)) e N₁ M := by
  intro u d D ⟨old, new⟩ i
  have one := h₁ u D (push f D) (push_lifts inj D) (e i)
  have two := h₂ u d (push f D) ⟨fun i => (push_old inj D (e i)).trans (old i), by
    intro k hk
    by_cases t : ∃ j, f j = k
    · obtain ⟨j, rfl⟩ := t
      exact (push_old inj D j).trans (new j (fun i q => hk i (congrArg f q)))
    · exact push_new D (fun j q => t ⟨j, q⟩)⟩ i
  exact one.symm.trans two

end

/-! ## Agreement about shared variables -/

section

variable {U κ : Type} {W : κ → Type}

/-- Two models **agree** about what they share if every intervention that sets only shared
variables gives the shared variables the same values in both models, in every context. The
model `M₁` is about the variables in `S₁`, and `M₂` is about those in `S₂`. -/
def Agree {S₁ S₂ : κ → Prop} (M₁ : Model U {k // S₁ k} (fun k => W k.val))
    (M₂ : Model U {k // S₂ k} (fun k => W k.val)) : Prop :=
  ∀ u (D : Act W), (∀ k, D k ≠ none → S₁ k ∧ S₂ k) → ∀ k (h₁ : S₁ k) (h₂ : S₂ k),
    M₁.solve u (fun i => D i.val) ⟨k, h₁⟩ = M₂.solve u (fun i => D i.val) ⟨k, h₂⟩

/-- Two models with a common refinement agree about what they share. -/
theorem Refines.agree {S₁ S₂ : κ → Prop} {N : Model U κ W}
    {M₁ : Model U {k // S₁ k} (fun k => W k.val)} {M₂ : Model U {k // S₂ k} (fun k => W k.val)}
    (h₁ : Refines Subtype.val N M₁) (h₂ : Refines Subtype.val N M₂) : Agree M₁ M₂ := by
  intro u D sup k k₁ k₂
  have one := h₁ u (fun i => D i.val) D ⟨fun _ => rfl, fun k hk =>
    Classical.byContradiction fun n => hk ⟨k, (sup k n).1⟩ rfl⟩ ⟨k, k₁⟩
  have two := h₂ u (fun i => D i.val) D ⟨fun _ => rfl, fun k hk =>
    Classical.byContradiction fun n => hk ⟨k, (sup k n).2⟩ rfl⟩ ⟨k, k₂⟩
  exact one.symm.trans two

/-- The same condition for models whose variables are placed among the variables `κ` by two
maps. Shared variables are those that both maps reach. -/
def AgreeAlong {ι₁ ι₂ : Type} (e₁ : ι₁ → κ) (e₂ : ι₂ → κ)
    (M₁ : Model U ι₁ (fun i => W (e₁ i))) (M₂ : Model U ι₂ (fun i => W (e₂ i))) : Prop :=
  ∀ u (D : Act W), (∀ k, D k ≠ none → (∃ i, e₁ i = k) ∧ ∃ j, e₂ j = k) →
    ∀ i j, e₁ i = e₂ j →
      HEq (M₁.solve u (fun i => D (e₁ i)) i) (M₂.solve u (fun j => D (e₂ j)) j)

/-- For models about subsets of the variables both conditions are the same. -/
theorem Agree.along {S₁ S₂ : κ → Prop} {M₁ : Model U {k // S₁ k} (fun k => W k.val)}
    {M₂ : Model U {k // S₂ k} (fun k => W k.val)} (h : Agree M₁ M₂) :
    AgreeAlong Subtype.val Subtype.val M₁ M₂ := by
  rintro u D sup ⟨k, k₁⟩ ⟨_, k₂⟩ rfl
  refine heq_of_eq (h u D (fun k hk => ?_) k k₁ k₂)
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := sup k hk
  exact ⟨hi ▸ i.property, hj ▸ j.property⟩

/-- Agreement is symmetric. -/
theorem AgreeAlong.symm {ι₁ ι₂ : Type} {e₁ : ι₁ → κ} {e₂ : ι₂ → κ}
    {M₁ : Model U ι₁ (fun i => W (e₁ i))} {M₂ : Model U ι₂ (fun i => W (e₂ i))}
    (h : AgreeAlong e₁ e₂ M₁ M₂) : AgreeAlong e₂ e₁ M₂ M₁ :=
  fun u D sup j i q => (h u D (fun k hk => (sup k hk).symm) i j q.symm).symm

/-- A model agrees with itself. -/
theorem AgreeAlong.refl {ι₁ : Type} {e₁ : ι₁ → κ} (inj : ∀ i j, e₁ i = e₁ j → i = j)
    (M₁ : Model U ι₁ (fun i => W (e₁ i))) : AgreeAlong e₁ e₁ M₁ M₁ := by
  intro u D _ i j q
  obtain rfl := inj i j q
  exact HEq.rfl

end

/-! ## The merged model -/

section

variable {U κ α : Type} {W : κ → Type} {ι : α → Type} {e : (a : α) → ι a → κ}
  (M : (a : α) → Model U (ι a) (fun i => W (e a i)))

/-- What the models say about the variable `j` when the intervention `D` is carried out. The
answer comes from a model that contains `j` and all variables that `D` sets. If there is
no such model, the answer is `z`. -/
noncomputable def answer (u : U) (D : Act W) (j : κ) (z : W j) : W j :=
  if h : ∃ a, ∃ i : ι a, e a i = j ∧ ∀ k, D k ≠ none → ∃ i', e a i' = k then
    cast (congrArg W h.choose_spec.choose_spec.1)
      ((M h.choose).solve u (fun i => D (e h.choose i)) h.choose_spec.choose)
  else z

/-- If the models agree, it does not matter which one is asked. -/
theorem answer_eq (agree : ∀ a b, AgreeAlong (e a) (e b) (M a) (M b)) {u : U} {D : Act W}
    {a : α} (i : ι a) (sup : ∀ k, D k ≠ none → ∃ i', e a i' = k) (z : W (e a i)) :
    answer M u D (e a i) z = (M a).solve u (fun i => D (e a i)) i := by
  have h : ∃ b, ∃ j : ι b, e b j = e a i ∧ ∀ k, D k ≠ none → ∃ i', e b i' = k :=
    ⟨a, i, rfl, sup⟩
  refine (dite_eq_left h).trans (eq_of_heq ((cast_heq _ _).trans ?_))
  exact agree _ a u D (fun k hk => ⟨h.choose_spec.choose_spec.2 k hk, sup k hk⟩) _ i
    h.choose_spec.choose_spec.1

/-- The value that the merged equation of `j` gives in the state `s`. A variable before `j`
whose value is not the one that its own merged equation gives must have been set. The
models are asked what happens to `j` when exactly these variables are set. If no model can
answer, the value is `z j`. -/
noncomputable def mergedValue (r : κ → Nat) (u : U) (z s : (k : κ) → W k) (j : κ) : W j :=
  answer M u (fun k => if _ : r k < r j then
    (if s k = mergedValue r u z s k then none else some (s k)) else none) j (z j)
termination_by r j

variable {r : κ → Nat} {u : U} {z s t : (k : κ) → W k} {j : κ}

/-- The merged equation with its two cases put together. -/
theorem mergedValue_eq : mergedValue M r u z s j = answer M u (fun k =>
    if r k < r j ∧ s k ≠ mergedValue M r u z s k then some (s k) else none) j (z j) := by
  rw [mergedValue]
  congr 1
  funext k
  by_cases l : r k < r j
  · by_cases q : s k = mergedValue M r u z s k
    · exact (dite_eq_left l).trans ((ite_eq_left q).trans (ite_eq_right (fun h => h.2 q)).symm)
    · exact (dite_eq_left l).trans ((ite_eq_right q).trans (ite_eq_left ⟨l, q⟩).symm)
  · exact (dite_eq_right l).trans (ite_eq_right (fun h => l h.1)).symm

/-- The merged equation of `j` depends only on variables before `j`. -/
theorem mergedValue_congr (same : ∀ k, r k < r j → s k = t k) :
    mergedValue M r u z s j = mergedValue M r u z t j := by
  have key : ∀ n j, r j = n → (∀ k, r k < r j → s k = t k) →
      mergedValue M r u z s j = mergedValue M r u z t j := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro j hj same
      rw [mergedValue_eq, mergedValue_eq]
      congr 1
      funext k
      by_cases l : r k < r j
      · rw [ih _ (hj ▸ l) k rfl (fun i m => same i (Nat.lt_trans m l)), same k l]
      · exact (ite_eq_right (fun h => l h.1)).trans (ite_eq_right (fun h => l h.1)).symm
  exact key _ j rfl same

/-- The **merged model** for the order `r`. Where no model gives an answer, the values are
those of `z`. -/
noncomputable def merged (r : κ → Nat) (z : U → (k : κ) → W k) : Model U κ W where
  rank := r
  eqn u j x := mergedValue M r u (z u) (fun k => if h : r k < r j then x k h else z u k) j

/-- A variable that is not set has the value that its merged equation gives. -/
theorem merged_free {z : U → (k : κ) → W k} {D : Act W} (h : D j = none) :
    (merged M r z).solve u D j =
      mergedValue M r u (z u) ((merged M r z).solve u D) j :=
  (Model.solve_free _ h).trans (mergedValue_congr M (fun _ l => dite_eq_left l))

/-- **The merged model refines every given model**, if any two of the models agree and the
order fits all of them. The proof looks at the variables whose values differ from what their
merged equations give. All of them have been set, so they are variables of the given model.
The other variables that have been set have the values they would take anyway. -/
theorem merged_refines (agree : ∀ a b, AgreeAlong (e a) (e b) (M a) (M b))
    (fits : ∀ a, Fits (M a) (fun i => r (e a i))) (z : U → (k : κ) → W k) (a : α) :
    Refines (e a) (merged M r z) (M a) := by
  intro u d D ⟨old, new⟩
  let s : (k : κ) → W k := (merged M r z).solve u D
  let odd : κ → Prop := fun k => s k ≠ mergedValue M r u (z u) s k
  have was_set : ∀ k, odd k → D k ≠ none := fun k hk h => hk (merged_free M h)
  have inside : ∀ k, odd k → ∃ i, e a i = k := fun k hk =>
    Classical.byContradiction fun n => was_set k hk (new k (fun i q => n ⟨i, q⟩))
  let E : Act (fun i => W (e a i)) := fun i => if odd (e a i) then some (s (e a i)) else none
  have val : ∀ i, s (e a i) = (M a).solve u E i := by
    intro i
    by_cases b : odd (e a i)
    · exact ((M a).solve_set (ite_eq_left b)).symm
    · refine (Classical.not_not.mp b).trans ((mergedValue_eq M).trans
        ((answer_eq M agree i ?_ _).trans ?_))
      · intro k hk
        by_cases h : r k < r (e a i) ∧ odd k
        · exact inside k h.2
        · exact absurd (ite_eq_right h) hk
      · apply (fits a).solve
        · exact (ite_eq_right (fun h => Nat.lt_irrefl _ h.1)).trans (ite_eq_right b).symm
        · intro j l
          by_cases h : odd (e a j)
          · exact (ite_eq_left ⟨l, h⟩).trans (ite_eq_left h).symm
          · exact (ite_eq_right (fun t => h t.2)).trans (ite_eq_right h).symm
  intro i
  refine (val i).trans
    ((M a).hold u E d (fun _ => True) (fun _ _ _ _ => trivial) (fun i _ => ?_) i trivial).symm
  rw [← old i]
  cases hD : D (e a i) with
  | none => exact .inl (ite_eq_right (fun b => was_set _ b hD)).symm
  | some v => exact .inr (congrArg some (((merged M r z).solve_set hD).symm.trans (val i)))

/-- **Merging, for models that are placed among the variables `κ` by maps.** If any two of
the models agree and the order `r` fits all of them, then one model with the ranks `r`
refines them all. -/
theorem merge_along (agree : ∀ a b, AgreeAlong (e a) (e b) (M a) (M b))
    (fits : ∀ a, Fits (M a) (fun i => r (e a i))) (values : U → ∀ k, Nonempty (W k)) :
    ∃ N : Model U κ W, N.rank = r ∧ ∀ a, Refines (e a) N (M a) :=
  ⟨merged M r (fun u k => Classical.choice (values u k)), rfl, merged_refines M agree fits _⟩

end

/-- The same for two models. -/
theorem merge_two_along {U κ ι₁ ι₂ : Type} {W : κ → Type} {e₁ : ι₁ → κ} {e₂ : ι₂ → κ}
    (inj₁ : ∀ i j, e₁ i = e₁ j → i = j) (inj₂ : ∀ i j, e₂ i = e₂ j → i = j)
    {M₁ : Model U ι₁ (fun i => W (e₁ i))} {M₂ : Model U ι₂ (fun i => W (e₂ i))} {r : κ → Nat}
    (agree : AgreeAlong e₁ e₂ M₁ M₂) (fits₁ : Fits M₁ (fun i => r (e₁ i)))
    (fits₂ : Fits M₂ (fun i => r (e₂ i))) (values : U → ∀ k, Nonempty (W k)) :
    ∃ N : Model U κ W, N.rank = r ∧ Refines e₁ N M₁ ∧ Refines e₂ N M₂ := by
  let ι : Bool → Type := fun | true => ι₁ | false => ι₂
  let e : (a : Bool) → ι a → κ := fun | true => e₁ | false => e₂
  let M : (a : Bool) → Model U (ι a) (fun i => W (e a i)) := fun | true => M₁ | false => M₂
  have all : ∀ a b, AgreeAlong (e a) (e b) (M a) (M b) := by
    rintro (_ | _) (_ | _)
    · exact AgreeAlong.refl inj₂ M₂
    · exact agree.symm
    · exact agree
    · exact AgreeAlong.refl inj₁ M₁
  obtain ⟨N, rank, ref⟩ := merge_along M all (fun | true => fits₁ | false => fits₂) values
  exact ⟨N, rank, ref true, ref false⟩

/-! ## When a common refinement exists -/

section

variable {U κ α : Type} {W : κ → Type}

/-- **Merging correct descriptions.** The model `M a` is about the variables in `S a`. Some
model of all variables refines every `M a` if and only if two conditions hold. Any two of the
models agree about what they share, and one order fits all of them.

The equations of the merged model need values to return. So in each context every variable
needs at least one value. This holds if every variable is in some `S a`. -/
theorem merge_iff {S : α → κ → Prop} (M : (a : α) → Model U {k // S a k} (fun k => W k.val))
    (values : U → ∀ k, Nonempty (W k)) :
    (∃ N : Model U κ W, ∀ a, Refines Subtype.val N (M a)) ↔
      (∀ a b, Agree (M a) (M b)) ∧ ∃ r : κ → Nat, ∀ a, Fits (M a) (fun k => r k.val) := by
  constructor
  · rintro ⟨N, ref⟩
    exact ⟨fun a b => (ref a).agree (ref b), N.rank,
      fun a => (ref a).fits (fun _ _ => Subtype.ext)⟩
  · rintro ⟨agree, r, fits⟩
    obtain ⟨N, _, ref⟩ := merge_along M (fun a b => (agree a b).along) fits values
    exact ⟨N, ref⟩

/-- **Merging two descriptions.** Two models have a common refinement without further
variables if and only if they agree about what they share and one order fits both. -/
theorem merge_two {S₁ S₂ : κ → Prop} (M₁ : Model U {k // S₁ k} (fun k => W k.val))
    (M₂ : Model U {k // S₂ k} (fun k => W k.val)) (values : U → ∀ k, Nonempty (W k)) :
    (∃ N : Model U κ W, Refines Subtype.val N M₁ ∧ Refines Subtype.val N M₂) ↔
      Agree M₁ M₂ ∧ ∃ r : κ → Nat, Fits M₁ (fun k => r k.val) ∧ Fits M₂ (fun k => r k.val) := by
  constructor
  · rintro ⟨N, h₁, h₂⟩
    exact ⟨h₁.agree h₂, N.rank, h₁.fits (fun _ _ => Subtype.ext), h₂.fits (fun _ _ => Subtype.ext)⟩
  · rintro ⟨agree, r, f₁, f₂⟩
    obtain ⟨N, _, h₁, h₂⟩ := merge_two_along (fun _ _ => Subtype.ext) (fun _ _ => Subtype.ext)
      agree.along f₁ f₂ values
    exact ⟨N, h₁, h₂⟩

/-- **No further variables are needed.** The variables `κ` are part of a larger set `κ'`.
If some model of `κ'` refines every `M a`, then so does some model of `κ` alone. -/
theorem merge_needs_no_more {κ' : Type} {W' : κ' → Type} {e : κ → κ'}
    (inj : ∀ i j, e i = e j → i = j) {S : α → κ → Prop}
    (M : (a : α) → Model U {k // S a k} (fun k => W' (e k.val)))
    (h : ∃ N : Model U κ' W', ∀ a, Refines (fun k : {k // S a k} => e k.val) N (M a)) :
    ∃ N : Model U κ (fun k => W' (e k)), ∀ a, Refines Subtype.val N (M a) := by
  obtain ⟨N, ref⟩ := h
  exact ⟨N.project e, fun a => (N.refines_project inj).cancel inj (ref a)⟩

end

/-! ## When one order fits both models -/

/-- Let `R` be a set of pairs of numbers in which a larger or equal first entry comes with a
larger or equal second entry. Then some strictly increasing function has the value `m + n`
at `m`, for every pair `(m, n)` in `R`. -/
theorem stretch (R : Nat → Nat → Prop)
    (mono : ∀ m n m' n', R m n → R m' n' → m ≤ m' → n ≤ n') :
    ∃ f : Nat → Nat, (∀ a b, a < b → f a < f b) ∧ ∀ m n, R m n → f m = m + n := by
  -- the largest second entry among the pairs whose first entry is less than `k`
  have top : ∀ k, ∃ t, (∀ m n, R m n → m < k → n ≤ t) ∧
      (t = 0 ∨ ∃ m n, R m n ∧ m < k ∧ t = n) := by
    intro k
    induction k with
    | zero => exact ⟨0, fun m n _ l => absurd l (Nat.not_lt_zero m), .inl rfl⟩
    | succ k ih =>
      obtain ⟨t, above, reached⟩ := ih
      by_cases h : ∃ n, R k n
      · obtain ⟨n₀, h₀⟩ := h
        exact ⟨n₀, fun m n hm l => mono m n k n₀ hm h₀ (Nat.le_of_lt_succ l),
          .inr ⟨k, n₀, h₀, Nat.lt_succ_self k, rfl⟩⟩
      · refine ⟨t, fun m n hm l => above m n hm ?_, reached.imp id
          (fun ⟨m, n, hm, l, q⟩ => ⟨m, n, hm, Nat.lt_succ_of_lt l, q⟩)⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with l | l
        · exact l
        · exact absurd ⟨n, l ▸ hm⟩ h
  refine ⟨fun k => k + (top (k + 1)).choose, ?_, ?_⟩
  · intro a b l
    have hb := (top (b + 1)).choose_spec.1
    have : (top (a + 1)).choose ≤ (top (b + 1)).choose := by
      rcases (top (a + 1)).choose_spec.2 with h | ⟨m, n, hm, lm, q⟩
      · rw [h]; exact Nat.zero_le _
      · rw [q]; exact hb m n hm (by omega)
    show a + _ < b + _
    omega
  · intro m n h
    have h₁ := (top (m + 1)).choose_spec.1 m n h (Nat.lt_succ_self m)
    have h₂ : (top (m + 1)).choose ≤ n := by
      rcases (top (m + 1)).choose_spec.2 with q | ⟨m', n', h', l, q⟩
      · rw [q]; exact Nat.zero_le _
      · rw [q]; exact mono m' n' m n h' h (Nat.le_of_lt_succ l)
    show m + _ = m + n
    omega

/-- **A common order.** Two sets of variables are placed among the variables `κ`, each with
its own ranks. If both rank the shared variables in the same way, then one order respects
both. -/
theorem common_order {ι₁ ι₂ κ : Type} {e₁ : ι₁ → κ} {e₂ : ι₂ → κ}
    (inj₁ : ∀ i j, e₁ i = e₁ j → i = j) (inj₂ : ∀ i j, e₂ i = e₂ j → i = j)
    (r₁ : ι₁ → Nat) (r₂ : ι₂ → Nat)
    (same : ∀ i j i' j', e₁ i = e₂ j → e₁ i' = e₂ j' → (r₁ i < r₁ i' ↔ r₂ j < r₂ j')) :
    ∃ r : κ → Nat, (∀ i i', r₁ i < r₁ i' → r (e₁ i) < r (e₁ i')) ∧
      ∀ j j', r₂ j < r₂ j' → r (e₂ j) < r (e₂ j') := by
  -- a shared variable gets the sum of its two ranks
  obtain ⟨f, fm, fv⟩ := stretch (fun m n => ∃ i j, e₁ i = e₂ j ∧ r₁ i = m ∧ r₂ j = n) (by
    rintro _ _ _ _ ⟨i, j, q, rfl, rfl⟩ ⟨i', j', q', rfl, rfl⟩ l
    exact Nat.le_of_not_lt fun h => Nat.not_lt_of_le l ((same _ _ _ _ q' q).mpr h))
  obtain ⟨g, gm, gv⟩ := stretch (fun n m => ∃ i j, e₁ i = e₂ j ∧ r₁ i = m ∧ r₂ j = n) (by
    rintro _ _ _ _ ⟨i, j, q, rfl, rfl⟩ ⟨i', j', q', rfl, rfl⟩ l
    exact Nat.le_of_not_lt fun h => Nat.not_lt_of_le l ((same _ _ _ _ q' q).mp h))
  let r : κ → Nat := fun k =>
    if h : ∃ i, e₁ i = k then f (r₁ h.choose)
    else if h : ∃ j, e₂ j = k then g (r₂ h.choose) else 0
  have v₁ : ∀ i, r (e₁ i) = f (r₁ i) := by
    intro i
    have h : ∃ i', e₁ i' = e₁ i := ⟨i, rfl⟩
    exact (dite_eq_left h).trans (by rw [inj₁ _ _ h.choose_spec])
  have v₂ : ∀ j, r (e₂ j) = g (r₂ j) := by
    intro j
    by_cases h : ∃ i, e₁ i = e₂ j
    · obtain ⟨i, q⟩ := h
      rw [← q, v₁, fv (r₁ i) (r₂ j) ⟨i, j, q, rfl, rfl⟩, gv (r₂ j) (r₁ i) ⟨i, j, q, rfl, rfl⟩,
        Nat.add_comm]
    · have h' : ∃ j', e₂ j' = e₂ j := ⟨j, rfl⟩
      exact (dite_eq_right h).trans ((dite_eq_left h').trans (by rw [inj₂ _ _ h'.choose_spec]))
  exact ⟨r, fun i i' l => by rw [v₁, v₁]; exact fm _ _ l,
    fun j j' l => by rw [v₂, v₂]; exact gm _ _ l⟩

/-- **Same order, common refinement.** Two models that agree about what they share, and that
rank the shared variables in the same way, have a common refinement. -/
theorem merge_of_same_order {U κ : Type} {W : κ → Type} {S₁ S₂ : κ → Prop}
    (M₁ : Model U {k // S₁ k} (fun k => W k.val)) (M₂ : Model U {k // S₂ k} (fun k => W k.val))
    (values : U → ∀ k, Nonempty (W k)) (agree : Agree M₁ M₂)
    (same : ∀ k l (k₁ : S₁ k) (k₂ : S₂ k) (l₁ : S₁ l) (l₂ : S₂ l),
      M₁.rank ⟨k, k₁⟩ < M₁.rank ⟨l, l₁⟩ ↔ M₂.rank ⟨k, k₂⟩ < M₂.rank ⟨l, l₂⟩) :
    ∃ N : Model U κ W, Refines Subtype.val N M₁ ∧ Refines Subtype.val N M₂ := by
  obtain ⟨r, h₁, h₂⟩ := common_order (e₁ := fun k : {k // S₁ k} => k.val)
    (e₂ := fun k : {k // S₂ k} => k.val) (fun _ _ => Subtype.ext) (fun _ _ => Subtype.ext)
    M₁.rank M₂.rank (by
      rintro ⟨k, k₁⟩ ⟨_, k₂⟩ ⟨l, l₁⟩ ⟨_, l₂⟩ rfl rfl
      exact same k l k₁ k₂ l₁ l₂)
  exact (merge_two M₁ M₂ values).mpr ⟨agree, r, (fits_rank M₁).mono h₁, (fits_rank M₂).mono h₂⟩

/-! ## Both conditions are needed -/

section

variable {U : Type}

/-- Two variables. -/
inductive Pair | x | y
  deriving DecidableEq

/-- Two variables and a copy of one of them. -/
inductive PairCopy | x | y | h
  deriving DecidableEq

/-- Both variables are off, whatever else is done. -/
def bothOff : Model U Pair (fun _ => Bool) where
  rank _ := 0
  eqn _ _ _ := false

/-- `x` is off, `h` copies `x`, and `y` is on if `x` is on and `h` is off. -/
def viaCopy : Model U PairCopy (fun _ => Bool) where
  rank | .x => 0 | .h => 1 | .y => 2
  eqn _ i a := match i with
    | .x => false
    | .h => a .x (by decide)
    | .y => a .x (by decide) && !a .h (by decide)

/-- The two old variables keep their places. -/
def Pair.straight : Pair → PairCopy
  | .x => .x | .y => .y

/-- The two old variables change places. -/
def Pair.crossed : Pair → PairCopy
  | .x => .y | .y => .x

/-- The model `viaCopy` refines `bothOff` in both ways. -/
theorem viaCopy_refines {e : Pair → PairCopy} (he : e = Pair.straight ∨ e = Pair.crossed) :
    Refines e (viaCopy (U := U)) bothOff := by
  refine refines_of_equations (fun u D new i free => ?_)
  have hh : D .h = none :=
    new .h (by rcases he with rfl | rfl <;> intro i <;> cases i <;> exact nofun)
  have x : D .x = none → (viaCopy (U := U)).solve u D .x = false := fun h => Model.solve_free _ h
  have y : D .y = none → (viaCopy (U := U)).solve u D .y = false := fun h => by
    rw [Model.solve_free _ h]
    show ((viaCopy (U := U)).solve u D .x && !(viaCopy (U := U)).solve u D .h) = false
    rw [Model.solve_free _ hh]
    exact Bool.and_not_self _
  rcases he with rfl | rfl <;> cases i
  · exact x free
  · exact y free
  · exact y free
  · exact x free

/-- In every order that fits `viaCopy`, the variable `x` comes before `y`. -/
theorem viaCopy_order (u : U) {r : PairCopy → Nat} (h : Fits (viaCopy (U := U)) r) :
    r .x < r .y := by
  refine Classical.byContradiction fun n => ?_
  have := h u .y (fun k => decide (k = .x)) (fun _ => false) (by
    intro j l
    cases j with
    | x => exact absurd l n
    | y => rfl
    | h => rfl)
  exact absurd this (by show (true && !false) ≠ (false && !false); decide)

/-- An order fits a model if and only if it fits the same model with the types of its values
written in another way. -/
theorem fits_cast {ι : Type} {V V' : ι → Type} (h : V = V') {M : Model U ι V'} {r : ι → Nat} :
    Fits (h ▸ M) r ↔ Fits M r := by
  subst h
  exact Iff.rfl

/-- **A common order can be missing.** The model `viaCopy` refines `bothOff` in two ways, with
the old variables in their places or exchanged. The two refinements agree about the old
variables. But no model `N` refines both of them, not even with further variables: one needs
`x` before `y`, and the other `y` before `x`. The maps `f` and `g` place the two refinements
in `N`, so that they share their old variables. -/
theorem no_common_order (u : U) :
    Refines Pair.straight (viaCopy (U := U)) bothOff ∧
    Refines Pair.crossed (viaCopy (U := U)) bothOff ∧
    ∀ (κ : Type) (W : κ → Type) (f g : PairCopy → κ) (_ : ∀ i j, f i = f j → i = j)
      (_ : ∀ i j, g i = g j → i = j) (_ : ∀ i : Pair, f i.straight = g i.crossed)
      (hf : (fun i => W (f i)) = fun _ => Bool) (hg : (fun i => W (g i)) = fun _ => Bool)
      (N : Model U κ W), ¬ (Refines f N (hf ▸ viaCopy) ∧ Refines g N (hg ▸ viaCopy)) := by
  refine ⟨viaCopy_refines (.inl rfl), viaCopy_refines (.inr rfl), ?_⟩
  rintro κ W f g injf injg shared hf hg N ⟨rf, rg⟩
  have one := viaCopy_order u ((fits_cast hf).mp (rf.fits injf))
  have two := viaCopy_order u ((fits_cast hg).mp (rg.fits injg))
  rw [show f .x = g .y from shared .x, show f .y = g .x from shared .y] at one
  exact Nat.lt_asymm one two

/-- The model `M` when the context is read through the map `c`. -/
def Model.through {U' ι : Type} {V : ι → Type} (M : Model U ι V) (c : U' → U) :
    Model U' ι V where
  rank := M.rank
  eqn u := M.eqn (c u)

/-- Two models of the same variables with a common refinement respond in the same way to
every intervention. -/
theorem same_responses {ι κ : Type} {V : ι → Type} {W : κ → Type} {e : ι → κ}
    (inj : ∀ i j, e i = e j → i = j) (hV : (fun i => W (e i)) = V) {N : Model U κ W}
    {M₁ M₂ : Model U ι V} (h₁ : Refines e N (hV ▸ M₁)) (h₂ : Refines e N (hV ▸ M₂)) (u : U)
    (d : Act V) : M₁.solve u d = M₂.solve u d := by
  subst hV
  funext i
  exact (h₁ u d _ (push_lifts inj d) i).symm.trans (h₂ u d _ (push_lifts inj d) i)

/-- The context is a coin. The variable `x` is off, and `y` is the coin, turned over if `x`
is on. -/
def turned : Model Bool Pair (fun _ => Bool) where
  rank | .x => 0 | .y => 1
  eqn u i a := match i with
    | .x => false
    | .y => Bool.xor (a .x (by decide)) u

/-- The context is a coin. The variable `x` is off, and `y` is the coin. -/
def unturned : Model Bool Pair (fun _ => Bool) where
  rank | .x => 0 | .y => 1
  eqn u i _ := match i with
    | .x => false
    | .y => u

/-- **Equal distributions are not enough.** For every intervention, some one-to-one matching
of the two contexts makes both models give the same values. So if the two contexts are
equally likely, both models give the same distribution under every intervention. But no
model `N` with at least one context refines both of them, however its contexts are assigned
to those of the two models. -/
theorem distributions_not_enough :
    (∀ d : Act (fun _ : Pair => Bool), ∃ c : Bool → Bool, (∀ a b, c a = c b → a = b) ∧
      ∀ u, turned.solve u d = unturned.solve (c u) d) ∧
    ∀ (U' : Type) (_ : U') (c₁ c₂ : U' → Bool) (κ : Type) (W : κ → Type) (e : Pair → κ)
      (_ : ∀ i j, e i = e j → i = j) (hV : (fun i => W (e i)) = fun _ => Bool)
      (N : Model U' κ W),
      ¬ (Refines e N (hV ▸ turned.through c₁) ∧ Refines e N (hV ▸ unturned.through c₂)) := by
  constructor
  · intro d
    refine ⟨fun u => Bool.xor ((d .x).getD false) u, ?_, fun u => ?_⟩
    · cases (d .x).getD false <;> decide
    · funext i
      rw [Model.solve, Model.solve]
      cases i with
      | x => rfl
      | y =>
        show (d .y).getD (Bool.xor (turned.solve u d .x) u) = (d .y).getD _
        rw [Model.solve]
        rfl
  · rintro U' u c₁ c₂ κ W e inj hV N ⟨h₁, h₂⟩
    have key : ∀ b, Bool.xor b (c₁ u) = c₂ u := by
      intro b
      let d : Act (fun _ : Pair => Bool) := fun | .x => some b | .y => none
      have h := congrFun (same_responses inj hV h₁ h₂ u d) .y
      rw [Model.solve_free _ rfl, Model.solve_free _ rfl] at h
      have h : Bool.xor ((turned.through c₁).solve u d .x) (c₁ u) = c₂ u := h
      rwa [Model.solve_set _ (show d .x = some b from rfl)] at h
    exact absurd ((key true).trans (key false).symm) (by cases c₁ u <;> decide)

end

end WhichStep.Structural
