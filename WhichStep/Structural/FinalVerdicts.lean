module

public import WhichStep.Structural.Quantify
public import WhichStep.Structural.TwoLamps

/-! # What a final verdict can say

The verdict of a rule is final in a model if no refinement changes it. This file shows how
little such a verdict can depend on.

* Take two models that respond in the same way to all interventions on the variables they
  share. If one order fits both, then final verdicts on shared variables are the same in both
  (`final_verdicts_agree`).
* So a final verdict on one candidate `x` before the outcome `y` depends only on the actual
  value of `x` and on how `y` responds to `x` alone (`final_verdict_of_response`).
* For a yes/no rule and each such response there are three fates, and exactly one of them
  occurs (`three_fates`). Every model with this response has a refinement in which "yes" is
  final, or every such model has one in which "no" is final, or the verdict is final in no
  such model.

Suppose that `x` and `y` both have at least two values. Then the fate of all three versions of
the Halpern-Pearl definition is "yes" (`versions_settle`), and the question whether `x` is a
direct cause of `y` never gets a final answer (`direct_never_final`). The actual value of `x`
and the condition on the order cannot be left out (`actual_value_matters`, `order_matters`).
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-! ## Models with the types of their values written in another way -/

section

variable {U ι κ β : Type}

/-- An intervention has the same effect if the types of the values are written in another
way. -/
theorem solve_cast {V V' : ι → Type} (h : V = V') (M : Model U ι V') (u : U) {d : Act V}
    {d' : Act V'} (same : ∀ i, HEq (d i) (d' i)) (i : ι) :
    HEq ((h ▸ M).solve u d i) (M.solve u d' i) := by
  subst h
  rw [show d = d' from funext fun i => eq_of_heq (same i)]

/-- Whether `N` refines `M` along `e` depends only on the values of `e`. -/
theorem refines_congr {V : ι → Type} {W : κ → Type} {e e' : ι → κ} (h : e = e')
    (hV : (fun i => W (e i)) = V) (hV' : (fun i => W (e' i)) = V) {N : Model U κ W}
    {M : Model U ι V} (ref : Refines e N (hV ▸ M)) : Refines e' N (hV' ▸ M) := by
  subst h
  exact ref

/-- A refinement of a refinement is a refinement, also if the types of the values are written
in other ways. -/
theorem Refines.trans_cast {ι₁ : Type} {V : ι → Type} {V₁ : ι₁ → Type} {W : κ → Type}
    {f : ι₁ → κ} {e : ι → ι₁} (inj : ∀ i j, f i = f j → i = j) {N : Model U κ W}
    {N₁ : Model U ι₁ V₁} {M : Model U ι V} (h₁ : (fun k => W (f k)) = V₁)
    (h₂ : (fun i => V₁ (e i)) = V) (h : (fun i => W (f (e i))) = V)
    (r₁ : Refines f N (h₁ ▸ N₁)) (r₂ : Refines e N₁ (h₂ ▸ M)) :
    Refines (fun i => f (e i)) N (h ▸ M) := by
  subst h₁
  subst h₂
  exact Refines.trans inj r₁ r₂

/-- The image of a group under two maps, one after the other. -/
theorem image_image {ι₁ : Type} (e : ι → ι₁) (f : ι₁ → κ) (C : ι → Prop) :
    (fun k => ∃ j, (∃ i, C i ∧ e i = j) ∧ f j = k) = fun k => ∃ i, C i ∧ f (e i) = k := by
  funext k
  exact propext ⟨fun ⟨_, ⟨i, hi, q⟩, r⟩ => ⟨i, hi, by rw [q]; exact r⟩,
    fun ⟨i, hi, q⟩ => ⟨e i, ⟨i, hi, rfl⟩, q⟩⟩

/-- The image of a group depends only on the values of the map. -/
theorem image_congr {e e' : ι → κ} (h : ∀ i, e i = e' i) (C : ι → Prop) :
    (fun k => ∃ i, C i ∧ e i = k) = fun k => ∃ i, C i ∧ e' i = k := by
  rw [show e = e' from funext h]

/-- **Keeping names.** The map `e` places the variables `ι` among the variables of `N`. Then
`N` can be given new names so that these variables are called as in `ι`. The new model `N'`
has the variables `ι` and some others. Its ranks can be any order `q` that fits `N`. The map
`g` leads from the old names to the new ones. -/
theorem keep_names {V : ι → Type} {W : κ → Type} (N : Model U κ W) {e : ι → κ}
    (inj : ∀ i j, e i = e j → i = j) (hV : (fun i => W (e i)) = V) {q : κ → Nat}
    (fits : Fits N q) :
    ∃ (ν : Type) (V' : ν → Type) (N' : Model U (ι ⊕ ν) (Sum.elim V V')) (g : κ → ι ⊕ ν)
      (hW : (fun k => Sum.elim V V' (g k)) = W), (∀ i j, g i = g j → i = j) ∧
      (∀ k, ∃ i, g i = k) ∧ (∀ i, g (e i) = .inl i) ∧ (∀ k, N'.rank (g k) = q k) ∧
      Refines g N' (hW ▸ N) := by
  let ν := {k // ∀ i, e i ≠ k}
  let V' : ν → Type := fun k => W k.val
  let g : κ → ι ⊕ ν := fun k =>
    if h : ∃ i, e i = k then .inl h.choose else .inr ⟨k, fun i q => h ⟨i, q⟩⟩
  have g_old : ∀ i, g (e i) = .inl i := fun i =>
    have h : ∃ j, e j = e i := ⟨i, rfl⟩
    (dite_eq_left h).trans (congrArg Sum.inl (inj _ _ h.choose_spec))
  have g_new : ∀ k : ν, g k.val = .inr k := fun k =>
    dite_eq_right (fun ⟨i, r⟩ => k.property i r)
  have split : ∀ k, (∃ i, e i = k) ∨ ∃ n : ν, n.val = k := fun k =>
    (Classical.em (∃ i, e i = k)).imp id (fun h => ⟨⟨k, fun i r => h ⟨i, r⟩⟩, rfl⟩)
  have injg : ∀ i j, g i = g j → i = j := by
    intro i j r
    rcases split i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases split j with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [g_old, g_old] at r; rw [Sum.inl.inj r]
    · rw [g_old, g_new] at r; cases r
    · rw [g_old, g_new] at r; cases r
    · rw [g_new, g_new] at r; rw [Sum.inr.inj r]
  have onto : ∀ k, ∃ i, g i = k := by
    rintro (i | n)
    · exact ⟨e i, g_old i⟩
    · exact ⟨n.val, g_new n⟩
  have hW : (fun k => Sum.elim V V' (g k)) = W := by
    funext k
    rcases split k with ⟨i, rfl⟩ | ⟨n, rfl⟩
    · rw [g_old]; exact (congrFun hV i).symm
    · rw [g_new]; rfl
  let r : ι ⊕ ν → Nat := Sum.elim (fun i => q (e i)) (fun n => q n.val)
  have hr : ∀ k, r (g k) = q k := by
    intro k
    rcases split k with ⟨i, rfl⟩ | ⟨n, rfl⟩
    · rw [g_old]; rfl
    · rw [g_new]; rfl
  obtain ⟨N', rank, ref⟩ := merge_along (α := Unit) (e := fun _ => g) (r := r)
    (fun _ => hW ▸ N) (fun _ _ => AgreeAlong.refl injg _)
    (fun _ => (fits_cast hW).mpr (by rw [show (fun k => r (g k)) = q from funext hr]; exact fits))
    (fun u k => by
      obtain ⟨j, rfl⟩ := onto k
      exact ⟨cast (congrFun hW j).symm (N.actual u j)⟩)
  exact ⟨ν, V', N', g, hW, injg, onto, g_old, fun k => by rw [rank]; exact hr k, ref ()⟩

end

/-! ## Which models count -/

/-- A **size limit** `K` says which sets of variables count. A single variable counts. If two
sets count, then so does their disjoint union. If a set counts, then so does every image of
it. A model counts if the set of its variables does. -/
structure SizeLimit (K : Type → Prop) : Prop where
  one : K Unit
  sum : ∀ {α β : Type}, K α → K β → K (α ⊕ β)
  image : ∀ {α β : Type} (f : α → β), (∀ b, ∃ a, f a = b) → K α → K β

/-- It is also possible that only finite sets of variables count. -/
theorem SizeLimit.finite : SizeLimit (fun κ => ∃ l : List κ, ∀ k, k ∈ l) where
  one := ⟨[()], fun _ => List.mem_singleton.mpr rfl⟩
  sum := by
    rintro α β ⟨l, hl⟩ ⟨l', hl'⟩
    refine ⟨l.map .inl ++ l'.map .inr, ?_⟩
    rintro (a | b)
    · exact List.mem_append_left _ (List.mem_map_of_mem (hl a))
    · exact List.mem_append_right _ (List.mem_map_of_mem (hl' b))
  image := by
    rintro α β f onto ⟨l, hl⟩
    refine ⟨l.map f, fun b => ?_⟩
    obtain ⟨a, rfl⟩ := onto b
    exact List.mem_map_of_mem (hl a)

section

variable {K : Type → Prop} (hK : SizeLimit K)
include hK

/-- If two sets count and together cover a third one, then the third one counts as well. -/
theorem SizeLimit.cover {α β κ : Type} {f : α → κ} {g : β → κ}
    (all : ∀ k, (∃ i, f i = k) ∨ ∃ j, g j = k) (hα : K α) (hβ : K β) : K κ :=
  hK.image (Sum.elim f g) (fun k => (all k).elim (fun ⟨i, q⟩ => ⟨.inl i, q⟩)
    (fun ⟨j, q⟩ => ⟨.inr j, q⟩)) (hK.sum hα hβ)

/-- Two variables count. -/
theorem SizeLimit.pair : K Pair :=
  hK.cover (f := fun _ : Unit => .x) (g := fun _ : Unit => .y)
    (fun | .x => .inl ⟨(), rfl⟩ | .y => .inr ⟨(), rfl⟩) hK.one hK.one

end

/-! ## Final verdicts -/

section

variable {U ι κ β : Type} {V : ι → Type} {W : κ → Type}

/-- The verdict of the rule `Δ` on the group `C` and the outcome `y` is **final** in `M` if
it is the same in every refinement of `M` that counts. The map `e` places the variables of
`M` in the refinement. -/
def Final (K : Type → Prop) (Δ : Rule U β) (M : Model U ι V) (u : U) (C : ι → Prop) (y : ι) :
    Prop :=
  ∀ (κ : Type) (_ : K κ) (W : κ → Type) (e : ι → κ) (_ : ∀ i j, e i = e j → i = j)
    (hV : (fun i => W (e i)) = V) (N : Model U κ W), Refines e N (hV ▸ M) →
    Δ κ W N u (fun k => ∃ i, C i ∧ e i = k) (e y) = Δ ι V M u C y

variable {K : Type → Prop} {Δ : Rule U β} {M : Model U ι V} {u : U} {C : ι → Prop} {y : ι}

/-- **Final verdicts persist.** If a verdict is final in `M`, then it is final in every
refinement of `M` that counts, and it is the same there. -/
theorem Final.persists (h : Final K Δ M u C y) (size : K κ) {e : ι → κ}
    (inj : ∀ i j, e i = e j → i = j) (hV : (fun i => W (e i)) = V) {N : Model U κ W}
    (ref : Refines e N (hV ▸ M)) :
    Final K Δ N u (fun k => ∃ i, C i ∧ e i = k) (e y) ∧
      Δ κ W N u (fun k => ∃ i, C i ∧ e i = k) (e y) = Δ ι V M u C y := by
  have same := h κ size W e inj hV N ref
  refine ⟨fun κ' size' W' f injf hW L refL => ?_, same⟩
  subst hW
  subst hV
  rw [image_image, same]
  exact h κ' size' W' (fun i => f (e i)) (fun i j q => inj _ _ (injf _ _ q)) rfl L
    (Refines.trans injf refL ref)

end

/-! ## Models that respond in the same way -/

section

variable {U ι β : Type} {V : ι → Type} {K : Type → Prop}

/-- The variables of `B` among the declared variables, the other variables of `A` and the
other variables of `B`. -/
def besides {ν ν' : Type} : ι ⊕ ν' → (ι ⊕ ν) ⊕ ν'
  | .inl i => .inl (.inl i)
  | .inr n => .inr n

/-- The map `besides` is one to one. -/
theorem besides_inj {ν ν' : Type} :
    ∀ i j : ι ⊕ ν', besides (ν := ν) i = besides j → i = j := by
  rintro (i | i) (j | j) h <;> cases h <;> rfl

/-- **A common refinement.** Let `A` and `B` respond in the same way to all interventions on
the declared variables, and let one order fit both after the other variables are named apart.
Then some model refines both. The declared variables have the same place in it, and it has no
variables besides those of `A` and `B`. -/
theorem common_refinement (A B : Declared U ι V) (table : A.table = B.table) {r : ι → Nat}
    {s : A.ν → Nat} {t : B.ν → Nat} (hA : Fits A.model (Sum.elim r s))
    (hB : Fits B.model (Sum.elim r t)) :
    ∃ (κ : Type) (W : κ → Type) (N : Model U κ W) (f : ι ⊕ A.ν → κ) (g : ι ⊕ B.ν → κ)
      (hf : (fun k => W (f k)) = Sum.elim V A.V') (hg : (fun k => W (g k)) = Sum.elim V B.V'),
      (∀ i j, f i = f j → i = j) ∧ (∀ i j, g i = g j → i = j) ∧
      (∀ i, f (.inl i) = g (.inl i)) ∧ (∀ k, (∃ i, f i = k) ∨ ∃ j, g j = k) ∧
      Refines f N (hf ▸ A.model) ∧ Refines g N (hg ▸ B.model) := by
  let W : (ι ⊕ A.ν) ⊕ B.ν → Type := Sum.elim (Sum.elim V A.V') B.V'
  have hg : (fun k => W (besides k)) = Sum.elim V B.V' := by
    funext k
    cases k <;> rfl
  have agree : AgreeAlong (W := W) Sum.inl besides A.model (hg ▸ B.model) := by
    intro u D shared i j q
    -- only declared variables are set
    let d : Act V := fun i => D (.inl (.inl i))
    have off₁ : ∀ n, D (.inl (.inr n)) = none := fun n => Classical.byContradiction fun h => by
      obtain ⟨_, k, hk⟩ := shared _ h
      cases k <;> cases hk
    have off₂ : ∀ n, D (.inr n) = none := fun n => Classical.byContradiction fun h => by
      obtain ⟨⟨k, hk⟩, _⟩ := shared _ h
      cases hk
    have one : (fun k => D (.inl k)) = push (W := Sum.elim V A.V') Sum.inl d := by
      funext k
      cases k with
      | inl i => exact (push_old (W := Sum.elim V A.V') inl_inj d i).symm
      | inr n =>
        exact (off₁ n).trans
          (push_new (W := Sum.elim V A.V') (e := Sum.inl) (k := .inr n) d (fun _ => nofun)).symm
    have two : ∀ k, HEq (D (besides k)) (push (W := Sum.elim V B.V') Sum.inl d k) := by
      intro k
      cases k with
      | inl i => exact heq_of_eq (push_old (W := Sum.elim V B.V') inl_inj d i).symm
      | inr n =>
        exact heq_of_eq ((off₂ n).trans
          (push_new (W := Sum.elim V B.V') (e := Sum.inl) (k := .inr n) d (fun _ => nofun)).symm)
    cases i with
    | inr n => cases j <;> cases q
    | inl i =>
      cases j with
      | inr n => cases q
      | inl j =>
        cases q
        rw [one]
        refine HEq.trans (heq_of_eq ?_) (solve_cast hg B.model u two (.inl i)).symm
        exact congrFun (congrFun (congrFun table u) d) i
  obtain ⟨N, _, refA, refB⟩ := merge_two_along (W := W) (r := Sum.elim (Sum.elim r s) t)
    inl_inj besides_inj agree hA
    ((fits_cast hg).mpr (by
      rw [show (fun k => Sum.elim (Sum.elim r s) t (besides k)) = Sum.elim r t from
        funext (by rintro (i | n) <;> rfl)]
      exact hB))
    (by
      rintro u ((i | n) | n)
      · exact ⟨A.model.actual u (.inl i)⟩
      · exact ⟨A.model.actual u (.inr n)⟩
      · exact ⟨B.model.actual u (.inr n)⟩)
  exact ⟨_, W, N, Sum.inl, besides, rfl, hg, inl_inj, besides_inj, fun _ => rfl,
    fun | .inl k => .inl ⟨k, rfl⟩ | .inr n => .inr ⟨.inr n, rfl⟩, refA, refB⟩

/-- **Final verdicts agree.** Let `A` and `B` respond in the same way to all interventions on
the declared variables, and let one order fit both after the other variables are named apart.
If the verdict of a rule on declared variables is final in both, then it is the same in
both. The models and refinements are those that count, for instance all models, or all finite
models. -/
theorem final_verdicts_agree (hK : SizeLimit K) (Δ : Rule U β) (A B : Declared U ι V)
    (sizeA : K (ι ⊕ A.ν)) (sizeB : K (ι ⊕ B.ν)) (table : A.table = B.table)
    (order : ∃ (r : ι → Nat) (s : A.ν → Nat) (t : B.ν → Nat),
      Fits A.model (Sum.elim r s) ∧ Fits B.model (Sum.elim r t))
    {u : U} {C : ι → Prop} {y : ι} (hA : Final K Δ A.model u (old C) (.inl y))
    (hB : Final K Δ B.model u (old C) (.inl y)) :
    Δ _ _ A.model u (old C) (.inl y) = Δ _ _ B.model u (old C) (.inl y) := by
  obtain ⟨r, s, t, fA, fB⟩ := order
  obtain ⟨κ, W, N, f, g, hf, hg, injf, injg, shared, all, refA, refB⟩ :=
    common_refinement A B table fA fB
  have size := hK.cover all sizeA sizeB
  have one := hA κ size W f injf hf N refA
  have two := hB κ size W g injg hg N refB
  rw [image_image] at one two
  rw [image_congr shared, shared y] at one
  exact one.symm.trans two

/-- Suppose that `A` and `B` rank the declared variables in the same way. Then one order fits
both after the other variables are named apart. -/
theorem order_of_same_ranks (A B : Declared U ι V)
    (same : ∀ i j : ι, A.model.rank (.inl i) < A.model.rank (.inl j) ↔
      B.model.rank (.inl i) < B.model.rank (.inl j)) :
    ∃ (r : ι → Nat) (s : A.ν → Nat) (t : B.ν → Nat),
      Fits A.model (Sum.elim r s) ∧ Fits B.model (Sum.elim r t) := by
  obtain ⟨R, h₁, h₂⟩ := common_order (κ := (ι ⊕ A.ν) ⊕ B.ν) (e₁ := Sum.inl) (e₂ := besides)
    inl_inj besides_inj A.model.rank B.model.rank (by
      rintro i (j | n) i' (j' | n') q q' <;> cases q <;> cases q'
      exact same _ _)
  refine ⟨fun i => R (.inl (.inl i)), fun n => R (.inl (.inr n)), fun n => R (.inr n),
    (fits_rank A.model).mono fun j k l => ?_, (fits_rank B.model).mono fun j k l => ?_⟩
  · have := h₁ j k l
    cases j <;> cases k <;> exact this
  · have := h₂ j k l
    cases j <;> cases k <;> exact this

/-- In some refinement of `M` that counts, `b` is the final verdict of the rule `Δ` on the
group `C` and the outcome `y`. -/
def Settles (K : Type → Prop) (Δ : Rule U β) (M : Model U ι V) (u : U) (C : ι → Prop) (y : ι)
    (b : β) : Prop :=
  ∃ (ν : Type) (V' : ν → Type) (N : Model U (ι ⊕ ν) (Sum.elim V V')), K (ι ⊕ ν) ∧
    Refines (Sum.inl (α := ι)) N M ∧ Final K Δ N u (old C) (.inl y) ∧
      Δ _ _ N u (old C) (.inl y) = b

/-- For this it does not matter whether the refinement keeps the names of the variables. -/
theorem Settles.of_refinement (hK : SizeLimit K) {κ : Type} (size : K κ) {W : κ → Type}
    {Δ : Rule U β} {M : Model U ι V} {u : U} {C : ι → Prop} {y : ι} {e : ι → κ}
    (inj : ∀ i j, e i = e j → i = j) (hV : (fun i => W (e i)) = V) {N : Model U κ W}
    (ref : Refines e N (hV ▸ M)) (final : Final K Δ N u (fun k => ∃ i, C i ∧ e i = k) (e y)) :
    Settles K Δ M u C y (Δ κ W N u (fun k => ∃ i, C i ∧ e i = k) (e y)) := by
  obtain ⟨ν, V', N', g, hW, injg, onto, old, _, ref'⟩ := keep_names N inj hV (fits_rank N)
  have size' := hK.image g onto size
  have keep := final.persists size' injg hW ref'
  rw [image_image, image_congr old, old y] at keep
  subst hW
  exact ⟨ν, V', N', size', refines_congr (funext old) hV rfl (Refines.trans injg ref' ref), keep⟩

/-- **Final verdicts spread.** Let `A` and `B` respond in the same way to all interventions on
the declared variables, and let one order fit both after the other variables are named apart.
If a verdict on declared variables is final in `A`, then the same verdict is final in some
refinement of `B`. -/
theorem Final.spreads (hK : SizeLimit K) {Δ : Rule U β} {A B : Declared U ι V}
    (sizeA : K (ι ⊕ A.ν)) (sizeB : K (ι ⊕ B.ν)) (table : A.table = B.table)
    (order : ∃ (r : ι → Nat) (s : A.ν → Nat) (t : B.ν → Nat),
      Fits A.model (Sum.elim r s) ∧ Fits B.model (Sum.elim r t))
    {u : U} {C : ι → Prop} {y : ι} (h : Final K Δ A.model u (old C) (.inl y)) :
    Settles K Δ B.model u (old C) (.inl y) (Δ _ _ A.model u (old C) (.inl y)) := by
  obtain ⟨r, s, t, fA, fB⟩ := order
  obtain ⟨κ, W, N, f, g, hf, hg, injf, injg, shared, all, refA, refB⟩ :=
    common_refinement A B table fA fB
  have size := hK.cover all sizeA sizeB
  have keep := h.persists size injf hf refA
  rw [image_image, image_congr shared, ← image_image, shared y] at keep
  rw [← keep.2]
  exact .of_refinement hK size injg hg refB keep.1

/-- If `A` refines a model `P` of the declared variables, then `P` gives the table of `A`. -/
theorem table_eq_solve {A : Declared U ι V} {P : Model U ι V}
    (ref : Refines (W := Sum.elim V A.V') Sum.inl A.model P) : A.table = P.solve := by
  funext u d i
  exact ref u d _ (push_lifts (W := Sum.elim V A.V') inl_inj d) i

/-- A refinement of `A` in which the declared variables keep their names responds to
interventions on them as `A` does. -/
theorem table_of_refines {A B : Declared U ι V} {h : ι ⊕ A.ν → ι ⊕ B.ν}
    (inj : ∀ i j, h i = h j → i = j) (old : ∀ i, h (.inl i) = .inl i)
    (hV : (fun k => Sum.elim V B.V' (h k)) = Sum.elim V A.V')
    (ref : Refines h B.model (hV ▸ A.model)) : A.table = B.table := by
  have pA := A.model.refines_project (W := Sum.elim V A.V') (e := Sum.inl) inl_inj
  have hV' : (fun i => Sum.elim V B.V' (h (.inl i))) = V := funext fun i => by rw [old i]; rfl
  have pB := refines_congr (W := Sum.elim V B.V') (funext old) hV' rfl
    (Refines.trans_cast (V := V) inj hV rfl hV' ref pA)
  exact (table_eq_solve pA).trans (table_eq_solve pB).symm

end

/-! ## One candidate before the outcome -/

section

variable {U β : Type} {V : Pair → Type} {K : Type → Prop}

/-- The models in which the outcome `y` **responds** in a given way to a candidate `x` before
it. In the context `u`, the actual value of `x` is `a u`. If only `x` is set, to the value
`v`, then `y` takes the value `f u v`. -/
structure Responds (a : U → V .x) (f : U → V .x → V .y) (A : Declared U Pair V) : Prop where
  before : A.model.rank (.inl .x) < A.model.rank (.inl .y)
  actual : ∀ u, A.table u (fun _ => none) .x = a u
  response : ∀ u v, A.table u (also (fun _ => none) .x v) .y = f u v

variable {a : U → V .x} {f : U → V .x → V .y} {A B : Declared U Pair V}

/-- If only `x` is set, then `y` is not set. -/
theorem also_x_y (v : V .x) : also (W := V) (fun _ => none) .x v .y = none :=
  also_other _ _ (by decide)

/-- The actual value of `x` and the response of `y` determine what all interventions on `x`
and `y` do to these two variables. -/
theorem Responds.table (h : Responds a f A) (u : U) (d : Act V) :
    A.table u d .x = (d .x).getD (a u) ∧
      A.table u d .y = (d .y).getD (f u ((d .x).getD (a u))) := by
  have old := fun d : Act V => push_old (W := Sum.elim V A.V') inl_inj d
  have new : ∀ (d : Act V) n, push (W := Sum.elim V A.V') Sum.inl d (.inr n) = none :=
    fun d n => push_new (W := Sum.elim V A.V') (e := Sum.inl) (k := .inr n) d (fun _ => nofun)
  have vx : A.table u d .x = (d .x).getD (a u) := by
    cases hx : d .x with
    | some v => exact Model.solve_set _ ((old d .x).trans hx)
    | none =>
      refine Eq.trans ?_ (h.actual u)
      apply (fits_rank A.model).solve
      · exact ((old d .x).trans hx).trans (old (fun _ => none) .x).symm
      · rintro ((_ | _) | n) l
        · exact absurd l (Nat.lt_irrefl _)
        · exact absurd l (Nat.lt_asymm h.before)
        · exact (new d n).trans (new _ n).symm
  refine ⟨vx, ?_⟩
  cases hy : d .y with
  | some v => exact Model.solve_set _ ((old d .y).trans hy)
  | none =>
    refine Eq.trans ?_ (h.response u _)
    symm
    apply A.model.hold u _ _ (fun _ => True) (fun _ _ _ _ => trivial) _ _ trivial
    rintro ((_ | _) | n) _
    · right
      exact ((old _ .x).trans (also_same _ _ _)).trans (congrArg some vx.symm)
    · exact .inl (((old _ .y).trans (also_x_y _)).trans ((old d .y).trans hy).symm)
    · exact .inl ((new _ n).trans (new d n).symm)

/-- Two models with the same response have the same table for `x` and `y`. -/
theorem Responds.same_table (hA : Responds a f A) (hB : Responds a f B) :
    A.table = B.table := by
  funext u d i
  cases i with
  | x => exact (hA.table u d).1.trans (hB.table u d).1.symm
  | y => exact (hA.table u d).2.trans (hB.table u d).2.symm

/-- **The condition on the order holds by itself** if `x` comes before `y` in both models. -/
theorem Responds.order (hA : Responds a f A) (hB : Responds a f B) :
    ∃ (r : Pair → Nat) (s : A.ν → Nat) (t : B.ν → Nat),
      Fits A.model (Sum.elim r s) ∧ Fits B.model (Sum.elim r t) := by
  have h := hA.before
  have h' := hB.before
  apply order_of_same_ranks
  rintro (_ | _) (_ | _) <;> omega

/-- **What a final verdict depends on.** Let `x` come before `y` in two models. Suppose that,
in every context, `x` has the same actual value in both and `y` responds in the same way to
`x`. If the verdict of a rule on `x` and `y` is final in both models, then it is the same in
both. The models and refinements are those that count, for instance all models, or all finite
models. -/
theorem final_verdict_of_response (hK : SizeLimit K) (Δ : Rule U β) (sizeA : K (Pair ⊕ A.ν))
    (sizeB : K (Pair ⊕ B.ν)) (hA : Responds a f A) (hB : Responds a f B) {u : U}
    (finalA : Final K Δ A.model u (fun k => k = .inl .x) (.inl .y))
    (finalB : Final K Δ B.model u (fun k => k = .inl .x) (.inl .y)) :
    Δ.verdict A.model u (.inl .x) (.inl .y) = Δ.verdict B.model u (.inl .x) (.inl .y) := by
  have := final_verdicts_agree hK Δ A B sizeA sizeB (hA.same_table hB) (hA.order hB) (u := u)
    (C := fun i => i = .x) (y := .y)
  rw [show old (ν := A.ν) (fun i => i = Pair.x) = _ from image_single Sum.inl _,
    show old (ν := B.ν) (fun i => i = Pair.x) = _ from image_single Sum.inl _] at this
  exact this finalA finalB

/-- The model with only `x` and `y`. The equation of `x` is `a`, and the equation of `y`
is `f`. -/
def onlyPair (a : U → V .x) (f : U → V .x → V .y) : Declared U Pair V where
  ν := Empty
  V' := Empty.elim
  model :=
    { rank := fun | .inl .x => 0 | .inl .y => 1 | .inr n => n.elim
      eqn := fun u k p => match k, p with
        | .inl .x, _ => a u
        | .inl .y, p => f u (p (.inl .x) (by decide))
        | .inr n, _ => n.elim }

/-- **Every response occurs**, already in the model with only `x` and `y`. -/
theorem onlyPair_responds (a : U → V .x) (f : U → V .x → V .y) :
    Responds a f (onlyPair a f) where
  before := Nat.zero_lt_one
  actual u := Model.solve_free _ (push_old (W := Sum.elim V Empty.elim) inl_inj _ Pair.x)
  response u v := by
    refine (Model.solve_free _ ((push_old (W := Sum.elim V Empty.elim) inl_inj _ Pair.y).trans
      (also_x_y v))).trans ?_
    exact congrArg (f u) (Model.solve_set _
      ((push_old (W := Sum.elim V Empty.elim) inl_inj _ Pair.x).trans (also_same _ _ _)))

/-- The model with only `x` and `y` counts. -/
theorem onlyPair_counts (hK : SizeLimit K) (a : U → V .x) (f : U → V .x → V .y) :
    K (Pair ⊕ (onlyPair a f).ν) :=
  hK.image Sum.inl (fun | .inl i => ⟨i, rfl⟩ | .inr n => Empty.elim n) hK.pair

/-! ## Three fates -/

/-- A refinement in which some order puts `x` before `y` has, up to names, the same response.
Here `N` refines `A`, the order `q` fits `N`, and `B` is `N` with other names and with the
ranks `q`. -/
theorem Responds.refinement (hA : Responds a f A) {κ : Type} {W : κ → Type} {N : Model U κ W}
    {e : Pair ⊕ A.ν → κ} (inj : ∀ i j, e i = e j → i = j)
    (hV : (fun k => W (e k)) = Sum.elim V A.V') (ref : Refines e N (hV ▸ A.model))
    {q : κ → Nat} (fits : Fits N q) (before : q (e (.inl .x)) < q (e (.inl .y))) :
    ∃ B : Declared U Pair V, Responds a f B ∧
      ∃ (g : κ → Pair ⊕ B.ν) (hW : (fun k => Sum.elim V B.V' (g k)) = W),
        (∀ i j, g i = g j → i = j) ∧ (∀ k, ∃ i, g i = k) ∧ (∀ i, g (e (.inl i)) = .inl i) ∧
        Refines g B.model (hW ▸ N) := by
  have hV' : (fun i => W (e (.inl i))) = V :=
    congrArg (fun (F : Pair ⊕ A.ν → Type) i => F (.inl i)) hV
  obtain ⟨ν, V', N', g, hW, injg, onto, old, rank, ref'⟩ := keep_names N
    (e := fun i : Pair => e (.inl i)) (fun i j r => Sum.inl.inj (inj _ _ r)) hV' fits
  let B : Declared U Pair V := ⟨ν, V', N'⟩
  have same : A.table = B.table := by
    subst hW
    exact table_of_refines (A := A) (B := B) (h := fun k => g (e k))
      (fun i j r => inj _ _ (injg _ _ r)) old hV (Refines.trans injg ref' ref)
  refine ⟨B, ⟨?_, ?_, ?_⟩, g, hW, injg, onto, old, ref'⟩
  · show N'.rank (.inl .x) < N'.rank (.inl .y)
    rw [← old, ← old, rank, rank]
    exact before
  · rw [← same]; exact hA.actual
  · rw [← same]; exact hA.response

end

section

variable {U ι κ : Type} {V : ι → Type} {W : κ → Type} {M : Model U ι V} {u : U} {x y : ι}
  {K : Type → Prop}

/-- If `x` alone passes for `y` in the modified version, then it does so in every
refinement. -/
theorem alone_persists (p : Passes M u (Keeps M u y) (fun k => k = x)) {e : ι → κ}
    (inj : ∀ i j, e i = e j → i = j) (hV : (fun i => W (e i)) = V) {N : Model U κ W}
    (ref : Refines e N (hV ▸ M)) : Passes N u (Keeps N u (e y)) (fun k => k = e x) := by
  subst hV
  have q := passes_persists inj N M ref u y _ p
  rwa [image_single] at q

/-- If `x` alone passes for `y` in the modified version, then `x` comes before `y` in every
refinement. -/
theorem stays_before (xy : x ≠ y) (p : Passes M u (Keeps M u y) (fun k => k = x)) {e : ι → κ}
    (inj : ∀ i j, e i = e j → i = j) (hV : (fun i => W (e i)) = V) {N : Model U κ W}
    (ref : Refines e N (hV ▸ M)) : N.rank (e x) < N.rank (e y) := by
  subst hV
  have c := passing_variable_persists inj N M ref u xy p .modified
  obtain ⟨k, hk, l, _⟩ := Version.member c.2.1 c.1
  exact hk ▸ l

/-- If `x` alone passes for `y` in the modified version, then all three versions have the
final verdict that `x` on its own is a cause of `y`. -/
theorem passing_final (v : Version) (xy : x ≠ y)
    (p : Passes M u (Keeps M u y) (fun k => k = x)) :
    Final K (fun _ _ N u C y => v.Cause N u C y) M u (fun k => k = x) y ∧
      v.Cause M u (fun k => k = x) y := by
  have here : v.Cause M u (fun k => k = x) y := (Version.single xy).mpr (v.of_modified p)
  refine ⟨fun κ _ W e inj hV N ref => ?_, here⟩
  subst hV
  rw [image_single]
  exact propext ⟨fun _ => here, fun _ => passing_variable_persists inj N M ref u xy p v⟩

/-- A variable with only one possible value can have any rank. -/
theorem Fits.move {r r' : ι → Nat} (h : Fits M r) (one : ∀ s t : V x, s = t)
    (le : ∀ j k, j ≠ x → k ≠ x → r j < r k → r' j < r' k) : Fits M r' := by
  intro u k s t same
  by_cases hk : k = x
  · subst hk; exact one _ _
  · refine h u k s t (fun j l => ?_)
    by_cases hj : j = x
    · subst hj; exact one _ _
    · exact same j (le j k hj hk l)

end

section

variable {U β : Type} {V : Pair → Type} {a : U → V .x} {f : U → V .x → V .y} {Δ : Rule U β}
  {u : U} {b : β} {K : Type → Prop}

/-- The verdict `b` is within reach of every model with this response: each of them has a
refinement in which the verdict of the rule on `x` and `y` is finally `b`. The models and the
refinements are those that count. -/
def AllSettle (K : Type → Prop) (Δ : Rule U β) (a : U → V .x) (f : U → V .x → V .y) (u : U)
    (b : β) : Prop :=
  ∀ A : Declared U Pair V, K (Pair ⊕ A.ν) → Responds a f A →
    Settles K Δ A.model u (fun k => k = .inl .x) (.inl .y) b

/-- The verdict of the rule on `x` and `y` is final in no model with this response. The models
and the refinements are those that count. -/
def NeverFinal (K : Type → Prop) (Δ : Rule U β) (a : U → V .x) (f : U → V .x → V .y) (u : U) :
    Prop :=
  ∀ A : Declared U Pair V, K (Pair ⊕ A.ν) → Responds a f A →
    ¬ Final K Δ A.model u (fun k => k = .inl .x) (.inl .y)

/-- Some model with this response is such that, for each of its refinements, some order that
fits puts `x` before `y`. If both variables have at least two values, take a model in which
`x` alone passes for `y`. If one of them has only one value, then its rank does not matter. -/
theorem order_stays (hK : SizeLimit K) (a : U → V .x) (f : U → V .x → V .y) (u : U) :
    ∃ A : Declared U Pair V, K (Pair ⊕ A.ν) ∧ Responds a f A ∧
      ∀ (κ : Type) (W : κ → Type) (e : Pair ⊕ A.ν → κ) (_ : ∀ i j, e i = e j → i = j)
        (hV : (fun k => W (e k)) = Sum.elim V A.V') (N : Model U κ W),
        Refines e N (hV ▸ A.model) → ∃ q, Fits N q ∧ q (e (.inl .x)) < q (e (.inl .y)) := by
  have base := onlyPair_responds a f
  have size := onlyPair_counts hK a f
  -- if the variable `z` has only one value, then so has its copy in a refinement
  have single : ∀ z : Pair, (¬ ∀ c : V z, ∃ d, d ≠ c) → ∀ {κ : Type} {W : κ → Type}
      {A : Declared U Pair V} {e : Pair ⊕ A.ν → κ}, (fun k => W (e k)) = Sum.elim V A.V' →
      ∀ s t : W (e (.inl z)), s = t := by
    intro z hz κ W A e hV
    rw [show W (e (.inl z)) = V z from congrFun hV (.inl z)]
    obtain ⟨c, hc⟩ := Classical.not_forall.mp hz
    have all : ∀ d, d = c := fun d => Classical.byContradiction fun n => hc ⟨d, n⟩
    exact fun s t => (all s).trans (all t).symm
  by_cases hx : ∀ c : V .x, ∃ d, d ≠ c
  · by_cases hy : ∀ c : V .y, ∃ d, d ≠ c
    · obtain ⟨N, ref, cause⟩ := one_variable_blames (onlyPair a f).model base.before hx hy
      have p := (cause .modified u).2.1
      have ne : (Sum.inl (.inl .x) : (Pair ⊕ Empty) ⊕ Unit) ≠ .inl (.inl .y) := nofun
      obtain ⟨A, hA, g, hW, injg, onto, old, refA⟩ := base.refinement inl_inj rfl ref (fits_rank N)
        (stays_before ne p (fun _ _ => id) rfl (refines_self N))
      have p := alone_persists p injg hW refA
      rw [old, old] at p
      have ne : (Sum.inl .x : Pair ⊕ A.ν) ≠ .inl .y := nofun
      exact ⟨A, hK.image g onto (hK.sum size hK.one), hA, fun κ W e inj hV L refL =>
        ⟨L.rank, fits_rank L, stays_before ne p inj hV refL⟩⟩
    · refine ⟨_, size, base, fun κ W e inj hV L _ => ⟨fun k => if k = e (.inl .y) then
        L.rank (e (.inl .x)) + 1 else L.rank k, (fits_rank L).move (single .y hy hV) ?_, ?_⟩⟩
      · intro j k hj hk l
        simpa [hj, hk] using l
      · have ne : e (.inl .x) ≠ e (.inl .y) := fun q => absurd (inj _ _ q) nofun
        simp [ne]
  · refine ⟨_, size, base, fun κ W e inj hV L _ => ⟨fun k => if k = e (.inl .x) then 0
      else L.rank k + 1, (fits_rank L).move (single .x hx hV) ?_, ?_⟩⟩
    · intro j k hj hk l
      simpa [hj, hk] using l
    · have ne : e (.inl .y) ≠ e (.inl .x) := fun q => absurd (inj _ _ q) nofun
      simp [ne]

/-- **When all models settle.** Every model with this response has a refinement in which the
verdict is finally `b` if and only if the verdict is finally `b` in some model with this
response. -/
theorem allSettle_iff (hK : SizeLimit K) : AllSettle K Δ a f u b ↔
    ∃ A : Declared U Pair V, K (Pair ⊕ A.ν) ∧ Responds a f A ∧
      Final K Δ A.model u (fun k => k = .inl .x) (.inl .y) ∧
        Δ.verdict A.model u (.inl .x) (.inl .y) = b := by
  constructor
  · intro h
    obtain ⟨A, size, hA, order⟩ := order_stays hK a f u
    obtain ⟨ν, V', N, size', ref, final, value⟩ := h A size hA
    obtain ⟨q, fits, before⟩ := order _ (Sum.elim (Sum.elim V A.V') V') Sum.inl inl_inj rfl N ref
    obtain ⟨B, hB, g, hW, injg, onto, old, refB⟩ := hA.refinement inl_inj rfl ref fits before
    have sizeB := hK.image g onto size'
    have keep := final.persists sizeB injg hW refB
    rw [image_image, image_single (fun i => g (.inl i)), old, old] at keep
    exact ⟨B, sizeB, hB, keep.1, keep.2.trans value⟩
  · rintro ⟨A, sizeA, hA, final, rfl⟩ B sizeB hB
    have h := Final.spreads hK (Δ := Δ) (u := u) (C := fun i => i = Pair.x) (y := .y) sizeA sizeB
      (hA.same_table hB) (hA.order hB)
    rw [show old (ν := A.ν) (fun i => i = Pair.x) = _ from image_single Sum.inl _,
      show old (ν := B.ν) (fun i => i = Pair.x) = _ from image_single Sum.inl _] at h
    exact h final

/-- **At most one verdict is within reach of all models.** There is one if and only if the
verdict is final in some model with this response. The verdicts of the rule can be of any
kind. -/
theorem one_fate (hK : SizeLimit K) (Δ : Rule U β) (a : U → V .x) (f : U → V .x → V .y) (u : U) :
    ((∃ b, AllSettle K Δ a f u b) ↔ ¬ NeverFinal K Δ a f u) ∧
      ∀ b b', AllSettle K Δ a f u b → AllSettle K Δ a f u b' → b = b' := by
  refine ⟨⟨fun ⟨b, h⟩ never => ?_, fun h => ?_⟩, fun b b' h h' => ?_⟩
  · obtain ⟨A, size, hA, final, _⟩ := (allSettle_iff hK).mp h
    exact never A size hA final
  · obtain ⟨A, h⟩ := Classical.not_forall.mp h
    obtain ⟨size, h⟩ := Classical.not_imp.mp h
    obtain ⟨hA, h⟩ := Classical.not_imp.mp h
    exact ⟨_, (allSettle_iff hK).mpr ⟨A, size, hA, Classical.not_not.mp h, rfl⟩⟩
  · obtain ⟨A, sizeA, hA, finalA, rfl⟩ := (allSettle_iff hK).mp h
    obtain ⟨B, sizeB, hB, finalB, rfl⟩ := (allSettle_iff hK).mp h'
    exact final_verdict_of_response hK Δ sizeA sizeB hA hB finalA finalB

/-- **Three fates.** Take a yes/no rule, a context, and one way in which `y` can respond to
`x`. Exactly one of these holds.
* Every model with this response has a refinement in which "yes" is final.
* Every model with this response has a refinement in which "no" is final.
* The verdict is final in no model with this response.

The models and refinements are those that count, for instance all models, or all finite
models. -/
theorem three_fates (hK : SizeLimit K) (Δ : Rule U Prop) (a : U → V .x) (f : U → V .x → V .y)
    (u : U) :
    (AllSettle K Δ a f u True ∧ ¬ AllSettle K Δ a f u False ∧ ¬ NeverFinal K Δ a f u) ∨
    (¬ AllSettle K Δ a f u True ∧ AllSettle K Δ a f u False ∧ ¬ NeverFinal K Δ a f u) ∨
    (¬ AllSettle K Δ a f u True ∧ ¬ AllSettle K Δ a f u False ∧ NeverFinal K Δ a f u) := by
  obtain ⟨some_iff, unique⟩ := one_fate hK Δ a f u
  have apart : AllSettle K Δ a f u True → ¬ AllSettle K Δ a f u False := fun yes no =>
    (iff_of_eq (unique _ _ yes no)).mp trivial
  by_cases never : NeverFinal K Δ a f u
  · have none : ∀ b, ¬ AllSettle K Δ a f u b := fun b h => some_iff.mp ⟨b, h⟩ never
    exact .inr (.inr ⟨none _, none _, never⟩)
  · obtain ⟨b, h⟩ := some_iff.mpr never
    by_cases hb : b
    · rw [eq_true hb] at h
      exact .inl ⟨h, apart h, never⟩
    · rw [eq_false hb] at h
      exact .inr (.inl ⟨fun yes => apart yes h, h, never⟩)

/-- **The fate of the Halpern-Pearl definition is "yes".** If `x` and `y` both have at least
two values, then in all three versions every model with `x` before `y` has a refinement in
which `x` on its own is finally a cause of `y`. -/
theorem versions_settle (hK : SizeLimit K) (v : Version) (hx : ∀ c : V .x, ∃ d, d ≠ c)
    (hy : ∀ c : V .y, ∃ d, d ≠ c) (a : U → V .x) (f : U → V .x → V .y) (u : U) :
    AllSettle K (fun _ _ N u C y => v.Cause N u C y) a f u True := by
  intro A size hA
  obtain ⟨N, ref, cause⟩ := one_variable_blames A.model hA.before hx hy
  have ne : (Sum.inl (.inl .x) : (Pair ⊕ A.ν) ⊕ Unit) ≠ .inl (.inl .y) := nofun
  have h := passing_final (K := K) (M := N) v ne (cause .modified u).2.1
  refine ⟨Unit, fun _ => Bool, N, hK.sum size hK.one, ref, ?_⟩
  rw [show old (ν := Unit) (fun k : Pair ⊕ A.ν => k = .inl .x) = _ from image_single Sum.inl _]
  exact ⟨h.1, eq_true h.2⟩

end

/-! ## A rule without final verdicts -/

section

variable {U ι κ : Type} {V : ι → Type} {W : κ → Type}

/-- The equation of `k` reads `j` if and only if it gives different values in two states that
differ only in the value of `j`. -/
theorem reads_iff {N : Model U κ W} {u : U} {k j : κ} : Reads N u k j ↔
    ∃ s t : (i : κ) → W i, (∀ i, i ≠ j → s i = t i) ∧
      N.eqn u k (fun i _ => s i) ≠ N.eqn u k (fun i _ => t i) := by
  constructor
  · rintro ⟨a, a', same, ne⟩
    let fill : ((i : κ) → N.rank i < N.rank k → W i) → (i : κ) → W i := fun a i =>
      if l : N.rank i < N.rank k then a i l else N.actual u i
    have before : ∀ a i l, fill a i = a i l := fun _ _ l => dite_eq_left l
    have after : ∀ a i, ¬ N.rank i < N.rank k → fill a i = N.actual u i :=
      fun _ _ l => dite_eq_right l
    have filled : ∀ a, (fun i (_ : N.rank i < N.rank k) => fill a i) = a := fun a =>
      funext fun i => funext fun l => before a i l
    refine ⟨fill a, fill a', fun i hi => ?_, ?_⟩
    · by_cases l : N.rank i < N.rank k
      · rw [before a i l, before a' i l, same i l hi]
      · rw [after a i l, after a' i l]
    · rw [filled, filled]
      exact ne
  · rintro ⟨s, t, same, ne⟩
    exact ⟨_, _, fun i _ hi => same i hi, ne⟩

/-- New names do not change which variables an equation reads. -/
theorem NewNames.reads {f : ι → κ} {N : Model U κ W} {M : Model U ι (fun i => W (f i))}
    (h : NewNames f N M) (u : U) (k j : ι) : Reads N u (f k) (f j) ↔ Reads M u k j := by
  rw [reads_iff, reads_iff]
  constructor
  · rintro ⟨s, t, same, ne⟩
    refine ⟨fun i => s (f i), fun i => t (f i), fun i hi => same _ (fun q => hi (h.inj _ _ q)), ?_⟩
    rw [h.eqn, h.eqn]
    exact ne
  · rintro ⟨s, t, same, ne⟩
    obtain ⟨s', hs⟩ := h.values s
    obtain ⟨t', ht⟩ := h.values t
    obtain rfl : (fun i => s' (f i)) = s := funext hs
    obtain rfl : (fun i => t' (f i)) = t := funext ht
    refine ⟨s', t', fun k hk => ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := h.onto k
      exact same i (fun q => hk (congrArg f q))
    · rw [← h.eqn, ← h.eqn]
      exact ne

/-- This rule asks whether the equation of the outcome reads some member of the group. For a
single variable `x` this means that `x` is a direct cause of the outcome. -/
def directRule : Rule U Prop := fun _ _ N u C y => ∃ x, C x ∧ Reads N u y x

/-- **A direct arrow comes and goes.** Let `x` be before `y`, and let both have at least two
values. In one refinement with one more variable, `y` does not read `x`. In another one, `y`
does. -/
theorem arrow_comes_and_goes (M : Model U ι V) {x y : ι} (before : M.rank x < M.rank y)
    (hx : ∀ a : V x, ∃ b, b ≠ a) (hy : ∀ a : V y, ∃ b, b ≠ a) :
    (∃ N : Model U (ι ⊕ Unit) (Sum.elim V (fun _ => V y)),
      Refines (Sum.inl (α := ι)) N M ∧ ∀ u, ¬ Reads N u (.inl y) (.inl x)) ∧
    ∃ N : Model U (ι ⊕ Unit) (Sum.elim V (fun _ => V x)),
      Refines (Sum.inl (α := ι)) N M ∧ ∀ u, Reads N u (.inl y) (.inl x) := by
  constructor
  · -- the added variable has the old equation of `y`, and `y` copies it
    refine ⟨addOne M y (fun u s => M.eqn u y (fun j _ => s j)) (fun _ _ h => h),
      addOne_refines M y _ _ (fun _ _ => rfl), fun u => ?_⟩
    rintro ⟨a, a', same, ne⟩
    refine ne ((dite_eq_left rfl).trans (Eq.trans ?_ (dite_eq_left rfl).symm))
    exact same (.inr ()) _ nofun
  · -- the added variable copies `x`, and `y` reacts if the copy is wrong
    let f : U → ((i : ι) → V i) → V x → V y := fun u s h =>
      if s x = h then M.eqn u y (fun j _ => s j) else other (M.actual u y)
    refine ⟨addOne M y (fun _ s => s x) f, addOne_refines M y _ _ (fun _ _ => ite_eq_left rfl),
      fun u => reads_iff.mpr ?_⟩
    let s : (k : ι ⊕ Unit) → Sum.elim V (fun _ => V x) k := fun
      | .inl i => M.actual u i
      | .inr _ => M.actual u x
    let t : (k : ι ⊕ Unit) → Sum.elim V (fun _ => V x) k := fun k =>
      if k = .inl x then other (s k) else s k
    -- what the equation of `y` sees of the old variables in a state
    let seen : ((k : ι ⊕ Unit) → Sum.elim V (fun _ => V x) k) → (i : ι) → V i := fun s i =>
      if 2 * M.rank i + 1 < 2 * M.rank y + 1 then s (.inl i) else M.actual u i
    have eqn : ∀ s : (k : ι ⊕ Unit) → Sum.elim V (fun _ => V x) k,
        (addOne M y (fun _ s => s x) f).eqn u (.inl y) (fun k _ => s k) =
          f u (seen s) (s (.inr ())) := fun s => dite_eq_left rfl
    have copy : t (.inr ()) = M.actual u x := ite_eq_right nofun
    have changed : seen t x = other (M.actual u x) :=
      (ite_eq_left (by omega)).trans (ite_eq_left rfl)
    have one : f u (seen s) (s (.inr ())) = M.actual u y := by
      rw [show seen s = M.actual u from funext fun j => ite_self _]
      exact (ite_eq_left rfl).trans (M.solve_free (d := fun _ => none) rfl).symm
    have two : f u (seen t) (t (.inr ())) = other (M.actual u y) :=
      ite_eq_right (fun q => other_ne (hx _) (changed.symm.trans (q.trans copy)))
    refine ⟨s, t, fun i hi => (ite_eq_right hi).symm, ?_⟩
    rw [eqn, eqn, one, two]
    exact (other_ne (hy _)).symm

/-- **The third fate occurs.** If `x` and `y` both have at least two values, then no model
with `x` before `y` gives a final answer to the question whether `x` is a direct cause of
`y`. -/
theorem direct_never_final {V : Pair → Type} {K : Type → Prop} (hK : SizeLimit K)
    (hx : ∀ c : V .x, ∃ d, d ≠ c) (hy : ∀ c : V .y, ∃ d, d ≠ c) (a : U → V .x)
    (f : U → V .x → V .y) (u : U) : NeverFinal K directRule a f u := by
  intro A size hA final
  obtain ⟨⟨N₁, ref₁, no⟩, ⟨N₂, ref₂, yes⟩⟩ := arrow_comes_and_goes A.model hA.before hx hy
  have one := final _ (hK.sum size hK.one) _ Sum.inl inl_inj rfl N₁ ref₁
  have two := final _ (hK.sum size hK.one) _ Sum.inl inl_inj rfl N₂ ref₂
  have h := (iff_of_eq (one.trans two.symm)).mpr ⟨.inl (.inl .x), ⟨.inl .x, rfl, rfl⟩, yes u⟩
  obtain ⟨_, ⟨_, rfl, rfl⟩, r⟩ := h
  exact no u r

end

/-! ## What cannot be left out -/

section

variable {U : Type}

/-- **The actual value of `x` matters.** In two models `y` copies `x`. In one of them `x` is
on, and in the other it is off. Some stable rule gives different verdicts in the two models.
It asks whether `y` is on. A stable rule gives the same verdict in every refinement, so its
verdicts are final. -/
theorem actual_value_matters (u : U) :
    ∃ (Δ : Rule U Prop) (A B : Declared U Pair (fun _ => Bool)), Stable Δ ∧
      Responds (fun _ => true) (fun _ v => v) A ∧ Responds (fun _ => false) (fun _ v => v) B ∧
      Δ.verdict A.model u (.inl .x) (.inl .y) ≠ Δ.verdict B.model u (.inl .x) (.inl .y) := by
  refine ⟨fun _ _ N u _ y => HEq (N.actual u y) true, _, _, ?_,
    onlyPair_responds _ _, onlyPair_responds _ _, fun same => ?_⟩
  · intro ι κ W e _ N M ref u _ y
    show HEq (N.actual u (e y)) true = HEq (M.actual u y) true
    rw [ref.actual]
  · have on : (onlyPair (V := fun _ => Bool) (fun _ : U => true) (fun _ v => v)).model.actual u
        (.inl .y) = true := (Model.solve_free _ rfl).trans (Model.solve_free _ rfl)
    have off : (onlyPair (V := fun _ => Bool) (fun _ : U => false) (fun _ v => v)).model.actual u
        (.inl .y) = false := (Model.solve_free _ rfl).trans (Model.solve_free _ rfl)
    have h := (iff_of_eq same).mp (heq_of_eq on)
    exact absurd (off.symm.trans (eq_of_heq h)) nofun

/-- A variable that does not come before `y` is no cause of `y` on its own. -/
theorem late_not_cause {κ : Type} {W : κ → Type} {N : Model U κ W} {u : U} {x y : κ}
    (v : Version) (late : N.rank y ≤ N.rank x) : ¬ v.Cause N u (fun k => k = x) y := by
  intro h
  obtain ⟨k, hk, l, _⟩ := Version.member h.2.1 h.1
  have hk : k = x := hk
  subst hk
  exact Nat.not_lt_of_le late l

/-- **The order matters.** There are two models `A` and `B` that respond in the same way to all
interventions on `x` and `y`: each of these variables is off unless it is set. In `A`, the
variable `x` on its own is finally a cause of `y`. In `B` it is finally not a cause. The
reason is that `y` comes before `x` in every refinement of `B`. -/
theorem order_matters {K : Type → Prop} (hK : SizeLimit K) (v : Version) (u : U) :
    ∃ A B : Declared U Pair (fun _ => Bool), (K (Pair ⊕ A.ν) ∧ K (Pair ⊕ B.ν)) ∧
      (A.table = (bothOff (U := U)).solve ∧ B.table = (bothOff (U := U)).solve) ∧
      (Final K (fun _ _ N u C y => v.Cause N u C y) A.model u (fun k => k = .inl .x) (.inl .y) ∧
        v.Cause A.model u (fun k => k = .inl .x) (.inl .y)) ∧
      Final K (fun _ _ N u C y => v.Cause N u C y) B.model u (fun k => k = .inl .x) (.inl .y) ∧
        ¬ v.Cause B.model u (fun k => k = .inl .x) (.inl .y) := by
  have two : ∀ c : Bool, ∃ d, d ≠ c := two_of_ne (a := true) (b := false) nofun
  obtain ⟨A, sizeA, hA, finalA, vA⟩ := (allSettle_iff hK).mp (versions_settle
    (V := fun _ => Bool) hK v two two (fun _ : U => false) (fun _ _ => false) u)
  have inj : ∀ i j : Pair, i.crossed = j.crossed → i = j := by
    intro i j; cases i <;> cases j <;> decide
  obtain ⟨ν, V', N, g, hW, injg, onto, old, _, ref⟩ := keep_names (viaCopy (U := U)) inj
    (V := fun _ => Bool) rfl (fits_rank _)
  let B : Declared U Pair (fun _ => Bool) := ⟨ν, V', N⟩
  have sizeB : K (Pair ⊕ ν) := hK.image g onto (hK.cover (f := Pair.straight)
    (g := fun _ : Unit => PairCopy.h)
    (fun | .x => .inl ⟨.x, rfl⟩ | .y => .inl ⟨.y, rfl⟩ | .h => .inr ⟨(), rfl⟩) hK.pair hK.one)
  -- in every refinement of `B`, the outcome comes before the candidate
  have late : ∀ (κ : Type) (W : κ → Type) (e : Pair ⊕ ν → κ) (_ : ∀ i j, e i = e j → i = j)
      (hV : (fun i => W (e i)) = Sum.elim (fun _ => Bool) V') (L : Model U κ W),
      Refines e L (hV ▸ N) → L.rank (e (.inl .y)) ≤ L.rank (e (.inl .x)) := by
    intro κ W e inje hV L refL
    have h : (fun i => W (e (g i))) = fun _ => Bool :=
      (congrArg (fun F : Pair ⊕ ν → Type => fun i => F (g i)) hV).trans hW
    have fits := (Refines.trans_cast inje hV hW h refL ref).fits
      (fun i j q => injg _ _ (inje _ _ q))
    have l := viaCopy_order u ((fits_cast h).mp fits)
    rw [show g .x = .inl .y from old .y, show g .y = .inl .x from old .x] at l
    exact Nat.le_of_lt l
  have no : ¬ v.Cause N u (fun k => k = .inl .x) (.inl .y) :=
    late_not_cause v (late _ _ id (fun _ _ => id) rfl N (refines_self N))
  have h : (fun i : Pair => Sum.elim (fun _ => Bool) V' (g i.crossed)) = fun _ => Bool :=
    congrArg (fun (F : PairCopy → Type) (i : Pair) => F i.crossed) hW
  have refB : Refines (W := Sum.elim (fun _ => Bool) V') Sum.inl N bothOff :=
    refines_congr (W := Sum.elim (fun _ => Bool) V') (V := fun _ => Bool) (funext old) h rfl
      (Refines.trans_cast (V := fun _ => Bool) injg hW rfl h ref (viaCopy_refines (.inr rfl)))
  refine ⟨A, B, ⟨sizeA, sizeB⟩, ⟨?_, table_eq_solve (A := B) refB⟩,
    ⟨finalA, (iff_of_eq vA).mpr trivial⟩, fun κ _ W e inje hV L refL => ?_, no⟩
  · funext u d i
    rw [Model.solve]
    cases i with
    | x => exact (hA.table u d).1
    | y => exact (hA.table u d).2
  · rw [image_single]
    exact (eq_false (late_not_cause v (late κ W e inje hV L refL))).trans (eq_false no).symm

end

end WhichStep.Structural
